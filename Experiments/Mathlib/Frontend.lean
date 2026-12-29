import Lean

/-!
The command-by-command frontend shared by `scan`, `probe` and `audit`. It mirrors
`lean` with Mathlib's library options, but keeps each command's state, syntax and
diagnostics separate.
-/

namespace Corpus.Frontend
open Lean Elab

/-- `mathlibLeanOptions` from Mathlib's lakefile, linters included, with
elaboration forced to be synchronous. A `weak.` option there is one that `lean`
ignores when undeclared, which setting the plain name does in-process. -/
def mathlibOptions : Options :=
  let flags : List (Name × Bool) := [
    (`pp.unicode.fun, true), (`autoImplicit, false), (`Elab.async, false),
    (`linter.unreachableTactic, false), (`linter.unnecessarySeqFocus, false),
    (`linter.mathlibStandardSet, true), (`linter.style.header, true),
    (`linter.checkInitImports, true), (`linter.allScriptsDocumented, true)]
  let options := flags.foldl (fun o (n, b) => o.set n b) Options.empty
  (options.set `maxSynthPendingDepth (3 : Nat)).set `linter.style.longFile (1500 : Nat)

/-- Quoted theorem names and Qq expressions are data constructed by the host
program. TermInfo for their contents is not evidence of a host proof. -/
def isQuotation (kind : SyntaxNodeKind) : Bool :=
  match kind with
  | .str _ s =>
    s == "quot" || s.endsWith "Quot" || s == "quotSeq" ||
    [`Lean.Parser.Term.quotedName, `Lean.Parser.Term.doubleQuotedName,
     `Qq.«termQ(__)», `Qq.«termQ(__)_1», `Qq.matcher, `Qq.«term_=Q_», `Qq.«term_=QL_»].contains kind
  | _ => false

/-- Make imports resolvable from `LEAN_PATH`. Must run once before `load`. -/
unsafe def initLean : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution

structure Loaded where
  input : Parser.InputContext
  header : Syntax
  parser : Parser.ModuleParserState
  state : Command.State

def messageErrors (messages : MessageLog) : IO (Array String) := do
  let mut errors := #[]
  for message in messages.toList do
    if message.severity == .error then
      errors := errors.push (← message.toString)
  return errors

/-- Parse the header of `source` and import its dependencies. -/
def load (module : Name) (source : String) (fileName : String) : IO Loaded := do
  let input := Parser.mkInputContext source fileName
  let (header, parser, messages) ← Parser.parseHeader input
  let (env, messages) ← processHeaderCore (HeaderSyntax.startPos header)
    (HeaderSyntax.imports header) (HeaderSyntax.isModule header)
    mathlibOptions messages input (trustLevel := 1024) (leakEnv := true) (mainModule := module)
    (package? := some "mathlib") (headerStx? := header)
  if messages.hasErrors then
    throw <| IO.userError s!"header of {module} failed: {(← messageErrors messages)}"
  let state := Command.mkState env {} mathlibOptions
  return { input, header := header.raw, parser,
           state := { state with infoState := { state.infoState with enabled := true } } }

/-- Lean 4.37.1 only exports a private theorem under `backward.privateInPublic`
when elaborating it asynchronously. Do not change the setting on other commands. -/
private partial def exportsPrivate (stx : Syntax) (enabled : Bool) : Bool :=
  if stx.getKind == ``Parser.Command.«in» then
    let outer := stx[0]
    let enabled :=
      if outer.getKind == ``Parser.Command.«set_option» &&
          outer[1].getId == `backward.privateInPublic then outer[3].getAtomVal == "true"
      else enabled
    exportsPrivate stx[2] enabled
  else enabled && (stx.getKind == `lemma ||
    stx.getKind == ``Parser.Command.declaration &&
      stx[1].getKind == ``Parser.Command.theorem) &&
    (stx[0].find? (fun s => s.isAtom && s.getAtomVal == "private")).isSome

def needsAsync (stx : Syntax) (before : Command.State) : Bool :=
  exportsPrivate stx (ResolveName.backward.privateInPublic.get before.scopes.head!.opts)

/-- Elaborate one parsed command from `before`. The returned messages and info
trees belong to this command alone. -/
def elabAt (input : Parser.InputContext) (cmdPos : String.Pos.Raw) (stx : Syntax)
    (before : Command.State) : IO Command.State := do
  let async := needsAsync stx before
  let scope := before.scopes.head!
  let commandState := if !async then before else
    { before with
      scopes := { scope with opts := Elab.async.set scope.opts true } :: before.scopes.tail }
  let action : Frontend.FrontendM Command.State := do
    Frontend.runCommandElabM (Command.elabCommandTopLevel stx)
    Frontend.getCommandState
  let after ← (action.run { inputCtx := input }).run'
    { commandState, parserState := { pos := cmdPos }, cmdPos }
  unless async do return after
  -- Join before inspecting the command. Neither delayed errors nor proof
  -- InfoTrees may be lost to the next snapshot.
  let tasks : Language.SnapshotTree :=
    { element := { diagnostics := .empty }, children := after.snapshotTasks }
  return { after with
    scopes := before.scopes
    messages := tasks.getAll.foldl (fun log s => log ++ s.diagnostics.msgLog) after.messages
    infoState := after.infoState.substituteLazy.get
    snapshotTasks := #[] }

structure Step where
  stx : Syntax
  cmdPos : String.Pos.Raw
  parser : Parser.ModuleParserState
  /-- State after the command; `messages` includes the parser's. -/
  state : Command.State
  terminal : Bool

/-- Parse the next command in the scope of `state` and elaborate it. -/
def step (input : Parser.InputContext) (parser : Parser.ModuleParserState)
    (state : Command.State) : IO Step := do
  let scope := state.scopes.head!
  let context := { env := state.env, options := scope.opts, currNamespace := scope.currNamespace,
                   openDecls := scope.openDecls }
  let (stx, next, parseMessages) := Parser.parseCommand input context parser {}
  let after ← elabAt input parser.pos stx state
  return { stx, cmdPos := parser.pos, parser := next,
           state := { after with messages := parseMessages ++ after.messages },
           terminal := Parser.isTerminalCommand stx }

/-- Info trees of the last command, with all holes filled in. -/
def trees (state : Command.State) : Array InfoTree :=
  state.infoState.substituteLazy.get.trees.toArray

end Corpus.Frontend
