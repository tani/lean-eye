import Experiments.Mathlib.Frontend
import Experiments.Mathlib.Compare

/-! Acceptance boundary for generated `eye` proofs: the only syntax a candidate may
introduce, and the command-local elaboration checks used by `probe` and `audit`.
Nothing here imports Eye. `probe` and the plain `audit` match `eye`'s syntax kind by
name; the `refactor` audit learns the kinds of the whole tactic family by parsing. -/

open Lean Elab

namespace Corpus.Guard

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

private def eyeKind : Name := `Eye.eyeTac

/-! ## Syntax -/

/-- A token of the parsed source, as a byte interval. -/
structure Leaf where
  text : String
  start : Nat
  stop : Nat
  deriving Inhabited

partial def leaves (stx : Syntax) (acc : Array Leaf := #[]) : Array Leaf :=
  let push (info : SourceInfo) (acc : Array Leaf) (text : Unit → String) :=
    match info with
    | .original _ start _ stop =>
      if start < stop then acc.push ⟨text (), start.byteIdx, stop.byteIdx⟩ else acc
    | _ => acc
  match stx with
  | .atom info val => push info acc fun _ => val
  | .ident info raw _ _ => push info acc fun _ => raw.toString
  | .node _ kind args =>
    -- Alternatives of an ambiguous parse share their tokens.
    if kind == choiceKind then leaves args[0]! acc
    else args.foldl (fun acc arg => leaves arg acc) acc
  | .missing => acc

private def within (stx : Syntax) (lo hi : Nat) : Bool :=
  match stx.getRange? (canonicalOnly := true) with
  | some r => lo ≤ r.start.byteIdx && r.stop.byteIdx ≤ hi
  | none => false

open Frontend (isQuotation)

/-- Every call selected by `pick` inside the interval, with its enclosing nodes,
innermost first. Subtrees of a kind selected by `skip` are not searched. -/
private partial def findEye (pick skip : SyntaxNodeKind → Bool) (stx : Syntax) (lo hi : Nat)
    (parents : List Syntax) (acc : Array (Syntax × List Syntax)) :
    Array (Syntax × List Syntax) :=
  if pick stx.getKind then
    if within stx lo hi then acc.push (stx, parents) else acc
  else if stx.isOfKind choiceKind then
    findEye pick skip stx[0] lo hi parents acc
  else if skip stx.getKind then acc
  else
    stx.getArgs.foldl (fun acc arg => findEye pick skip arg lo hi (stx :: parents) acc) acc

private def squash (s : String) : String :=
  " ".intercalate <|
    (s.split Char.isWhitespace).toList.map (·.copy) |>.filter (!·.isEmpty)

private def texts (ls : Array Leaf) : List String := ls.toList.map (·.text)

/-- What the parsed replacement consists of. -/
structure Shape where
  annotation : Option Syntax
  /-- One array of hint terms per goal. -/
  hints : Array (Array Syntax)
  tokens : Nat

/-- Check that the source in `[lo, hi]` consists of exactly the requested `eye` calls:
`[:=] by eye [..]`, `(by eye [..] [: T])`, or, after `decreasing_by`, one call per goal. -/
def checkShape (source : String) (cmd : Syntax) (lo hi : Nat)
    (hints : Array (Array String)) : Except String Shape := do
  let all := leaves cmd
  if all.any fun l => (l.start < lo && lo < l.stop) || (l.start < hi && hi < l.stop) then
    throw "a token crosses the replacement boundary"
  let region := all.filter fun l => lo ≤ l.start && l.stop ≤ hi
  let found := findEye (· == eyeKind) (fun _ => false) cmd lo hi [] #[]
  unless !found.isEmpty && found.size == hints.size do
    throw s!"expected {hints.size} eye call(s), parsed {found.size}"
  let mut parsed := #[]
  for (tac, _) in found, expected in hints do
    unless tac[1].getNumArgs == 0 do throw "explicit fuel is not allowed"
    let terms := if tac[2].getNumArgs == 0 then #[] else tac[2][1].getSepArgs
    unless terms.size == expected.size do
      throw s!"expected {expected.size} hint(s), parsed {terms.size}"
    for term in terms, text in expected do
      if (text.splitOn "--").length > 1 || (text.splitOn "/-").length > 1 then
        throw "comments are not allowed inside hints"
      let some r := term.getRange? (canonicalOnly := true) | throw "hint without source range"
      unless squash (String.Pos.Raw.extract source r.start r.stop) == squash text do
        throw s!"parsed hint differs from the requested term: {text}"
    parsed := parsed.push terms
  let eyeTexts := found.toList.flatMap fun (tac, _) => texts (leaves tac)
  -- parents: tactic list, tacticSeq1Indented, tacticSeq, owner, ..
  let some (_, _ :: _ :: seq :: owner :: outer) := found[0]? | throw "eye outside a proof block"
  unless seq.isOfKind ``Parser.Tactic.tacticSeq && seq[0].isOfKind ``Parser.Tactic.tacticSeq1Indented do
    throw "eye must be a plain tactic block"
  unless seq[0][0].getSepArgs.size == found.size && (seq[0][0].getSepArgs.zip found).all
      (fun (a, b, _) => a == b) do
    throw "the tactic block contains something other than the eye calls"
  -- The delimiter introducing the unit is measured with it.
  let delimited := match (all.filter (·.stop ≤ lo)).back? with
    | some l => [":=", "=>", "decreasing_by"].contains l.text
    | none => false
  let tokens := region.size + if delimited then 1 else 0
  if owner.isOfKind ``Parser.Termination.decreasingBy then
    unless texts region == eyeTexts do throw "unexpected source around eye"
    return { annotation := none, hints := parsed, tokens }
  unless owner.isOfKind ``Parser.Term.byTactic && found.size == 1 do
    throw "eye must be the whole proof term"
  let body := "by" :: eyeTexts
  let actual := texts region
  if actual == body || actual == ":=" :: body || actual == "(" :: body ++ [")"] then
    return { annotation := none, hints := parsed, tokens }
  if let some asc := outer.head? then
    if asc.isOfKind ``Parser.Term.typeAscription then
      let type := asc[3]
      if actual == "(" :: body ++ ":" :: texts (leaves type) ++ [")"] then
        return { annotation := some type, hints := parsed, tokens }
  throw "unexpected source around eye"

/-- Tokens outside the replaced interval must be those of the original command. -/
def sameContext (original candidate : Syntax) (lo hi hi' : Nat) : Bool :=
  let a := leaves original
  let b := leaves candidate
  texts (a.filter (·.stop ≤ lo)) == texts (b.filter (·.stop ≤ lo)) &&
  texts (a.filter (hi ≤ ·.start)) == texts (b.filter (hi' ≤ ·.start))

/-! ## Forbidden constructs -/

private def forbiddenKind (kind : SyntaxNodeKind) : Bool :=
  [``Parser.Term.byTactic, ``Parser.Term.byTactic', ``Parser.Term.sorry, ``Parser.Term.unsafe,
    `Lean.byElab, `Lean.Parser.Term.set_option, `Lean.Parser.Term.open,
    `Lean.Parser.Term.doubleQuotedName, `Lean.Parser.Term.quotedName].contains kind ||
  isQuotation kind

private partial def findForbidden (stx : Syntax) : Option String :=
  match stx with
  | .node _ kind args =>
    if forbiddenKind kind then some s!"forbidden syntax {kind}"
    else args.findSome? findForbidden
  | .ident _ _ name _ =>
    if [`sorryAx, `sorry, `admit].contains name.eraseMacroScopes then
      some s!"forbidden name {name}"
    else none
  | _ => none

/-- Core notations such as `xs[i]` and `‹p›` expand to these automatic proofs. -/
private def benignBy (stx : Syntax) : Bool :=
  stx.isOfKind ``Parser.Term.byTactic &&
  let ls := texts (leaves stx[1])
  let ls := if ls.isEmpty then stx[1].getSubstring?.map (·.toString) |>.toList else ls
  ls == ["get_elem_tactic"] || ls == ["assumption"]

private partial def findForbiddenExpanded (stx : Syntax) : Option String :=
  match stx with
  | .node _ kind args =>
    if benignBy stx then none
    else if forbiddenKind kind then some s!"macro expansion yields forbidden syntax {kind}"
    else args.findSome? findForbiddenExpanded
  | .ident _ _ name _ =>
    if [`sorryAx, `Lean.ofReduceBool, `Lean.ofReduceNat].contains name.eraseMacroScopes then
      some s!"macro expansion yields {name}"
    else none
  | _ => none

private instance : MonadEnv (StateM Environment) := ⟨get, modify⟩

def axiomsOf (env : Environment) (name : Name) : Array Name :=
  (collectAxioms name : StateM Environment (Array Name)).run' env

private def badAxioms (env : Environment) (names : Array Name) : Array Name :=
  names.foldl (init := #[]) fun acc n =>
    (axiomsOf env n).foldl (init := acc) fun acc a =>
      if allowedAxioms.contains a || acc.contains a then acc else acc.push a

private def fromEye (env : Environment) (name : Name) : Bool :=
  match env.getModuleIdxFor? name with
  | some idx => env.header.moduleNames[idx.toNat]!.getRoot == `Eye
  | none => false

private partial def idents (stx : Syntax) (acc : Array Name := #[]) : Array Name :=
  match stx with
  | .ident _ _ name _ => acc.push name.eraseMacroScopes
  | .node _ _ args => args.foldl (fun acc a => idents a acc) acc
  | _ => acc

/-! ## Elaboration -/

/-- Parser and elaborator state positioned before a command. -/
structure Point where
  input : Parser.InputContext
  parser : Parser.ModuleParserState
  state : Command.State

private def runCommandElab (p : Point) (x : Command.CommandElabM α) : IO α :=
  (Frontend.runCommandElabM x |>.run { inputCtx := p.input }).run'
    { commandState := p.state, parserState := p.parser, cmdPos := p.parser.pos }

private def parse (p : Point) : Syntax × Parser.ModuleParserState × MessageLog :=
  let scope := p.state.scopes.head!
  Parser.parseCommand p.input
    { env := p.state.env, options := scope.opts, currNamespace := scope.currNamespace,
      openDecls := scope.openDecls }
    p.parser {}

/-- Constants added to the environment between two states of the same module. -/
def newConstants (before after : Environment) : Array ConstantInfo :=
  let old := before.toKernelEnv.constants
  after.toKernelEnv.constants.map₂.foldl (init := #[]) fun acc name info =>
    if old.contains name then acc else acc.push info

private def errorText (messages : MessageLog) : IO (Option String) := do
  let errors := messages.toList.filter (·.severity == .error)
  if errors.isEmpty then return none
  let text ← errors.take 3 |>.mapM (·.toString)
  return some (("\n".intercalate text).take 4000).copy

private def heartbeatsOf (messages : MessageLog) : IO Nat := do
  let mut total := 0
  for m in messages.toList do
    if m.severity == .information then
      let text ← m.data.toString
      if let some rest := text.dropPrefix? "eye-hb " then
        total := total + (rest.copy.trimAscii.toNat?.getD 0)
  return total

/-- Term information recorded for exactly this source node. -/
private def termInfos (trees : PersistentArray InfoTree) (stx : Syntax) :
    Array (ContextInfo × TermInfo) :=
  match stx.getRange? (canonicalOnly := true) with
  | none => #[]
  | some r => trees.foldl (init := #[]) fun acc tree =>
    tree.foldInfo (init := acc) fun ctx info acc =>
      match info with
      | .ofTermInfo ti =>
        if ti.stx.getRange? (canonicalOnly := true) == some r then acc.push (ctx, ti) else acc
      | _ => acc

/-- The invocations selected by `pick` in the replaced interval, with their goals. -/
private def eyeInfos (pick : SyntaxNodeKind → Bool) (trees : PersistentArray InfoTree)
    (lo hi : Nat) : Array (ContextInfo × TacticInfo) :=
  trees.foldl (init := #[]) fun acc tree =>
    tree.foldInfo (init := acc) fun ctx info acc =>
      match info with
      | .ofTacticInfo ti =>
        if pick ti.stx.getKind && within ti.stx lo hi then acc.push (ctx, ti) else acc
      | _ => acc

/-- Run in the context of the goal an `eye` call closed. -/
private def withGoal (info : ContextInfo × TacticInfo) (x : MVarId → MetaM α) : IO α := do
  let (ctx, ti) := info
  let some goal := ti.goalsBefore.head? | throw <| IO.userError "eye without a goal"
  { ctx with mctx := ti.mctxAfter }.runMetaM {} <| goal.withContext (x goal)

/-- Constants used by the elaborated proofs of the `eye` goals. -/
private def proofConstants (goals : Array (ContextInfo × TacticInfo)) : IO (Array Name) := do
  let mut used := #[]
  for info in goals do
    used := used ++ (← withGoal info fun goal => do
      return (← instantiateMVars (.mvar goal)).getUsedConstants)
  return used

private def isSketch (hint : Syntax) : Bool :=
  (hint.find? (·.isOfKind ``Parser.Term.syntheticHole)).isSome

private inductive HintClass | lemma' | intermediate | full
  deriving BEq

private def hintClass (trees : PersistentArray InfoTree) (goal : Option Expr)
    (hint : Syntax) : IO HintClass := do
  let some (ctx, ti) := (termInfos trees hint)[0]? | return .lemma'
  ti.runMetaM ctx do
    let e ← instantiateMVars ti.expr
    if ← Meta.isProp e then return .intermediate
    if e.consumeMData.isApp || e.consumeMData.isLambda then
      if !hint.isIdent then
        if let some type := goal then
          if ← Meta.withNewMCtxDepth (Meta.isDefEq (← Meta.inferType e) type) then return .full
    return .lemma'

/-- `bare`, `lemma`, `intermediate`, `sketch` or `full`; the strongest applicable one. -/
private def classify (trees : PersistentArray InfoTree)
    (goals : Array (ContextInfo × TacticInfo)) (shape : Shape) : IO String := do
  let all := shape.hints.flatten
  if all.isEmpty then return "bare"
  let mut classes := #[]
  for info in goals, hints in shape.hints do
    let goal ← withGoal info fun goal => do instantiateMVars (← goal.getType)
    -- A term with holes is not a complete proof, whatever its elaborated shape.
    for hint in hints.filter (!isSketch ·) do
      classes := classes.push (← hintClass trees (some goal) hint)
  if classes.contains .full then return "full"
  if all.any isSketch then return "sketch"
  return if classes.contains .intermediate then "intermediate" else "lemma"

/-- Static restrictions on the hints, checked against the environment before the command. -/
def checkHints (f : Point) (shape : Shape) : IO Unit := do
  let env := f.state.env
  let scope := f.state.scopes.head!
  let terms := shape.hints.flatten ++ shape.annotation.toList.toArray
  for hints in shape.hints do
    if (hints.filter isSketch).size > 1 then throw <| IO.userError "more than one proof sketch"
  for term in terms do
    if let some why := findForbidden term then throw <| IO.userError why
    let expanded ← runCommandElab f <|
      Command.liftCoreM <| liftMacroM <| expandMacros term fun _ => true
    if let some why := findForbiddenExpanded expanded then throw <| IO.userError why
    for id in idents expanded do
      for (name, _) in ResolveName.resolveGlobalName env scope.opts scope.currNamespace
          scope.openDecls id do
        if fromEye env name then throw <| IO.userError s!"hint refers to Eye declaration {name}"
        let bad := badAxioms env #[name]
        unless bad.isEmpty do throw <| IO.userError s!"hint {name} depends on axioms {bad}"

/-- No term elaborated from hint source may mention an Eye declaration. This also covers
names reached through dot notation; the reflection proofs `eye` builds itself are not
recorded at hint positions, so they stay allowed. -/
def checkElaboratedHints (env : Environment) (trees : PersistentArray InfoTree)
    (shape : Shape) : IO Unit := do
  let ranges := shape.hints.flatten.filterMap (·.getRange? (canonicalOnly := true))
  let used := trees.foldl (init := #[]) fun acc tree =>
    tree.foldInfo (init := acc) fun _ info acc =>
      match info with
      | .ofTermInfo ti =>
        match ti.stx.getRange? with
        | some r =>
          if ranges.any fun h => h.start ≤ r.start && r.stop ≤ h.stop then
            acc ++ ti.expr.getUsedConstants
          else acc
        | none => acc
      | _ => acc
  if let some name := used.find? (fromEye env) then
    throw <| IO.userError s!"hint refers to Eye declaration {name}"

/-- Axiom and safety restrictions on what a command produced. -/
def checkResult (before : Environment) (after : Command.State)
    (goals : Array (ContextInfo × TacticInfo)) : IO Unit := do
  let added := newConstants before after.env
  for info in added do
    if info matches .axiomInfo _ then throw <| IO.userError s!"new axiom {info.name}"
    if info.isUnsafe then throw <| IO.userError s!"unsafe declaration {info.name}"
  let names := added.map (·.name) ++ (← proofConstants goals)
  let bad := badAxioms after.env names
  unless bad.isEmpty do throw <| IO.userError s!"forbidden axioms: {bad}"

/-! ## Probe -/

structure Candidate where
  hash : String
  source : String
  hints : Array (Array String)
  deriving FromJson

structure Item where
  id : String
  start : Nat
  stop : Nat
  candidates : Array Candidate

instance : FromJson Item where
  fromJson? j := return {
    id := ← j.getObjValAs? String "id"
    start := ← j.getObjValAs? Nat "start"
    stop := ← j.getObjValAs? Nat "end"
    candidates := ← j.getObjValAs? (Array Candidate) "candidates" }

structure Outcome where
  diagnostic : String := ""
  ok : Bool := false
  heartbeats : Nat := 0
  tokens : Nat := 0
  classification : String := ""

private def slice (bytes : ByteArray) (a b : Nat) : IO String :=
  match String.fromUTF8? (bytes.extract a b) with
  | some s => pure s
  | none => throw <| IO.userError "offset is not a UTF-8 boundary"

/-- The candidate must declare what the original command declared, at the same types. -/
private def sameDeclarations (before : Environment) (original candidate : Command.State) :
    IO (Option String) := do
  for info in newConstants before original.env do
    if info.name.isInternalDetail then continue
    let some other := candidate.env.toKernelEnv.find? info.name
      | return some s!"declaration {info.name} is missing"
    unless other.levelParams.length == info.levelParams.length do
      return some s!"universe parameters of {info.name} changed"
    let type := other.type.instantiateLevelParams other.levelParams
      (info.levelParams.map Level.param)
    match Kernel.isDefEq candidate.env {} info.type type with
    | .ok true => pure ()
    | _ => return some s!"type of {info.name} changed"
  for info in newConstants before candidate.env do
    unless info.name.isInternalDetail || original.env.toKernelEnv.constants.contains info.name do
      return some s!"unexpected declaration {info.name}"
  return none

/-- Elaborate one command with the given replacements (sorted, disjoint), from the state
before the original command. The resulting state is discarded. -/
private def tryCommand (f : Point) (bytes : ByteArray) (step : Frontend.Step)
    (fuel : Nat) (changes : Array (Item × Candidate)) : IO Outcome := do
  let original := step.stx
  let stop := step.parser.pos.byteIdx
  let mut source := ""
  let mut copied := 0
  let mut delta : Int := 0
  let mut regions := #[]
  for (item, c) in changes do
    source := source ++ (← slice bytes copied item.start) ++ c.source
    let lo := (item.start + delta).toNat
    regions := regions.push (item, c, lo, lo + c.source.utf8ByteSize)
    delta := delta + c.source.utf8ByteSize - (item.stop - item.start : Int)
    copied := item.stop
  source := source ++ (← slice bytes copied bytes.size)
  let g : Point := { f with
    input := Parser.mkInputContext source f.input.fileName
    state := { f.state with
      messages := {}
      scopes := match f.state.scopes with
        | s :: rest => { s with opts := s.opts.set `eye.fuel fuel |>.set `eye.stats true } :: rest
        | [] => [] } }
  let (cmd, ps, messages) := parse g
  if let some text ← errorText messages then return { diagnostic := text }
  unless ps.pos.byteIdx == (stop + delta).toNat do
    return { diagnostic := "the replacement changes the command boundary" }
  let mut shapes := #[]
  let mut tokens := 0
  -- Compare context outside the whole edited interval, then each replacement's shape.
  let some (first, _, lo, _) := regions[0]? | return { diagnostic := "no replacement" }
  let some (last, _, _, hi') := regions.back? | return { diagnostic := "no replacement" }
  if regions.size == 1 then
    unless sameContext original cmd first.start last.stop hi' && lo == first.start do
      return { diagnostic := "the replacement changes the surrounding syntax" }
  for (_, c, lo, hi) in regions do
    match checkShape source cmd lo hi c.hints with
    | .error e => return { diagnostic := e }
    | .ok shape =>
      checkHints g shape
      shapes := shapes.push shape
      tokens := tokens + shape.tokens
  let after ← Frontend.elabAt g.input g.parser.pos cmd g.state
  let heartbeats ← heartbeatsOf after.messages
  if let some text ← errorText after.messages then
    return { diagnostic := text, heartbeats, tokens }
  let trees := after.infoState.substituteLazy.get.trees
  let goals := regions.map fun (_, _, lo, hi) => eyeInfos (· == eyeKind) trees lo hi
  for found in goals, shape in shapes do
    unless found.size == shape.hints.size do
      return { diagnostic := "not every eye call was elaborated", heartbeats, tokens }
    checkElaboratedHints after.env trees shape
  checkResult f.state.env after goals.flatten
  if let some why ← sameDeclarations f.state.env step.state after then
    return { diagnostic := why, heartbeats, tokens }
  let classes ← (goals.zip shapes).mapM fun (found, shape) => classify trees found shape
  let rank := ["full", "sketch", "intermediate", "lemma", "bare"]
  let classification := rank.find? classes.contains |>.getD "bare"
  return { ok := true, heartbeats, tokens, classification }

private def emit (out : IO.FS.Handle) (fields : List (String × Json)) : IO Unit :=
  out.putStrLn (Json.mkObj fields).compress

private def emitOutcome (out : IO.FS.Handle) (id hash : String) (o : Outcome) (ms : Nat) :
    IO Unit :=
  emit out [("id", id), ("hash", hash), ("ok", o.ok), ("diagnostic", o.diagnostic),
    ("seconds", toJson (ms.toFloat / 1000)), ("heartbeats", o.heartbeats),
    ("tokens", o.tokens), ("classification", o.classification)]

private def timed (x : IO Outcome) : IO (Outcome × Nat) := do
  let begin' ← IO.monoMsNow
  let outcome ← try x catch e => pure { diagnostic := (toString e |>.take 4000).copy }
  return (outcome, (← IO.monoMsNow) - begin')

/-- Try every candidate against the environment preceding its command. -/
def probe (module : Name) (source : String) (request : Json) (out : System.FilePath) :
    IO UInt32 := do
  let fuel ← IO.ofExcept <| request.getObjValAs? Nat "fuel"
  let combined ← IO.ofExcept <| request.getObjValAs? Bool "combined"
  let items ← IO.ofExcept <| request.getObjValAs? (Array Item) "items"
  let mut pending := items.qsort fun a b => a.start < b.start
  let bytes := source.toUTF8
  let loaded ← Frontend.load module source (module.toString (escape := false))
  let out ← IO.FS.Handle.mk out .write
  let mut parser := loaded.parser
  let mut state := loaded.state
  while !pending.isEmpty do
    let step ← Frontend.step loaded.input parser state
    let before : Point := { input := loaded.input, parser, state }
    let stop := step.parser.pos.byteIdx
    let here := pending.filter fun i => i.start < stop && i.stop ≤ stop
    let straddling := pending.filter fun i => i.start < stop && stop < i.stop
    pending := pending.filter fun i => !(i.start < stop)
    for item in straddling ++ here.filter (·.start < parser.pos.byteIdx) do
      for c in item.candidates do
        emitOutcome out item.id c.hash { diagnostic := "unit is not inside one command" } 0
    let here := here.filter (parser.pos.byteIdx ≤ ·.start)
    let broken ← errorText step.state.messages
    let attempt (changes : Array (Item × Candidate)) : IO (Outcome × Nat) := timed do
      if let some text := broken then
        return { diagnostic := s!"original command failed: {text}" }
      tryCommand before bytes step fuel changes
    if combined then
      unless here.isEmpty do
        let changes ← here.mapM fun item => do
          let some c := item.candidates[0]? | throw <| IO.userError s!"no candidate: {item.id}"
          return (item, c)
        let (outcome, ms) ← attempt changes
        for (item, c) in changes do emitOutcome out item.id c.hash outcome ms
    else
      for item in here do
        for c in item.candidates do
          let (outcome, ms) ← attempt #[(item, c)]
          emitOutcome out item.id c.hash outcome ms
    out.flush
    if step.terminal then break
    parser := step.parser
    state := step.state
  for item in pending do
    for c in item.candidates do
      emitOutcome out item.id c.hash { diagnostic := "unit not reached" } 0
  return 0

/-! ## Audit -/

structure AuditItem where
  id : String
  kind : String
  start : Nat
  stop : Nat
  hints : Array (Array String)

instance : FromJson AuditItem where
  fromJson? j := return {
    id := ← j.getObjValAs? String "id"
    kind := ← j.getObjValAs? String "kind"
    start := ← j.getObjValAs? Nat "start"
    stop := ← j.getObjValAs? Nat "end"
    hints := ← j.getObjValAs? (Array (Array String)) "hints" }

/-- The type-record keys of a unit: one per goal of a `decreasing_by` block. -/
private def goalKeys (id : String) (goals : Nat) : Array String :=
  if goals == 1 then #[id] else (Array.range goals).map fun i => s!"{id}#{i}"

/-- Well-founded recursion elaborates `decreasing_by` in a temporary environment and then
unfolds its auxiliary lemmas into the definition, so the recorded proof term cannot be
checked afterwards. Run the same `eye` call on the recorded goal again, in an environment
that keeps its auxiliaries; the proof inside the definition is audited with its declaration. -/
private def replayGoal (ctx : Compare.Ctx) (before : Environment) (key : String) (tactic : Syntax)
    (commandNames : Array Name) (goal : MVarId) : MetaM Compare.Report := do
  let type ← instantiateMVars (← goal.getType)
  let proof ← Meta.mkFreshExprMVar type
  let remaining ← (Tactic.run proof.mvarId! (Tactic.evalTactic tactic)).run'
  unless remaining.isEmpty do throwError "eye left goals open"
  if let some name := (← instantiateMVars proof).getUsedConstants.find? commandNames.contains then
    throwError "the proof depends on {name}, declared by its own command"
  Compare.auditUnit ctx before key type proof

private structure Audited where
  names : Array Name := #[]
  helperNames : Array Name := #[]
  ids : Array String := #[]
  eyes : Nat := 0
  violations : Array String := #[]
  axioms : NameSet := {}

/-! ## Refactor audit

Proofs may use any public Eye tactic, and the module may gain `private theorem`
helpers. Hints are read from the rewritten source rather than declared by the
request, and no hint may hand `eye` a finished proof. -/

/-- Syntax kinds of the public Eye tactics, as the loaded environment parses them. -/
private structure Family where
  eye : SyntaxNodeKind
  deep : SyntaxNodeKind
  enum : SyntaxNodeKind
  enumDeep : SyntaxNodeKind
  prop : SyntaxNodeKind

private def Family.contains (f : Family) (kind : SyntaxNodeKind) : Bool :=
  kind == f.eye || kind == f.deep || kind == f.enum || kind == f.enumDeep || kind == f.prop

private def eyeFamily (env : Environment) : Except String Family := do
  let kind (text : String) : Except String SyntaxNodeKind := do
    let kind := (← Parser.runParserCategory env `tactic text).getKind
    unless fromEye env kind do throw s!"`{text}` does not parse as an Eye tactic"
    return kind
  return { eye := ← kind "eye", deep := ← kind "eye!", enum := ← kind "eye_enum",
           enumDeep := ← kind "eye_enum!", prop := ← kind "eye_prop" }

/-- The hint terms of one call, after checking the exact argument structure of its kind. -/
private def callHints (family : Family) (call : Syntax) : Except String (Array Syntax) := do
  let kind := call.getKind
  let arity := if kind == family.eye then 3
    else if kind == family.deep || kind == family.enum then 2 else 1
  unless call.getNumArgs == arity do throw "malformed eye call"
  let fuel (group : Syntax) : Except String Unit :=
    unless group.getNumArgs == 0 || (group.getNumArgs == 5 && group[3].isNatLit?.isSome) do
      throw "malformed fuel"
  let terms (group : Syntax) : Except String (Array Syntax) :=
    if group.getNumArgs == 0 then pure #[]
    else if group.getNumArgs == 3 then pure group[1].getSepArgs
    else throw "malformed hint list"
  if kind == family.eye then
    fuel call[1]
    terms call[2]
  else if kind == family.deep then terms call[1]
  else
    if kind == family.enum then fuel call[1]
    return #[]

private partial def trivia (stx : Syntax) (acc : Array (Substring.Raw × Substring.Raw) := #[]) :
    Array (Substring.Raw × Substring.Raw) :=
  match stx with
  | .atom (.original leading _ trailing _) _ => acc.push (leading, trailing)
  | .ident (.original leading _ trailing _) .. => acc.push (leading, trailing)
  | .node _ kind args =>
    if kind == choiceKind then trivia args[0]! acc
    else args.foldl (fun acc arg => trivia arg acc) acc
  | _ => acc

/-- Whether a comment lies between two tokens of `stx`. The trivia separating tokens
consists of whitespace and comments only. -/
private def hasInnerComment (stx : Syntax) : Bool :=
  let all := trivia stx
  let blank (s : Substring.Raw) := s.toString.all Char.isWhitespace
  (Array.range all.size).any fun i =>
    let (leading, trailing) := all[i]!
    (i != 0 && !blank leading) || (i + 1 != all.size && !blank trailing)

/-- Check that `[lo, hi]` consists of exactly `count` Eye calls: `by C`, `(by C)` or
`(by C : T)`, preceded by `:=` for a former `where` block, or one call per goal after
`decreasing_by`. -/
private def checkCalls (family : Family) (cmd : Syntax) (lo hi count : Nat) (kind : String) :
    Except String Shape := do
  let all := leaves cmd
  if all.any fun l => (l.start < lo && lo < l.stop) || (l.start < hi && hi < l.stop) then
    throw "a token crosses the replacement boundary"
  let region := texts (all.filter fun l => lo ≤ l.start && l.stop ≤ hi)
  let found := findEye family.contains isQuotation cmd lo hi [] #[]
  unless found.size == count && 0 < count do
    throw s!"expected {count} eye call(s), parsed {found.size}"
  let calls := found.map (·.1)
  let hints ← calls.mapM fun call => do
    if hasInnerComment call then throw "comments are not allowed inside an eye call"
    callHints family call
  -- parents: tactic list, tacticSeq1Indented, tacticSeq, owner, ..
  let some (_, _ :: _ :: seq :: owner :: outer) := found[0]? | throw "eye outside a proof block"
  unless seq.isOfKind ``Parser.Tactic.tacticSeq && seq[0].isOfKind ``Parser.Tactic.tacticSeq1Indented do
    throw "eye must be a plain tactic block"
  unless seq[0][0].getSepArgs == calls do
    throw "the tactic block contains something other than the eye calls"
  let callTokens := calls.toList.flatMap fun call => texts (leaves call)
  let shape : Shape := { annotation := none, hints, tokens := region.length }
  if kind == "decreasing_by" then
    unless owner.isOfKind ``Parser.Termination.decreasingBy && region == callTokens do
      throw "unexpected source around eye"
    return shape
  unless (owner.isOfKind ``Parser.Term.byTactic || owner.isOfKind ``Parser.Term.byTactic') &&
      count == 1 do
    throw "eye must be the whole proof term"
  let body := "by" :: callTokens
  let actual := match kind == "where", region with
    | true, ":=" :: rest => rest
    | _, _ => region
  if actual == body || actual == "(" :: body ++ [")"] then return shape
  if let some asc := outer.head? then
    if asc.isOfKind ``Parser.Term.typeAscription && asc[1] == owner && asc[3].getNumArgs == 1 then
      let type := asc[3][0]
      if actual == "(" :: body ++ ":" :: texts (leaves type) ++ [")"] then
        if hasInnerComment type then throw "comments are not allowed inside a type ascription"
        if isSketch type then throw "synthetic holes are not allowed in a type ascription"
        return { shape with annotation := some type }
  throw "unexpected source around eye"

/-- A helper block holds only `private theorem name binders : type := by C`. Returns
the call's shape, the signature and the byte range of the proof. -/
private def checkHelper (family : Family) (cmd : Syntax) :
    Except String (Shape × Syntax × Nat × Nat) := do
  let form := "a helper must be `private theorem name binders : type := by <eye call>`"
  unless cmd.isOfKind ``Parser.Command.declaration && cmd.getNumArgs == 2 &&
      texts (leaves cmd[0]) == ["private"] do throw form
  let decl := cmd[1]
  unless decl.isOfKind ``Parser.Command.theorem && decl.getNumArgs == 4 &&
      decl[1].isOfKind ``Parser.Command.declId && decl[1][1].getNumArgs == 0 do throw form
  let signature := decl[2]
  let value := decl[3]
  unless value.isOfKind ``Parser.Command.declValSimple &&
      value[1].isOfKind ``Parser.Term.byTactic &&
      texts (leaves value) == ":=" :: texts (leaves value[1]) do throw form
  if (signature.find? fun s => s.isOfKind ``Parser.Term.binderTactic ||
      s.isOfKind ``Parser.Term.binderDefault).isSome then
    throw "binder defaults are not allowed in a helper"
  if isSketch signature then throw "synthetic holes are not allowed in a helper signature"
  if hasInnerComment signature then throw "comments are not allowed in a helper signature"
  let some range := value[1].getRange? (canonicalOnly := true) | throw "proof without source range"
  let lo := range.start.byteIdx
  let hi := range.stop.byteIdx
  return (← checkCalls family cmd lo hi 1 "term", signature, lo, hi)

/-- No proof term may be written into a type; hypotheses may be mentioned. -/
private def checkNoProofs (trees : PersistentArray InfoTree) (type : Syntax) : IO Unit := do
  let some range := type.getRange? (canonicalOnly := true)
    | throw <| IO.userError "type without source range"
  let infos := trees.foldl (init := #[]) fun acc tree =>
    tree.foldInfo (init := acc) fun ctx info acc =>
      match info with
      | .ofTermInfo ti =>
        if !ti.isBinder && within ti.stx range.start.byteIdx range.stop.byteIdx then
          acc.push (ctx, ti)
        else acc
      | _ => acc
  if infos.isEmpty then throw <| IO.userError "cannot inspect the written type"
  for (ctx, ti) in infos do
    let proof ← ti.runMetaM ctx do
      let e ← instantiateMVars ti.expr
      if e.consumeMData.isFVar then return false
      Meta.isProof e
    if proof then throw <| IO.userError "a proof term is written inside a type"

/-- The elaborated invocations matching the parsed calls, one goal after the other. -/
private def elaboratedCalls (family : Family) (trees : PersistentArray InfoTree) (lo hi count : Nat) :
    IO (Array (ContextInfo × TacticInfo)) := do
  let goals := eyeInfos family.contains trees lo hi
  unless goals.size == count do
    throw <| IO.userError s!"expected {count} elaborated eye goal(s), found {goals.size}"
  for h : i in [0:goals.size] do
    let (_, ti) := goals[i]
    unless ti.goalsBefore.length == count - i && ti.goalsAfter == ti.goalsBefore.drop 1 do
      throw <| IO.userError "each eye call must close exactly the next goal"
  return goals

private partial def unparenthesize (tokens : Array String) : Array String :=
  if tokens.size < 2 || tokens[0]! != "(" || tokens.back? != some ")" then tokens else
  let inner := tokens.extract 1 (tokens.size - 1)
  let depth := inner.foldl (init := some 0) fun depth t => depth.bind fun d =>
    if t == "(" then some (d + 1)
    else if t != ")" then some d
    else if d == 0 then none else some (d - 1)
  if depth == some 0 then unparenthesize inner else tokens

/-- The tokens of the original proof if it is a term, parsed in the command's scope. -/
private def originalTokens (f : Point) (kind original : String) :
    Except String (Option (Array String)) :=
  let scope := f.state.scopes.head!
  let input := Parser.mkInputContext original "<original>"
  let parsed := (Parser.andthenFn Parser.whitespace (Parser.categoryParserFn `term)).run input
    { env := f.state.env, options := scope.opts, currNamespace := scope.currNamespace,
      openDecls := scope.openDecls }
    (Parser.getTokenTable f.state.env) (Parser.mkParserState original)
  if parsed.allErrors.isEmpty && input.atEnd parsed.pos then
    .ok <| some <| unparenthesize (texts (leaves parsed.stxStack.back)).toArray
  -- A tactic block can never equal a hint, which may not contain `by`.
  else if kind == "where" || kind == "decreasing_by" || original.trimAsciiStart.startsWith "by" ||
      original.trimAsciiStart.startsWith "(by" then .ok none
  else .error "cannot parse the original proof to compare it with the hints"

/-- Making a bare RHS lemma's implicit instances explicit is not a new
proof sketch. Require a real non-instance hole in such an application. -/
private partial def checkExplicitSketch (trees : PersistentArray InfoTree) (hint : Syntax) : IO Unit := do
  if hint.isOfKind ``Parser.Term.paren then
    return ← checkExplicitSketch trees hint[1]
  unless hint.isOfKind ``Parser.Term.app && (texts (leaves hint[0])).head? == some "@" do return
  let args := hint[1].getArgs
  let some (ctx, ti) := (termInfos trees hint)[0]?
    | throw <| IO.userError "cannot inspect original lemma sketch"
  ti.runMetaM ctx do
    let term := ti.expr.consumeMData
    let mut type ← Meta.inferType term.getAppFn
    unless args.size == term.getAppArgs.size do throwError "ambiguous explicit sketch application"
    for arg in term.getAppArgs, written in args do
      let .forallE _ _ body bi ← Meta.whnf type | throwError "invalid sketch application"
      if !bi.isInstImplicit && isSketch written then return
      type := body.instantiate1 arg
    throwError "a sketch cannot just resupply the original proof's instance arguments"

/-- Reject hints that hand `eye` the finished proof of its goal. -/
private def checkHintPolicy (trees : PersistentArray InfoTree) (goal : ContextInfo × TacticInfo)
    (hints : Array Syntax) (original : Option (Array String)) : IO Unit := do
  for hint in hints do
    if isSketch hint then checkExplicitSketch trees hint
  let hints := hints.filter (!isSketch ·)
  if hints.isEmpty then return
  let type ← withGoal goal fun goal => do instantiateMVars (← goal.getType)
  for hint in hints do
    let some (ctx, ti) := (termInfos trees hint)[0]?
      | throw <| IO.userError s!"cannot inspect hint {hint.reprint.getD ""}"
    if original == some (unparenthesize (texts (leaves hint)).toArray) then
      throw <| IO.userError "a hint repeats the original proof"
    ti.runMetaM ctx do
      -- An identifier naming a global constant is an ordinary lemma reference.
      if hint.isIdent && ((← getLCtx).findFromUserName? hint.getId).isNone &&
          (ResolveName.resolveGlobalName ctx.env ctx.options ctx.currNamespace ctx.openDecls
            hint.getId).any (·.2.isEmpty) then
        return
      let e ← instantiateMVars ti.expr
      if e.hasMVar || e.hasSorry then throwError "incompletely elaborated hint {hint}"
      if ← Meta.isProof e then
        if ← Meta.withNewMCtxDepth (Meta.isDefEq (← Meta.inferType e) type) then
          throwError "hint {hint} is already a proof of the goal"

private structure RefactorItem where
  id : String
  kind : String
  start : Nat
  stop : Nat
  goals : Nat
  original : String
  column : Nat

private instance : FromJson RefactorItem where
  fromJson? j := return {
    id := ← j.getObjValAs? String "id"
    kind := ← j.getObjValAs? String "kind"
    start := ← j.getObjValAs? Nat "start"
    stop := ← j.getObjValAs? Nat "end"
    goals := ← j.getObjValAs? Nat "goals"
    original := ← j.getObjValAs? String "original"
    column := (j.getObjValAs? Nat "column").toOption.getD 0 }

private def RefactorItem.calls (item : RefactorItem) : Nat :=
  if item.kind == "decreasing_by" then item.goals else 1

private structure Block where
  start : Nat
  stop : Nat
  deriving Inhabited

private instance : FromJson Block where
  fromJson? j := return {
    start := ← j.getObjValAs? Nat "start"
    stop := ← j.getObjValAs? Nat "end" }

private def clip (s : String) : String := (s.take 4000).copy

private def emitItem (out : IO.FS.Handle) (id : String) (violations axioms : Array String) :
    IO Unit :=
  emit out [("id", id), ("ok", violations.isEmpty),
    ("diagnostic", clip ("\n".intercalate violations.toList)), ("axioms", toJson axioms)]

private def auditRefactor (module : Name) (source : String) (request : Json)
    (out : System.FilePath) : IO UInt32 := do
  let types ← IO.ofExcept <| request.getObjValAs? String "types"
  let items ← IO.ofExcept <| request.getObjValAs? (Array RefactorItem) "items"
  let helpers ← IO.ofExcept <| request.getObjValAs? (Array Block) "helpers"
  let declarations ← IO.ofExcept <| request.getObjValAs? (Array Json) "declarations"
  let loaded ← Frontend.load module source (module.toString (escape := false))
  let ctx ← Compare.load types declarations loaded.state.env
  let family ← IO.ofExcept <| eyeFamily loaded.state.env
  let bytes := source.toUTF8
  for block in helpers do
    unless block.start < block.stop && block.stop ≤ bytes.size do
      throw <| IO.userError s!"invalid helper range {block.start}-{block.stop}"
  let blank (a b : Nat) : IO Bool := return (← slice bytes a b).all Char.isWhitespace
  let out ← IO.FS.Handle.mk out .write
  let mut pending := items.qsort fun a b => a.start < b.start
  let mut all : Audited := {}
  let mut failed := false
  let mut helperCommands := 0
  -- The end of the last command accounted for in each helper block.
  let mut covered := helpers.map (·.start)
  let mut parser := loaded.parser
  let mut state := loaded.state
  repeat
    let step ← Frontend.step loaded.input parser state
    let before : Point := { input := loaded.input, parser, state }
    let after : Point := { input := loaded.input, parser := step.parser, state := step.state }
    let trees := step.state.infoState.substituteLazy.get.trees
    let stop := step.parser.pos.byteIdx
    let errors := (← Frontend.messageErrors step.state.messages).map clip
    -- Violations of the whole command, reported with each of its units.
    let mut command := errors
    all := { all with eyes := all.eyes +
      (findEye family.contains isQuotation step.stx 0 bytes.size [] #[]).size }
    let mut helper := false
    if let some range := step.stx.getRange? (canonicalOnly := true) then
      let a := range.start.byteIdx
      let b := range.stop.byteIdx
      if let some i := helpers.findIdx? (fun block => a < block.stop && block.start < b) then
        let block := helpers[i]!
        if block.start ≤ a && b ≤ block.stop then
          helper := true
          unless ← blank covered[i]! a do
            command := command.push s!"unexpected source in the helper block at byte {block.start}"
          covered := covered.set! i b
        else
          command := command.push s!"a command partially overlaps the helper block at byte {block.start}"
    let newNames ← runCommandElab after <|
      Command.liftCoreM <| Compare.newDecls before.state.env step.state.env
    if helper && newNames.isEmpty then
      command := command.push "a helper declared nothing"
    for name in newNames do
      if helper then
        unless isPrivateName name &&
            (step.state.env.toKernelEnv.find? name matches some (.thmInfo _)) do
          command := command.push s!"a helper may only declare private theorems: {name}"
      -- Failed declarations can contain metavariables absent from the final
      -- context. Their errors already reject every unit of this command.
      if errors.isEmpty then
        let report ← runCommandElab after <| Command.liftCoreM <|
          if helper then Compare.auditHelperDecl ctx before.state.env name
          else Compare.auditDecl ctx before.state.env name
        command := command ++ report.violations
        all := { all with axioms := report.axioms.foldl (fun set a => set.insert a.toName) all.axioms }
      all := if helper then { all with helperNames := all.helperNames.push name }
        else { all with names := all.names.push name }
    let mut proofs := #[]
    if helper then
      helperCommands := helperCommands + 1
      try
        let (shape, signature, lo, hi) ← IO.ofExcept <| checkHelper family step.stx
        checkHints before { shape with annotation := some signature }
        if errors.isEmpty then
          checkElaboratedHints step.state.env trees shape
          checkNoProofs trees signature
          let goals ← elaboratedCalls family trees lo hi 1
          for info in goals, hints in shape.hints do checkHintPolicy trees info hints none
          proofs := proofs ++ goals
      catch e =>
        command := command.push (clip s!"helper at byte {parser.pos.byteIdx}: {e}")
    let here := pending.filter (·.start < stop)
    pending := pending.filter fun i => !(i.start < stop)
    let mut rows := #[]
    for item in here do
      if !errors.isEmpty then
        rows := rows.push (item.id, #[], #[])
        continue
      let mut violations := #[]
      let mut axioms : Array String := #[]
      try
        if helper then throw <| IO.userError "unit inside a helper block"
        unless parser.pos.byteIdx ≤ item.start && item.stop ≤ stop do
          throw <| IO.userError "unit is not inside one command"
        unless item.kind == "decreasing_by" || item.goals == 1 do
          throw <| IO.userError "only decreasing_by may have several goals"
        let shape ← IO.ofExcept <|
          checkCalls family step.stx item.start item.stop item.calls item.kind
        checkHints before shape
        checkElaboratedHints step.state.env trees shape
        if let some type := shape.annotation then checkNoProofs trees type
        let goals ← elaboratedCalls family trees item.start item.stop item.calls
        -- The slice omits the first line's prefix, not later indentation.
        -- Recover its column so layout-sensitive `let` bodies parse as before.
        let original ← if shape.hints.all (·.all isSketch) then pure none
          else IO.ofExcept (originalTokens before item.kind
            (String.ofList (List.replicate item.column ' ') ++ item.original))
        for info in goals, hints in shape.hints do checkHintPolicy trees info hints original
        proofs := proofs ++ goals
        for info in goals, key in goalKeys item.id item.calls do
          let report ← withGoal info fun goal => do
            if item.kind == "decreasing_by" then
              replayGoal ctx before.state.env key info.2.stx newNames goal
            else
              Compare.auditUnit ctx before.state.env key (← goal.getType) (.mvar goal)
          violations := violations ++ report.violations
          axioms := axioms ++ report.axioms.filter (!axioms.contains ·)
          all := { all with ids := all.ids.push key }
      catch e => violations := violations.push (toString e)
      rows := rows.push (item.id, violations, axioms)
    -- Unchanged commands (including pre-existing unsafe metaprograms) were
    -- compared against their snapshots above. Check new proof dependencies here.
    if errors.isEmpty && (helper || !here.isEmpty) then
      try checkResult before.state.env step.state proofs
      catch e => command := command.push (clip (toString e))
    for (id, violations, axioms) in rows do
      let violations := command ++ violations
      failed := failed || !violations.isEmpty
      emitItem out id violations axioms
    all := { all with violations := all.violations ++ command }
    out.flush
    if step.terminal then break
    parser := step.parser
    state := step.state
  for item in pending do
    failed := true
    emitItem out item.id #["unit not reached"] #[]
  for block in helpers, reached in covered do
    unless block.start < reached && (← blank reached block.stop) do
      let why := s!"the helper block at byte {block.start} is not made of complete declarations"
      all := { all with violations := all.violations.push why }
  unless all.eyes == items.foldl (fun n i => n + i.calls) helperCommands do
    all := { all with violations := all.violations.push "eye calls outside the audited units" }
  let violations := all.violations ++ Compare.auditCompleteWith ctx all.names all.helperNames
    all.ids (items.flatMap fun i => goalKeys i.id i.calls)
  let complete := !failed && violations.isEmpty
  emit out [("complete", complete), ("import_at", loaded.parser.pos.byteIdx),
    ("declarations", toJson declarations),
    ("helpers", toJson all.helperNames.size),
    ("violations", toJson violations),
    ("axioms", toJson (all.axioms.toArray.map Name.toString))]
  return if complete then 0 else 1

/-- Audit the rewritten module against the declarations and types recorded from the original. -/
def audit (module : Name) (source : String) (request : Json) (out : System.FilePath) :
    IO UInt32 := do
  if (request.getObjValAs? Bool "refactor").toOption == some true then
    return ← auditRefactor module source request out
  let types ← IO.ofExcept <| request.getObjValAs? String "types"
  let items ← IO.ofExcept <| request.getObjValAs? (Array AuditItem) "items"
  let declarations ← IO.ofExcept <| request.getObjValAs? (Array Json) "declarations"
  let loaded ← Frontend.load module source (module.toString (escape := false))
  let ctx ← Compare.load types declarations loaded.state.env
  let out ← IO.FS.Handle.mk out .write
  let mut pending := items.qsort fun a b => a.start < b.start
  let mut all : Audited := {}
  let mut parser := loaded.parser
  let mut state := loaded.state
  repeat
    let step ← Frontend.step loaded.input parser state
    let before : Point := { input := loaded.input, parser, state }
    let after : Point := { input := loaded.input, parser := step.parser, state := step.state }
    let trees := step.state.infoState.substituteLazy.get.trees
    let stop := step.parser.pos.byteIdx
    for message in ← Frontend.messageErrors step.state.messages do
      all := { all with violations := all.violations.push message }
    all := { all with eyes := all.eyes +
      (findEye (· == eyeKind) (fun _ => false) step.stx 0 source.utf8ByteSize [] #[]).size }
    let newNames ← runCommandElab after <|
      Command.liftCoreM <| Compare.newDecls before.state.env step.state.env
    for name in newNames do
      let report ← runCommandElab after <|
        Command.liftCoreM <| Compare.auditDecl ctx before.state.env name
      all := { all with
        names := all.names.push name
        violations := all.violations ++ report.violations
        axioms := report.axioms.foldl (fun set a => set.insert a.toName) all.axioms }
    let here := pending.filter (·.start < stop)
    pending := pending.filter fun i => !(i.start < stop)
    let mut proofs := #[]
    for item in here do
      let mut violations := #[]
      let mut axioms : Array String := #[]
      try
        let shape ← IO.ofExcept <| checkShape source step.stx item.start item.stop item.hints
        checkHints before shape
        checkElaboratedHints step.state.env trees shape
        let goals := eyeInfos (· == eyeKind) trees item.start item.stop
        unless goals.size == item.hints.size do
          throw <| IO.userError s!"expected {item.hints.size} elaborated eye goal(s)"
        proofs := proofs ++ goals
        for info in goals, key in goalKeys item.id item.hints.size do
          let report ← withGoal info fun goal => do
            if item.kind == "decreasing_by" then
              replayGoal ctx before.state.env key info.2.stx newNames goal
            else
              Compare.auditUnit ctx before.state.env key (← goal.getType) (.mvar goal)
          violations := violations ++ report.violations
          axioms := axioms ++ report.axioms.filter (!axioms.contains ·)
          all := { all with ids := all.ids.push key }
      catch e => violations := violations.push (toString e)
      all := { all with violations := all.violations ++ violations }
      emit out [("id", item.id), ("ok", violations.isEmpty),
        ("diagnostic", "\n".intercalate violations.toList), ("axioms", toJson axioms)]
    try checkResult before.state.env step.state proofs
    catch e => all := { all with violations := all.violations.push (toString e) }
    if step.terminal then break
    parser := step.parser
    state := step.state
  unless all.eyes == items.foldl (fun n i => n + i.hints.size) 0 do
    all := { all with violations := all.violations.push "eye calls outside the audited units" }
  let violations := all.violations ++
    Compare.auditComplete ctx all.names all.ids (items.flatMap fun i => goalKeys i.id i.hints.size)
  let complete := violations.isEmpty
  emit out [("complete", complete), ("import_at", loaded.parser.pos.byteIdx),
    ("declarations", toJson declarations),
    ("violations", toJson violations),
    ("axioms", toJson (all.axioms.toArray.map Name.toString))]
  return if complete then 0 else 1

end Corpus.Guard
