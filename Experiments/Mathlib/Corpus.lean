import Experiments.Mathlib.Frontend
import Experiments.Mathlib.Compare
import Experiments.Mathlib.Guard

/-!
`eye_corpus scan|probe|audit MODULE SOURCE REQUEST_JSON RESULT_JSONL`

`scan` lists every explicit proof of one original module. Candidate positions come
from the command syntax; the info trees decide which of them are proofs.
`probe` and `audit` are implemented by `Corpus.Guard`.
-/

open Lean Elab Meta

namespace Corpus.Scan

/-! ## What the info trees say about one command -/

private abbrev Span := Nat × Nat

private def span? (stx : Syntax) : Option Span :=
  stx.getRange? (canonicalOnly := true) |>.map fun r => (r.start.byteIdx, r.stop.byteIdx)

private structure Infos where
  /-- Non-binder terms by source range, outermost first. -/
  terms : Std.HashMap Span (ContextInfo × TermInfo) := {}
  /-- Source ranges that introduce a local name. -/
  binders : Std.HashSet Span := {}
  /-- Constants by the source position that names them. -/
  constants : Array (Nat × Name) := #[]
  /-- Declaration values: the declaration and whether its type is a proposition. -/
  values : Std.HashMap Span Term.DeclValueInfo := {}
  /-- The elaborated body of each declaration and the context it lives in. -/
  bodies : Std.HashMap Name (ContextInfo × LocalContext × Expr) := {}
  /-- The largest tactic state seen at a source range. -/
  tactics : Std.HashMap Span (ContextInfo × TacticInfo) := {}

private partial def firstTerm (ctx : ContextInfo) : InfoTree → Option (ContextInfo × TermInfo)
  | .context i t => i.mergeIntoOuter? (some ctx) |>.bind (firstTerm · t)
  | .node (.ofTermInfo i) _ => some (ctx, i)
  | .node i children => children.toArray.findSome? (firstTerm ((i.updateContext? (some ctx)).getD ctx))
  | .hole _ => none

private partial def collect (ctx? : Option ContextInfo) (infos : Infos) : InfoTree → Infos
  | .context i t => collect (i.mergeIntoOuter? ctx?) infos t
  | .hole _ => infos
  | .node info children => Id.run do
    let mut infos := infos
    if let some ctx := ctx? then
      match info with
      | .ofTermInfo i =>
        if let some s := span? i.stx then
          if i.isBinder then
            infos := { infos with binders := infos.binders.insert s }
          else
            unless infos.terms.contains s do infos := { infos with terms := infos.terms.insert s (ctx, i) }
            if let .const n _ := i.expr then
              infos := { infos with constants := infos.constants.push (s.1, n) }
      | .ofTacticInfo i =>
        if let some s := span? i.stx then
          if infos.tactics[s]?.all (·.2.goalsBefore.length < i.goalsBefore.length) then
            infos := { infos with tactics := infos.tactics.insert s (ctx, i) }
      | .ofCustomInfo i =>
        if let some v := i.value.get? Term.DeclValueInfo then
          if let some s := span? i.stx then infos := { infos with values := infos.values.insert s v }
        else if let some body := i.value.get? Term.BodyInfo then
          if let (some value, some decl) := (body.value?, ctx.parentDecl?) then
            if let some (c, t) := children.toArray.findSome? (firstTerm ctx) then
              infos := { infos with bodies := infos.bodies.insert decl (c, t.lctx, value) }
      | _ => pure ()
    let inner := info.updateContext? ctx?
    return children.foldl (collect inner) infos

/-! ## Source facts of one command -/

private structure Source where
  input : Parser.InputContext
  text : String

private def Source.slice (s : Source) (start stop : Nat) : String :=
  String.Pos.Raw.extract s.text ⟨start⟩ ⟨stop⟩

private def Source.line (s : Source) (pos : Nat) : Nat :=
  (s.input.fileMap.toPosition ⟨pos⟩).line

/-- The comments inside a chunk of whitespace and comments. -/
private partial def commentsOf (trivia : String) : Array String :=
  go trivia.toList #[]
where
  go : List Char → Array String → Array String
    | '-' :: '-' :: rest, out =>
      let (body, rest) := rest.span (· != '\n')
      go rest (out.push ("--" ++ String.ofList body))
    | '/' :: '-' :: rest, out => block rest 1 ['-', '/'] out
    | _ :: rest, out => go rest out
    | [], out => out
  block : List Char → Nat → List Char → Array String → Array String
    | '-' :: '/' :: rest, depth, acc, out =>
      let acc := '/' :: '-' :: acc
      if depth == 1 then go rest (out.push (String.ofList acc.reverse))
      else block rest (depth - 1) acc out
    | '/' :: '-' :: rest, depth, acc, out => block rest (depth + 1) ('-' :: '/' :: acc) out
    | c :: rest, depth, acc, out => block rest depth (c :: acc) out
    | [], _, acc, out => out.push (String.ofList acc.reverse)

private structure Leaves where
  /-- Start positions of source tokens. -/
  tokens : Std.HashSet Nat := {}
  /-- `:=` and `=>` tokens by the position where the next token starts. -/
  delimiters : Std.HashMap Nat Nat := {}
  /-- Comments with the position of the whitespace chunk holding them. -/
  comments : Array (Span × String) := #[]
  seen : Std.HashSet Nat := {}

private def Leaves.trivia (l : Leaves) (s : Substring.Raw) : Leaves :=
  let start := s.startPos.byteIdx
  if s.startPos == s.stopPos || l.seen.contains start then l else
    let span := (start, s.stopPos.byteIdx)
    { l with seen := l.seen.insert start,
             comments := l.comments ++ (commentsOf s.toString).map (span, ·) }

private partial def leaves (l : Leaves) : Syntax → Leaves
  | .node _ _ args => args.foldl leaves l
  | .atom (.original leading pos trailing _) val =>
    let l := (l.trivia leading).trivia trailing
    let l := if val == ":=" || val == "=>" then
      { l with delimiters := l.delimiters.insert trailing.stopPos.byteIdx pos.byteIdx } else l
    { l with tokens := l.tokens.insert pos.byteIdx }
  | .ident (.original leading pos trailing _) _ _ _ =>
    let l := (l.trivia leading).trivia trailing
    { l with tokens := l.tokens.insert pos.byteIdx }
  | _ => l

/-! ## Syntax classification -/

open Frontend (isQuotation)

/-- Subtrees that never hold an elaborated, replaceable proof. -/
private def isOpaqueKind (kind : SyntaxNodeKind) : Bool :=
  isQuotation kind ||
  kind == ``Parser.Command.docComment || kind == ``Parser.Command.moduleDoc ||
  kind == ``Parser.Term.attributes || kind == ``Parser.Command.declId ||
  kind == ``Parser.Term.binderTactic || kind == ``Parser.Term.structInstLVal ||
  kind == ``Parser.Term.hole || kind == ``Parser.Term.syntheticHole ||
  kind == ``Parser.Termination.terminationBy || kind == ``Parser.Termination.terminationBy?

private def isDeclValue (kind : SyntaxNodeKind) : Bool :=
  kind == ``Parser.Command.declValSimple || kind == ``Parser.Command.declValEqns ||
  kind == ``Parser.Command.whereStructInst

private def isCommandDeclaration (kind : SyntaxNodeKind) : Bool :=
  kind == ``Parser.Command.declaration || kind == `lemma

/-- `theorem`, `def` and friends always report a `DeclValueInfo`; `opaque` does not. -/
private def requiresValueInfo (stx : Syntax) : Bool :=
  if stx.getKind == `lemma then true else
    let body := stx[1].getKind
    body == ``Parser.Command.theorem || body == ``Parser.Command.definition ||
    body == ``Parser.Command.abbrev || body == ``Parser.Command.instance ||
    body == ``Parser.Command.example

private def keywordPos (stx : Syntax) : Option Nat :=
  stx.getPos? (canonicalOnly := true) |>.map (·.byteIdx)

/-- A `where` structure instance that lists no field. -/
private def isEmptyWhere (stx : Syntax) : Bool :=
  stx.isOfKind ``Parser.Command.whereStructInst &&
    (stx[1].getTailPos? (canonicalOnly := true)).isNone

/-! ## Units -/

/-- What the walk knows about the node it is visiting. -/
private structure Site where
  path : List Nat := []
  kind : String := "subterm"
  decl : Option Name := none
  /-- The declaration value itself, not a proof nested in it. -/
  theoremValue : Bool := false
  /-- Whether the source states the type expected here. -/
  typed : Bool := true
  required : Bool := false

private def Site.child (s : Site) (i : Nat) : Site :=
  { path := i :: s.path, decl := s.decl, typed := s.typed, required := s.required }

private structure Env where
  module : Name
  source : Source
  infos : Infos
  leaves : Leaves
  before : Environment
  after : Environment
  command : Nat
  commandSpan : Span

private structure Acc where
  units : Array Json := #[]
  /-- Source ranges of `units`, checked against an independent syntactic count. -/
  spans : Array Span := #[]
  /-- Proof right-hand sides and termination blocks found by that count. -/
  rhs : Nat := 0
  blocks : Nat := 0
  records : Array Compare.Record := #[]
  declarations : Array Json := #[]

private abbrev ScanM := ReaderT Env (StateRefT Acc IO)

/-- An elaborated proof found in the info trees. -/
private structure Proof where
  ctx : ContextInfo
  lctx : LocalContext
  value : Expr
  /-- The proposition, when the info tree states it; otherwise inferred from `value`. -/
  type? : Option Expr := none
  expected : Bool := true

/-- The proof at a node, if it is one. A `by` block has no term info: it is the
goal of the outermost tactic state covering it. -/
private def proofAt? (stx : Syntax) : ScanM (Option Proof) := do
  let some s := span? stx | return none
  let infos := (← read).infos
  let found? : Option Proof :=
    if stx.getKind == ``Parser.Term.byTactic then do
      let (ctx, info) ← infos.tactics[s]?
      let goal ← info.goalsBefore.head?
      let decl ← info.mctxBefore.findDecl? goal
      return { ctx := { ctx with mctx := info.mctxAfter }, lctx := decl.lctx,
               value := .mvar goal, type? := some decl.type }
    else
      infos.terms[s]?.map fun (ctx, info) =>
        { ctx, lctx := info.lctx, value := info.expr, expected := info.expectedType?.isSome }
  let some found := found? | return none
  let isProof ← found.ctx.runMetaM found.lctx do
    let e ← instantiateMVars found.value
    if e.hasSorry then return false
    try Meta.isProof e catch _ => return false
  return if isProof then some found else none

/-- Whether replacing `stx` would drop a goal of an enclosing `refine`. Holes
inside a nested tactic block belong to that block. -/
private partial def hasSyntheticHole (stx : Syntax) : Bool :=
  stx.isOfKind ``Parser.Term.syntheticHole ||
  (!stx.isOfKind ``Parser.Term.byTactic && !stx.isOfKind ``Parser.Term.byTactic' &&
    stx.getArgs.any hasSyntheticHole)

private def hasTactic (stx : Syntax) : Bool :=
  (stx.find? (·.isOfKind ``Parser.Term.byTactic)).isSome

/-- A hint must fit on one line. Join lines only where layout carries no meaning. -/
private def oneLine? (s : String) : Option String :=
  if !s.contains '\n' then some s else
  let joined := " ".intercalate ((s.splitOn "\n").map (·.trimAscii.copy) |>.filter (!·.isEmpty))
  let layout := ["--", "have ", "let ", "match ", "| ", "by ", "calc", "where", "suffices "]
  if layout.any (fun w => (s.splitOn w).length > 1) then none else some joined

/-- Byte ranges of nested proof positions, replaced by `?_` in a sketch. -/
private partial def holes (stx : Syntax) (isRoot : Bool) : ScanM (Array Span) := do
  let kind := stx.getKind
  if kind == ``Parser.Term.byTactic then
    return if isRoot then #[] else (span? stx).toArray
  let argument (a : Syntax) : ScanM (Array Span) := do
    if (← proofAt? a).isSome then return (span? a).toArray
    holes a false
  if kind == ``Parser.Term.app then
    let mut out ← holes stx[0] false
    for a in stx[1].getArgs do out := out ++ (← argument a)
    return out
  if kind == ``Parser.Term.anonymousCtor then
    let mut out := #[]
    for a in stx[1].getSepArgs do out := out ++ (← argument a)
    return out
  if kind == ``Parser.Term.paren then return ← holes stx[1] false
  if kind == ``Parser.Term.fun && stx[1].getKind == ``Parser.Term.basicFun then
    return ← holes stx[1][3] false
  return #[]

private def sketch? (stx : Syntax) (start stop : Nat) : ScanM (Option String) := do
  let found ← holes stx true
  if found.isEmpty then return none
  let source := (← read).source
  let mut out := ""
  let mut pos := start
  for (a, b) in found do
    out := out ++ source.slice pos a ++ "?_"
    pos := b
  return oneLine? (out ++ source.slice pos stop)

/-- Replace nested proofs that this command generated by their bodies. -/
private def inlineNewProofs (before : Environment) (e : Expr) : MetaM Expr :=
  Core.transform e (pre := fun e => do
    let .const n us := e.getAppFn | return .continue
    if before.contains n then return .continue
    let some (.thmInfo info) := (← getEnv).find? n | return .continue
    return .visit ((info.value.instantiateLevelParams info.levelParams us).betaRev e.getAppRevArgs))

/-- Complete terms recovered from the elaborated proof, most readable first. -/
private def delaborate (before : Environment) (e : Expr) : MetaM (Array String) := do
  -- Candidate terms are optional; a proof too deep to traverse simply has none.
  let some e ← tryCatchRuntimeEx (some <$> inlineNewProofs before e)
      (fun ex => do if ex.isInterrupt then throw ex else return none)
    | return #[]
  if e.hasMVar || e.getUsedConstants.any (!before.contains ·) then return #[]
  let mut out : Array String := #[]
  let mut options := #[`pp.proofs, `pp.deepTerms]
  for extra in [none, some `pp.fullNames, some `pp.explicit, some `pp.universes] do
    if let some o := extra then options := options.push o
    let text ← tryCatchRuntimeEx
      (withCurrHeartbeats <| withOptions (fun o => options.foldl (·.setBool · true) o) do
        return some ((← PrettyPrinter.ppExpr e).pretty 1000000))
      (fun ex => do if ex.isInterrupt then throw ex else return none)
    if let some text := text then
      if text.length ≤ 8000 && !text.contains '\n' && !text.contains '⋯' && !out.contains text &&
          (text.splitOn "._proof_").length == 1 then
        out := out.push text
  return out

/-- Theorems that already existed and that the proof uses, in source order first. -/
private def premises (start stop : Nat) (e : Expr) : ScanM (Array Name) := do
  let env ← read
  let named := (env.infos.constants.filter fun (p, _) => start ≤ p && p < stop).qsort
    fun a b => a.1 < b.1 || (a.1 == b.1 && Name.lt a.2 b.2)
  let mut todo : List Name := (named.map (·.2)).toList ++ e.getUsedConstants.toList
  let mut seen : NameSet := {}
  let mut out := #[]
  while !todo.isEmpty && out.size < 32 do
    let n := todo.head!
    todo := todo.tail!
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.after.find? n | continue
    if env.before.contains n then
      if ← (Meta.isProp info.type).run'.toIO' (coreContext env.source) { env := env.after } then
        out := out.push n
    else if let some value := info.value? (allowOpaque := true) then
      todo := value.getUsedConstants.toList ++ todo
  return out
where
  coreContext (source : Source) : Core.Context :=
    { fileName := source.input.fileName, fileMap := source.input.fileMap,
      options := Frontend.mathlibOptions, maxHeartbeats := 0 }

/-- Explicitly typed `have`s whose statement makes sense outside the proof. -/
private partial def haveTypes (stx : Syntax) (underHave : Bool) : Array Syntax :=
  let kind := stx.getKind
  if kind == ``Parser.Term.letIdDecl then
    let own := if underHave && stx[1].getNumArgs == 0 && stx[2].getNumArgs != 0 then
      #[stx[2][0][1]] else #[]
    own ++ haveTypes stx[4] false
  else
    let underHave := match kind with
      | .str _ s => (s.splitOn "ave").length > 1 || (underHave && kind == ``Parser.Term.letDecl)
      | _ => underHave
    stx.getArgs.flatMap (haveTypes · underHave)

private def intermediates (stx : Syntax) (lctx : LocalContext) : ScanM (Array String) := do
  let env ← read
  let mut out := #[]
  for type in haveTypes stx false do
    if out.size == 2 then break
    let some s := span? type | continue
    let some (ctx, info) := env.infos.terms[s]? | continue
    let text? ← info.runMetaM ctx do
      let t ← instantiateMVars info.expr
      if t.hasMVar || !(Lean.collectFVars {} t).fvarIds.all lctx.contains then return none
      if let some line := oneLine? (env.source.slice s.1 s.2) then return some line
      return oneLine? (← ppExpr t).pretty
    if let some text := text? then out := out.push text
  return out

private structure Shape where
  start : Nat
  stop : Nat
  measure : Nat
  kind : String
  goals : Nat := 1
  goal : String
  locals : Array String

private def emit (site : Site) (shape : Shape) (extra : List (String × Json)) : ScanM Unit := do
  let env ← read
  let { start, stop, measure, .. } := shape
  let text := env.source.slice measure stop
  let line := env.source.line measure
  let id := s!"{env.module}:{start}:{stop}"
  let decl := match site.decl with
    | some n => if n.getString! == "_example" then none else some (privateToUserName n).toString
    | none => none
  let comments := env.leaves.comments.filterMap fun ((a, b), c) =>
    if start ≤ a && b ≤ stop then some c else none
  let tokens := env.leaves.tokens.fold (init := 0) fun n p =>
    if measure ≤ p && p < stop then n + 1 else n
  let chars := text.foldl (init := 0) fun n c => if c == '\n' || c == '\r' then n else n + 1
  let unit := Json.mkObj <| [
    ("id", toJson id),
    ("module", toJson env.module.toString),
    ("decl", toJson decl),
    ("theorem", toJson site.theoremValue),
    ("kind", toJson shape.kind),
    ("command", toJson env.command),
    ("command_start", toJson env.commandSpan.1),
    ("command_end", toJson env.commandSpan.2),
    ("position", toJson (".".intercalate (site.path.reverse.map toString))),
    ("start", toJson start),
    ("end", toJson stop),
    ("measure_start", toJson measure),
    ("line", toJson line),
    ("lines", toJson (env.source.line stop - line + 1)),
    ("chars", toJson chars),
    ("tokens", toJson tokens),
    ("goals", toJson shape.goals),
    ("goal", toJson shape.goal),
    ("locals", toJson shape.locals),
    ("comments", toJson comments)] ++ extra
  modify fun a => { a with units := a.units.push unit, spans := a.spans.push (start, stop) }

private def localsOf : MetaM (Array String) := do
  let mut out := #[]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      out := out.push s!"{decl.userName} : {(← ppExpr decl.type).pretty}"
  return out

/-- Record one proof term. `stx` is its source, `e` its elaboration. -/
private def proofUnit (site : Site) (stx : Syntax) (proof : Proof) (start stop : Nat)
    (kind : String) (needsType : Bool) : ScanM Unit := do
  let env ← read
  let { ctx, lctx, value := e, type?, .. } := proof
  let id := s!"{env.module}:{start}:{stop}"
  let measure := if kind == "where" then start else env.leaves.delimiters[start]?.getD start
  let (e, goal, locals, record, axioms) ← ctx.runMetaM lctx do
    let e ← instantiateMVars e
    let type ← instantiateMVars (← match type? with
      | some type => pure type
      | none => inferType e)
    let mut axioms : NameSet := {}
    for n in e.getUsedConstants do
      for a in ← collectAxioms n do axioms := axioms.insert a
    let record ← Compare.snapshotUnit id type
    return (e, (← ppExpr type).pretty, ← localsOf, record, axioms.toArray.qsort Name.lt)
  modify fun a => { a with records := a.records.push record }
  let used ← premises start stop e
  let source := env.source.slice start stop
  let line? := if kind == "where" then none else oneLine? source
  let terms ← match line? with
    | some line =>
      if hasTactic stx then ctx.runMetaM lctx (delaborate env.before e)
      else pure #[line, s!"(show {(oneLine? goal).getD "_"} from {line})"]
    | none => ctx.runMetaM lctx (delaborate env.before e)
  let sketch ← if kind == "where" then pure none else sketch? stx start stop
  let inter ← intermediates stx lctx
  emit site { start, stop, measure, kind, goal, locals }
    [("premises", toJson (used.map Name.toString)),
     ("intermediates", toJson inter),
     ("sketch", toJson sketch),
     ("terms", toJson terms),
     ("annotation", toJson (if needsType then some goal else none)),
     ("axioms", toJson (axioms.map Name.toString))]

/-- Emit a unit if `stx` is a proof that a tactic can replace. -/
private def tryProof (site : Site) (stx : Syntax) : ScanM Bool := do
  if hasSyntheticHole stx then return false
  let some proof ← proofAt? stx | return false
  let some (start, stop) := span? stx | return false
  proofUnit site stx proof start stop site.kind (!site.typed || !proof.expected)
  return true

private def terminationUnit (site : Site) (stx : Syntax) : ScanM Unit := do
  let env ← read
  let seq := stx[1]
  let (some s, some (start, stop), some keyword) := (span? stx, span? seq, keywordPos stx)
    | throw <| IO.userError "decreasing_by without source range"
  let some (ctx, info) := env.infos.tactics[s]? <|> env.infos.tactics[(start, stop)]?
    | throw <| IO.userError s!"no goals recorded for decreasing_by at byte {keyword}"
  if info.goalsBefore.isEmpty then
    throw <| IO.userError s!"empty decreasing_by at byte {keyword}"
  let mut goals := #[]
  let mut locals := #[]
  let mut goalContexts : Array Json := #[]
  let mut constants : NameSet := {}
  let id := s!"{env.module}:{start}:{stop}"
  for goal in info.goalsBefore do
    let some decl := info.mctxBefore.findDecl? goal | throw <| IO.userError "unknown goal"
    let key := if info.goalsBefore.length == 1 then id else s!"{id}#{goals.size}"
    let (type, context, record) ← { ctx with mctx := info.mctxBefore }.runMetaM decl.lctx do
      let type ← instantiateMVars decl.type
      let record ← Compare.snapshotUnit key type
      return ((← ppExpr type).pretty, ← localsOf, record)
    modify fun a => { a with records := a.records.push record }
    if goals.isEmpty then locals := context
    goals := goals.push type
    goalContexts := goalContexts.push <| Json.mkObj [
      ("goal", toJson type), ("locals", toJson context)]
    constants := decl.type.getUsedConstants.foldl (·.insert ·) constants
  emit site { start, stop, measure := keyword, kind := "decreasing_by", goals := goals.size,
              goal := "\n\n".intercalate goals.toList, locals }
    [("goal_contexts", toJson goalContexts),
     ("premises", toJson (#[] : Array String)),
     ("intermediates", toJson (#[] : Array String)),
     ("sketch", Json.null),
     ("terms", toJson (#[] : Array String)),
     ("annotation", Json.null),
     ("axioms", toJson (#[] : Array String))]

mutual

/-- Visit a node in term position, taking the outermost proofs. -/
private partial def walk (site : Site) (stx : Syntax) : ScanM Unit := do
  let kind := stx.getKind
  if stx.isAtom || stx.isMissing || isOpaqueKind kind then return
  if kind == choiceKind then return ← walk site stx[0]
  if kind == ``Parser.Termination.decreasingBy then return ← terminationUnit site stx
  if isDeclValue kind then return ← declValue site stx
  if stx.isIdent then
    discard <| tryProof site stx
    return
  -- Structural nodes are not terms; their children are.
  if kind == ``Parser.Term.letIdDecl then
    walkChildren site stx [1, 2] walk
    return ← walk { site.child 4 with kind := "term", typed := stx[2].getNumArgs != 0 } stx[4]
  if kind == ``Parser.Term.letPatDecl then
    let n := stx.getNumArgs
    walkChildren site stx [n - 3] walk
    return ← walk { site.child (n - 1) with kind := "term", typed := stx[n - 3].getNumArgs != 0 }
      stx[n - 1]
  if kind == ``Parser.Term.structInstFieldDef then
    let n := stx.getNumArgs
    return ← walk { site.child (n - 1) with kind := "field" } stx[n - 1]
  if kind == ``Parser.Term.matchAlt then
    return ← walk { site.child 3 with kind := "equation" } stx[3]
  if kind == `Lean.calcStep then
    -- `relation := proof`
    walkChildren site stx [0] walk
    return ← walk { site.child 2 with kind := "term" } stx[2]
  if kind == ``Parser.Term.basicFun then
    walkBinders (site.child 0) stx[0]
    walkChildren site stx [1] walk
    return ← walk (site.child 3) stx[3]
  if kind == ``Parser.Term.explicitBinder then return ← walkChildren site stx [2, 3] walk
  if kind == ``Parser.Term.implicitBinder || kind == ``Parser.Term.strictImplicitBinder ||
      kind == ``Parser.Term.instBinder then
    return ← walkChildren site stx [2] walk
  if kind == ``Parser.Term.dotIdent then
    discard <| tryProof site stx
    return
  if kind == ``Parser.Term.namedArgument then return ← walkChildren site stx [3] walk
  if (span? stx).isSome then
    if ← tryProof site stx then return
  -- The field of a projection names a function; only its receiver is a term.
  if kind == ``Parser.Term.proj then return ← walkChildren site stx [0] walk
  if kind == ``Parser.Term.byTactic || kind == ``Parser.Term.byTactic' then
    return ← walkChildren site stx [1] walkTactic
  walkChildren site stx (List.range stx.getNumArgs) walk

private partial def walkChildren (site : Site) (stx : Syntax) (indices : List Nat)
    (visit : Site → Syntax → ScanM Unit) : ScanM Unit :=
  for i in indices do
    visit (site.child i) stx[i]

/-- Binders: only their types and defaults are terms; names and patterns are not. -/
private partial def walkBinders (site : Site) (stx : Syntax) : ScanM Unit := do
  let kind := stx.getKind
  if kind == ``Parser.Term.explicitBinder || kind == ``Parser.Term.implicitBinder ||
      kind == ``Parser.Term.strictImplicitBinder || kind == ``Parser.Term.instBinder then
    walk site stx
  else if kind == ``Parser.Term.typeAscription then
    walkChildren site stx [3] walk
  else if kind == nullKind then
    walkChildren site stx (List.range stx.getNumArgs) walkBinders

/-- Inside a tactic block that computes data, only explicit proof values count. -/
private partial def walkTactic (site : Site) (stx : Syntax) : ScanM Unit := do
  let kind := stx.getKind
  if isOpaqueKind kind then return
  if kind == ``Parser.Term.byTactic || kind == ``Parser.Term.letIdDecl ||
      kind == ``Parser.Term.letPatDecl || kind == `Lean.calcStep ||
      kind == ``Parser.Termination.decreasingBy then
    walk site stx
  else if kind == ``Parser.Tactic.exact || kind == ``Parser.Tactic.refine ||
      kind == ``Parser.Tactic.refine' then
    walkChildren site stx [1] walk
  else if kind == ``Parser.Tactic.apply then
    if stx[1].getKind == ``Parser.Term.app then
      walkChildren ((site.child 1).child 1) stx[1][1] (List.range stx[1][1].getNumArgs) walk
  else
    walkChildren site stx (List.range stx.getNumArgs) walkTactic

/-- `:= value`, pattern-matching equations, and `where` structure instances. -/
private partial def declValue (site : Site) (stx : Syntax) : ScanM Unit := do
  let env ← read
  let info? := (span? stx).bind (env.infos.values[·]?)
  if info?.isNone && site.required then
    throw <| IO.userError s!"declaration value without elaboration info at byte {keywordPos stx}"
  let kind := stx.getKind
  let decl := info?.map (·.declName) <|> site.decl
  let isProof := info?.any (·.isProof)
  -- Signature types are stated in the source exactly when the header has a type.
  let typed := info?.all fun i => (i.headerRef.find? (·.isOfKind ``Parser.Term.typeSpec)).isSome
  let site := { site with decl, required := false }
  if kind == ``Parser.Command.declValSimple then
    let value := { site.child 1 with kind := "term", theoremValue := isProof, typed }
    if isProof then
      unless ← tryProof value stx[1] do
        throw <| IO.userError s!"proof value could not be identified at byte {keywordPos stx}"
    else
      walk value stx[1]
    walkChildren site stx (List.range' 2 (stx.getNumArgs - 2)) walk
  else if kind == ``Parser.Command.declValEqns then
    -- matchAltsWhereDecls: alternatives, termination hints, local definitions
    let outer := (site.child 0)
    let alts := stx[0][0][0]
    for h : i in [0:alts.getNumArgs] do
      let alt := alts[i]
      let rhs := { (((outer.child 0).child 0).child i).child 3 with
                   kind := "equation", theoremValue := isProof }
      if isProof then
        unless ← tryProof rhs alt[3] do walk rhs alt[3]
      else walk rhs alt[3]
    walkChildren outer stx[0] (List.range' 1 (stx[0].getNumArgs - 1)) walk
  else if isEmptyWhere stx then
    -- Every field is inherited or defaulted: no proof is written here.
    walkChildren site stx [2] walk
  else
    -- "where" structInstFields whereDecls?
    let body := info?.bind fun i => env.infos.bodies[i.declName]?
    match isProof, body, keywordPos stx, stx[1].getTailPos? (canonicalOnly := true) with
    | true, some (ctx, lctx, value), some start, some stop =>
      proofUnit { site with theoremValue := true } (stx.setArg 2 mkNullNode)
        { ctx, lctx, value } start stop.byteIdx "where" false
      walkChildren site stx [2] walk
    | true, _, _, _ =>
      throw <| IO.userError s!"proof `where` without a body at byte {keywordPos stx}"
    | _, _, _, _ => walkChildren { site with typed := true } stx [1, 2] walk

end

private def isDualSpec (stx : Syntax) : Bool :=
  stx[0].isAtom && stx[0].getAtomVal ∈
    ["to_dual_for", "to_dual_insert_cast", "to_dual_insert_cast_fun"]

/-- Translation specifications can contain proofs in their values, just like declarations. -/
private partial def command (site : Site) (stx : Syntax) : ScanM Unit := do
  if isQuotation stx.getKind then return
  if isCommandDeclaration stx.getKind then
    walk { site with required := requiresValueInfo stx } stx
  else if isDualSpec stx then
    for h : i in [3:stx.getNumArgs] do walk (site.child i) stx[i]
  else if isDeclValue stx.getKind ||
      stx.isOfKind ``Parser.Term.byTactic || stx.isOfKind ``Parser.Term.byTactic' then
    walk site stx
  else
    for h : i in [0:stx.getNumArgs] do command (site.child i) stx[i]

/-! ## Cross-check -/

/-- The proof right-hand sides and termination blocks of one command, counted
from syntax and declaration headers only, independently of the walk above. -/
private partial def required (infos : Infos) (stx : Syntax) (rhs blocks : Array (Option Span)) :
    Array (Option Span) × Array (Option Span) := Id.run do
  let kind := stx.getKind
  if isQuotation kind then return (rhs, blocks)
  if kind == choiceKind then return required infos stx[0] rhs blocks
  let mut rhs := rhs
  let mut blocks := blocks
  if kind == ``Parser.Termination.decreasingBy then
    blocks := blocks.push (span? stx[1])
  else if isDeclValue kind && ((span? stx).bind (infos.values[·]?)).any (·.isProof) then
    if kind == ``Parser.Command.declValSimple then
      rhs := rhs.push (span? stx[1])
    else if kind == ``Parser.Command.declValEqns then
      for alt in stx[0][0][0].getArgs do rhs := rhs.push (span? alt[3])
    else if !isEmptyWhere stx then
      rhs := rhs.push <| do
        return ((← keywordPos stx), (← stx[1].getTailPos? (canonicalOnly := true)).byteIdx)
  for arg in stx.getArgs do
    (rhs, blocks) := required infos arg rhs blocks
  return (rhs, blocks)

/-- Fail unless each required range is a unit or lies inside one. -/
private def crossCheck (infos : Infos) (stx : Syntax) : ScanM Unit := do
  let (rhs, blocks) := required infos stx #[] #[]
  let spans := (← get).spans
  for expected in rhs ++ blocks do
    let some (a, b) := expected | throw <| IO.userError "proof position without source range"
    unless spans.any (fun (c, d) => c ≤ a && b ≤ d) do
      throw <| IO.userError s!"proof at bytes {a}-{b} was not listed"
  modify fun s => { s with rhs := s.rhs + rhs.size, blocks := s.blocks + blocks.size }

/-- How much an elaborated proof outside every unit matters at a source position. -/
private inductive Position
  /-- Every proof must be listed. -/
  | declaration
  /-- Outside declarations a lone identifier only names a fact, as in `alias`,
  `attribute` or a `variable` binder; anything built from it is a proof. -/
  | reference
  /-- Constructor patterns are not proofs. -/
  | pattern
  deriving BEq

private def covered (spans : Array Span) (s : Span) : Bool :=
  spans.any fun (a, b) => a ≤ s.1 && s.2 ≤ b

/-- Whether the goal of the `by` block at `s` is a proposition. -/
private def provesProp (s : Span) : ScanM (Option Bool) := do
  let some (ctx, info) := (← read).infos.tactics[s]? | return none
  let some goal := info.goalsBefore.head? | return none
  let some decl := info.mctxBefore.findDecl? goal | return none
  return some (← { ctx with mctx := info.mctxAfter }.runMetaM decl.lctx do
    Meta.isProp (← instantiateMVars decl.type))

/-- Independently of the walk, look up every source node in the info trees and fail
unless each elaborated proof lies inside a unit. Tactic scripts that compute data,
quotations, names and holes are not proof positions. -/
private partial def account (position : Position) (spans : Array Span) (stx : Syntax) :
    ScanM Unit := do
  let kind := stx.getKind
  let termination := kind == ``Parser.Termination.terminationBy ||
    kind == ``Parser.Termination.terminationBy?
  if stx.isAtom || stx.isMissing || (isOpaqueKind kind && !termination) then return
  -- Reorder indices name argument positions, not proofs.
  if kind == `Mathlib.Tactic.Translate.reorder then return
  if kind == choiceKind then return ← account position spans stx[0]
  let position :=
    if isCommandDeclaration kind || isDeclValue kind then .declaration
    else if termination then .reference
    else position
  let env ← read
  if let some s := span? stx then
    if covered spans s then return
    let unlisted (what : String) :=
      IO.userError s!"{env.module}: {what} at bytes {s.1}-{s.2} is not listed"
    if kind == ``Parser.Term.byTactic || kind == ``Parser.Term.byTactic' then
      match ← provesProp s with
      | some false => return
      | some true => throw <| unlisted "tactic proof"
      | none =>
        -- `show .. by` elaborates to a synthesized block; its contents are checked below.
        if kind == ``Parser.Term.byTactic then throw <| unlisted "unclassified tactic block"
    -- A list node is not a term: it spans exactly the children visited below.
    else if position != .pattern && kind != nullKind && !isDualSpec stx then
      if let some (ctx, info) := env.infos.terms[s]? then
        let isProof ← try
            info.runMetaM ctx do Meta.isProof (← instantiateMVars info.expr)
          catch e => throw <| unlisted s!"unclassified term ({e})"
        -- A binder is elaborated again as an occurrence of the variable it introduces.
        let binding := info.expr.consumeMData.isFVar && env.infos.binders.contains s
        if isProof && !binding && !(position == .reference && stx.isIdent) then
          throw <| unlisted "proof term"
  if kind == ``Parser.Term.basicFun then
    for binder in stx[0].getArgs do
      let k := binder.getKind
      if k == ``Parser.Term.explicitBinder || k == ``Parser.Term.implicitBinder ||
          k == ``Parser.Term.strictImplicitBinder || k == ``Parser.Term.instBinder then
        account position spans binder
      else if k == ``Parser.Term.typeAscription then
        account .pattern spans binder[1]
        account position spans binder[3]
      else account .pattern spans binder
    account position spans stx[1]
    account position spans stx[3]
    return
  for h : i in [0:stx.getNumArgs] do
    let child :=
      if (kind == ``Parser.Term.matchAlt && i == 1) ||
          (kind == ``Parser.Term.letPatDecl && i == 0) then .pattern
      else if isDualSpec stx && i ≥ 3 then .declaration
      else if (kind == ``Parser.Term.namedArgument && i == 1) ||
          (kind == ``Parser.Term.proj && i == 2) then .reference
      else position
    account child spans stx[i]

/-! ## Module -/

/-- Byte after the header's last token, where `import Eye` goes. -/
private def importAt (header : Syntax) : Nat :=
  header.getTailPos?.map (·.byteIdx) |>.getD 0

unsafe def run (module : Name) (path : System.FilePath) (request : Json)
    (result : System.FilePath) : IO UInt32 := do
  let types : System.FilePath := ← IO.ofExcept (request.getObjValAs? String "types")
  let text ← IO.FS.readFile path
  let loaded ← Frontend.load module text path.toString
  let source : Source := { input := loaded.input, text }
  let mut parser := loaded.parser
  let mut state := loaded.state
  let acc ← IO.mkRef ({} : Acc)
  let mut index := 0
  let mut commands : Array Span := #[]
  let mut privateExports : Array Nat := #[]
  repeat
    let step ← Frontend.step loaded.input parser state
    let errors ← Frontend.messageErrors step.state.messages
    unless errors.isEmpty do
      errors.forM (IO.eprintln ·)
      return 1
    let before := state.env
    let after := step.state.env
    let core : Core.Context :=
      { fileName := path.toString, fileMap := loaded.input.fileMap,
        options := Frontend.mathlibOptions, maxHeartbeats := 0 }
    let declarations ← (do
      (← Compare.newDecls before after).mapM Compare.snapshotDeclFull).toIO' core { env := after }
    for (records, summary) in declarations do
      acc.modify fun a => { a with records := a.records ++ records,
                                   declarations := a.declarations.push summary }
    if let some commandSpan := span? step.stx then
      if commandSpan.1 < commandSpan.2 then commands := commands.push commandSpan
      if Frontend.needsAsync step.stx state then
        privateExports := privateExports.push commandSpan.1
      let infos := (Frontend.trees step.state).foldl (collect none) {}
      let env : Env := { module, source, infos, leaves := leaves {} step.stx, before, after,
                         command := index, commandSpan }
      let listed := (← acc.get).spans.size
      ((do
        command {} step.stx
        crossCheck infos step.stx
        let spans := (← get).spans
        account .reference (spans.extract listed spans.size) step.stx).run env
          : StateRefT Acc IO Unit) acc
    index := index + 1
    parser := step.parser
    state := step.state
    if step.terminal then break
  let acc ← acc.get
  Compare.save types acc.records
  let footer := Json.mkObj [
    ("complete", toJson true),
    ("import_at", toJson (importAt loaded.header)),
    ("commands", toJson index),
    ("command_spans", toJson commands),
    ("private_exports", toJson privateExports),
    ("proof_rhs", toJson acc.rhs),
    ("termination_blocks", toJson acc.blocks),
    ("declarations", Json.arr acc.declarations)]
  IO.FS.writeFile result <| String.join <|
    (acc.units.push footer).toList.map fun j => j.compress ++ "\n"
  return 0

end Corpus.Scan

unsafe def main (args : List String) : IO UInt32 := do
  let [mode, module, source, request, result] := args
    | IO.eprintln "usage: eye_corpus scan|probe|audit MODULE SOURCE REQUEST_JSON RESULT_JSONL"
      return 2
  let request ← IO.ofExcept (Json.parse (← IO.FS.readFile request))
  let module := module.toName
  Corpus.Frontend.initLean
  match mode with
  | "scan" => Corpus.Scan.run module source request result
  | "probe" => Corpus.Guard.probe module (← IO.FS.readFile source) request result
  | "audit" => Corpus.Guard.audit module (← IO.FS.readFile source) request result
  | _ =>
    IO.eprintln s!"unknown mode: {mode}"
    return 2
