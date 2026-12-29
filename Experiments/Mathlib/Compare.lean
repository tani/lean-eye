import Lean

/-!
Declaration and proof-unit snapshots of the original modules, and the audit of
the rewritten ones against them. Every check fails closed.

Closed types cross processes in a compacted region, which `load` reads without
any validation: the caller must only pass a file written by `save` in this
binary, whose hash it has verified.
-/

open Lean Meta

namespace Corpus.Compare

/-- A declaration or unit name with its closed type and universe parameters. -/
abbrev Record := Name × List Name × Expr

structure Report where
  ok : Bool
  violations : Array String
  axioms : Array String
  deriving ToJson

private def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Constants the Eye tactic itself writes into proof terms (its reflection checker).
No other declaration of an `Eye` module may appear in an audited proof. -/
private def isEyeInfrastructure (n : Name) : Bool :=
  let n := privateToUserName n
  -- A nested proof may be lifted into an auxiliary whose type mentions
  -- `eval` (the conclusion of `sound`) rather than its reduced proposition.
  n == `Eye.PropSearch.sound || n == `Eye.PropSearch.eval || n == `Eye.valuation ||
    (`Eye.PropSearch.Formula).isPrefixOf n

/-! ## Declarations of a command -/

private def isAuxiliary (env : Environment) (n : Name) : Bool :=
  (privateToUserName n).isInternalDetail || isReservedName env n || isMatcherCore env n

/-- User-level declarations added between two environments. -/
def newDecls (before after : Environment) : CoreM (Array Name) := do
  let added := after.constants.map₂.foldl (init := #[]) fun acc n _ =>
    if before.contains n || isAuxiliary after n then acc else acc.push n
  return added.qsort Name.lt

/-! ## Closed types -/

/-- Inline compiler-numbered nested proofs and matchers, whose names depend on the
proofs of a module and therefore need not survive a rewrite. With `generated`, also
inline every auxiliary constant of the current module, so that a definition body is
compared down to the code it actually runs. -/
private def expandAuxiliary (e : Expr) (generated : Bool := false) : CoreM Expr := do
  let env ← getEnv
  Core.transform e (pre := fun e => do
    let .const n us := e.getAppFn | return .continue
    let numberedProof := match n with
      | .str _ s => s.startsWith "_proof_"
      | _ => false
    let local' := generated && (env.getModuleIdxFor? n).isNone && isAuxiliary env n
    unless numberedProof || isMatcherCore env n || local' do return .continue
    let some info := env.find? n | return .continue
    -- Unsafe and partial constants may refer to themselves.
    if info.isUnsafe || info.isPartial then return .continue
    let some value := info.value? (allowOpaque := true) | return .continue
    let value := value.instantiateLevelParams info.levelParams us
    return .visit (value.betaRev e.getAppRevArgs))

/-- A proof edit above a `panic!` changes the position embedded by the elaborator.
Compare the order of the actual source sites, not absolute coordinates. Keep the
declaration, message and any explicitly supplied positions intact. -/
private def rankPanicPositions (e : Expr) : CoreM Expr := do
  if (e.find? (fun t => t.isConstOf ``panicWithPosWithDecl || t.isConstOf ``panicWithPos)).isNone then
    return e
  let file ← getFileMap
  let module := (← getEnv).mainModule.toString
  let site? (s : Expr) : Option (Nat × Nat) := do
    let .const n _ := s.getAppFn | none
    let i ← if n == ``panicWithPosWithDecl && s.getAppNumArgs == 7 then some 4
      else if n == ``panicWithPos && s.getAppNumArgs == 6 then some 3 else none
    let args := s.getAppArgs
    let position : Position := ⟨← args[i]!.nat?, ← args[i+1]!.nat?⟩
    let pos := file.ofPosition position
    guard <| args[2]! == mkStrLit module && file.toPosition pos == position &&
      ["panic!", "unreachable!", "assert!", "debug_assert!"].any fun keyword =>
        String.Pos.Raw.substrEq file.source pos keyword 0 keyword.utf8ByteSize
    return (i, pos.byteIdx)
  let (_, found) ← (Core.transform e (pre := fun s => do
    if let some (_, pos) := site? s then modify (·.push pos)
    return .continue) : StateT (Array Nat) CoreM Expr).run #[]
  let sites := (found.qsort (· < ·)).toList.eraseReps
  return e.replace fun s => do
    let (i, pos) ← site? s
    let args := s.getAppArgs.set! i (mkNatLit (sites.idxOf pos))
    return mkAppN s.getAppFn (args.set! (i+1) (mkNatLit 0))

/-- The shape of an expression: its structure, binder names and binder annotations,
with every proof blanked out. Statements can then be compared structurally although
the proofs embedded in them differ. -/
private def skeleton (e : Expr) : CoreM Expr := do
  let e ← expandAuxiliary e
  let e ← (Meta.transform e (pre := fun e => do
    return if ← Meta.isProof e then .done (mkConst `_proof) else .continue)).run'
  let e ← rankPanicPositions e
  Core.transform e (post := fun e => return .done <| match e with
    | .forallE n d b bi => .forallE n.eraseMacroScopes d b bi
    | .lam n d b bi => .lam n.eraseMacroScopes d b bi
    | .letE n t v b nonDep =>
      -- Postponing a `by` in a `do` loop can retain unused projections of
      -- the loop state. Drop only projections of an already bound pair.
      if !b.hasLooseBVar 0 && (v.isAppOfArity ``Prod.fst 3 || v.isAppOfArity ``Prod.snd 3) &&
          v.appArg!.isBVar then b.lowerLooseBVars 1 1
      else .letE n.eraseMacroScopes t v b nonDep
    | .mdata _ b => b
    | e => e)

/-- Snapshots and audits traverse whole definition bodies, beyond interactive limits. -/
private def unbounded (x : CoreM α) : CoreM α :=
  withTheReader Core.Context
    (fun c => { c with maxHeartbeats := 0, maxRecDepth := max c.maxRecDepth 100000 })
    (withoutExporting x)

/-- Close a unit goal over its local context, turning leftover universe
metavariables into parameters in order of occurrence. -/
private def closeGoal (goal : Expr) : MetaM (List Name × Expr) := do
  let goal ← instantiateMVars goal
  -- A `do` lift can occur in the goal or a user's binder. Close over
  -- implementation details only when required, in dependency order.
  let (_, fvars) ← (← getLCtx).foldrM (init := (collectFVars {} goal, #[]))
    fun decl (used, fvars) => do
      let value? := decl.value?
      let needed := used.fvarSet.contains decl.fvarId
      if !needed && (value?.isSome || decl.isImplementationDetail) then return (used, fvars)
      let type ← instantiateMVars decl.type
      -- Qq can leave the level argument of an unused match_eq unsolved.
      -- A dependency of the goal must still close, even in this case.
      if !needed && type.hasExprMVar then return (used, fvars)
      let mut used := collectFVars used type
      if let some value := value? then used := collectFVars used (← instantiateMVars value)
      return (used, fvars.push decl.toExpr)
  let closed ← instantiateMVars (← mkForallFVars fvars.reverse goal)
  let pending := (collectLevelMVars {} closed).result
  let closed := closed.replace fun
    | .sort u => some (.sort (replaceLevels pending u))
    | .const n us => some (.const n (us.map (replaceLevels pending)))
    | _ => none
  if closed.hasFVar || closed.hasMVar then
    throwError "goal cannot be closed over its local context: {closed}"
  let closed ← expandAuxiliary closed
  return ((collectLevelParams {} closed).params.toList, closed)
where
  replaceLevels (pending : Array LMVarId) (u : Level) : Level :=
    u.replace fun
      | .mvar id => (pending.idxOf? id).map fun i => .param (Name.mkSimple s!"_u{i}")
      | _ => none

private def unitKey (id : String) : Name := .str `_unit id

/-- Binder names, annotations and structure of a declaration type. -/
private def rawKey (n : Name) : Name := `_rawType ++ n

/-- The body of a definition that computes something. -/
private def valueKey (n : Name) : Name := `_value ++ n

/-- A body compared structurally: the source recursion of a recursive definition,
which its kernel value compiles away, or the value of an unsafe one. -/
private def sourceKey (n : Name) : Name := `_source ++ n

/-- Marks a declaration that was already `unsafe` in the original module. -/
private def unsafeKey (n : Name) : Name := `_unsafe ++ n

def snapshotUnit (id : String) (goal : Expr) : MetaM Record := do
  let (levels, type) ← closeGoal goal
  return (unitKey id, levels, type)

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

private def visibility (env : Environment) (n : Name) : String :=
  if isPrivateName n then "private" else if isProtected env n then "protected" else "public"

private def summary (env : Environment) (info : ConstantInfo) : Json :=
  Json.mkObj [
    ("name", toJson info.name.toString),
    ("kind", toJson (kind info)),
    ("visibility", toJson (visibility env info.name)),
    ("levels", toJson (info.levelParams.map Name.toString))]

/-- The bodies of a declaration that a rewrite must preserve. Proofs have none. -/
private def computedBodies (info : ConstantInfo) : CoreM (Option Expr × Option Expr) := do
  if info matches .thmInfo _ then return (none, none)
  if ← (Meta.isProp info.type).run' then return (none, none)
  -- The kernel cannot compare unsafe terms.
  if info.isUnsafe then
    return (none, ← (info.value? (allowOpaque := true)).mapM skeleton)
  let value ← (info.value? (allowOpaque := true)).mapM (expandAuxiliary · (generated := true))
  let recursive ← match (← getEnv).find? (Compiler.mkUnsafeRecName info.name) with
    | some aux => (aux.value? (allowOpaque := true)).mapM skeleton
    | none => pure none
  return (value, recursive)

/-- Every record of a declaration, its type record first, and its JSON summary. -/
def snapshotDeclFull (n : Name) : CoreM (Array Record × Json) := unbounded do
  let info ← getConstInfo n
  let levels := info.levelParams
  let mut records : Array Record :=
    #[(n, levels, ← expandAuxiliary info.type), (rawKey n, levels, ← skeleton info.type)]
  let (value, source) ← computedBodies info
  if let some value := value then records := records.push (valueKey n, levels, value)
  if let some body := source then records := records.push (sourceKey n, levels, body)
  if info.isUnsafe then records := records.push (unsafeKey n, levels, info.type)
  return (records, summary (← getEnv) info)

/-- The type record of a declaration and its JSON summary. -/
def snapshotDecl (n : Name) : CoreM (Record × Json) := do
  let (records, info) ← snapshotDeclFull n
  return (records[0]!, info)

/-! ## Storage -/

private unsafe def saveImpl (path : System.FilePath) (records : Array Record) : IO Unit :=
  discard <| CompactedRegion.save path `Corpus.types records #[] none

@[implemented_by saveImpl]
opaque save (path : System.FilePath) (records : Array Record) : IO Unit

/-- The region stays mapped for the life of the process. -/
private unsafe def readImpl (path : System.FilePath) : IO (Array Record) :=
  return (← CompactedRegion.read (α := Array Record) path #[]).1

@[implemented_by readImpl]
private opaque read (path : System.FilePath) : IO (Array Record)

/-! ## Audit -/

structure Ctx where
  types : Std.HashMap Name (List Name × Expr)
  /-- Expected declaration summaries, keyed by name. -/
  declarations : Std.HashMap String Json
  /-- Modules the original module imports transitively, ignoring every `Eye` edge. -/
  modules : NameSet

private def originalModules (env : Environment) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := env.header.imports.map (·.module)
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    if m.getRoot == `Eye || seen.contains m then continue
    seen := seen.insert m
    if let some i := env.header.moduleNames.idxOf? m then
      todo := todo ++ env.header.moduleData[i]!.imports.map (·.module)
  return seen

def load (types : System.FilePath) (declarations : Array Json) (env : Environment) : IO Ctx := do
  let mut expected : Std.HashMap String Json := {}
  for d in declarations do
    let name ← IO.ofExcept (d.getObjValAs? String "name")
    if expected.contains name then throw <| IO.userError s!"duplicate declaration: {name}"
    expected := expected.insert name d
  let mut records : Std.HashMap Name (List Name × Expr) := {}
  for (name, type) in ← read types do
    if records.contains name then throw <| IO.userError s!"duplicate type record: {name}"
    records := records.insert name type
  return { types := records, declarations := expected, modules := originalModules env }

private def kernelCheck (lctx : LocalContext) (e type : Expr) : CoreM (Option String) := do
  let env := (← getEnv).setExporting false
  match Kernel.check env lctx e with
  | .error err => return some s!"kernel rejects: {← (err.toMessageData (← getOptions)).toString}"
  | .ok inferred =>
    match Kernel.isDefEq env lctx inferred type with
    | .ok true => return none
    | .ok false => return some "kernel: type mismatch"
    | .error err => return some s!"kernel rejects: {← (err.toMessageData (← getOptions)).toString}"

/-- Compare closed types up to kernel definitional equality, matching universe
parameters by position. -/
private def compareType (ctx : Ctx) (key : Name) (levels : List Name) (type : Expr) :
    CoreM (Option String) := do
  let some (oldLevels, oldType) := ctx.types[key]? | return some "no original type record"
  unless oldLevels.length == levels.length do return some "universe parameter count changed"
  let oldType := oldType.instantiateLevelParams oldLevels (levels.map mkLevelParam)
  let env := (← getEnv).setExporting false
  -- `isDefEq` assumes well-typed arguments; the original may name constants now absent.
  if let .error _ := Kernel.check env {} oldType then
    return some "original type does not type-check in the rewritten environment"
  match Kernel.isDefEq env {} oldType type with
  | .ok true => return none
  | _ => return some "type changed"

/-- Compare binder names, annotations and structure, matching universe parameters by
position. -/
private def compareShape (ctx : Ctx) (key : Name) (levels : List Name) (shape : Expr) :
    Option String := Id.run do
  let some (oldLevels, old) := ctx.types[key]? | return some "no original shape record"
  unless oldLevels.length == levels.length do return some "universe parameter count changed"
  let params := levels.map mkLevelParam
  if (old.instantiateLevelParams oldLevels params).equal
      (shape.instantiateLevelParams levels params) then return none
  return some "binder names or structure changed"

/-- Compare definition bodies up to kernel definitional equality, which identifies
any two proofs of the same proposition. -/
private def compareValue (ctx : Ctx) (key : Name) (levels : List Name) (value : Expr) :
    CoreM (Option String) := do
  let some (oldLevels, old) := ctx.types[key]? | return some "no original value record"
  unless oldLevels.length == levels.length do return some "universe parameter count changed"
  let params := levels.map mkLevelParam
  let old := old.instantiateLevelParams oldLevels params
  let value := value.instantiateLevelParams levels params
  if old == value then return none
  let env := (← getEnv).setExporting false
  if let .error _ := Kernel.check env {} old then
    return some "original value does not type-check in the rewritten environment"
  match Kernel.isDefEq env {} old value with
  | .ok true => return none
  | _ => return some "value changed"

/-- Whether `n`, or the declaration generating it, was unsafe in the original. -/
private def originallyUnsafe (ctx : Ctx) : Name → Bool
  | .anonymous => false
  | n@(.str p _) | n@(.num p _) => ctx.types.contains (unsafeKey n) || originallyUnsafe ctx p

/-- Why `root` may not be used, following every constant the current command
generated so that an auxiliary cannot hide a dependency. -/
private partial def checkProvenance (ctx : Ctx) (before : Environment) (roots : Array Name) :
    CoreM (Array String) := do
  let env := (← getEnv).setExporting false
  let mut violations := #[]
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if m.getRoot == `Eye then
        unless isEyeInfrastructure n do violations := violations.push s!"depends on Eye: {n}"
      else unless ctx.modules.contains m do
        violations := violations.push s!"not imported originally: {n} (from {m})"
    else unless before.contains n do
      let some info := env.find? n
        | violations := violations.push s!"unknown constant: {n}"
      if (info.isUnsafe || info.isPartial) && !originallyUnsafe ctx n then
        violations := violations.push s!"unsafe or partial: {n}"
      if info matches .axiomInfo _ then
        violations := violations.push s!"new axiom: {n}"
      todo := todo ++ info.type.getUsedConstants
      if let some value := info.value? (allowOpaque := true) then
        todo := todo ++ value.getUsedConstants
      if let .inductInfo v := info then todo := todo ++ v.ctors.toArray
  return violations

private def report (ctx : Ctx) (before : Environment) (roots : Array Name)
    (violations : Array String) : CoreM Report := do
  let mut used : NameSet := {}
  for n in roots do
    for a in ← collectAxioms n do used := used.insert a
  let axioms := used.toArray.qsort Name.lt
  -- Originally unsafe code carries the compiler's proof placeholder.
  let forbidden := axioms.filter fun a =>
    !allowedAxioms.contains a && !(a == ``lcProof && roots.all (originallyUnsafe ctx))
  let violations := violations ++ (← checkProvenance ctx before roots) ++
    forbidden.map (s!"forbidden axiom: {·}")
  return { ok := violations.isEmpty, violations, axioms := axioms.map Name.toString }

/-- Audit a user declaration added by the current command. -/
def auditDecl (ctx : Ctx) (before : Environment) (n : Name) : CoreM Report := unbounded do
  let info ← getConstInfo n
  let mut violations := #[]
  match ctx.declarations[n.toString]? with
  | none => violations := violations.push s!"unexpected declaration: {n}"
  | some expected =>
    let actual := summary (← getEnv) info
    for field in ["kind", "visibility"] do
      unless (actual.getObjVal? field).toOption == (expected.getObjVal? field).toOption do
        violations := violations.push s!"{field} changed: {n}"
    if let some err ← compareType ctx n info.levelParams (← expandAuxiliary info.type) then
      violations := violations.push s!"{err}: {n}"
    if let some err := compareShape ctx (rawKey n) info.levelParams (← skeleton info.type) then
      violations := violations.push s!"{err}: {n}"
    let (value, source) ← computedBodies info
    match value with
    | some value =>
      if let some err ← compareValue ctx (valueKey n) info.levelParams value then
        violations := violations.push s!"{err}: {n}"
    | none =>
      if ctx.types.contains (valueKey n) then
        violations := violations.push s!"definition body removed: {n}"
    match source with
    | some body =>
      if let some err := compareShape ctx (sourceKey n) info.levelParams body then
        violations := violations.push s!"source body: {err}: {n}"
    | none =>
      if ctx.types.contains (sourceKey n) then
        violations := violations.push s!"source body removed: {n}"
  -- The kernel rejects unsafe terms outright; an original one is compared above.
  unless info.isUnsafe && originallyUnsafe ctx n do
    if let some value := info.value? (allowOpaque := true) then
      if let some err ← kernelCheck {} value info.type then
        violations := violations.push s!"{err}: {n}"
  report ctx before #[n] violations

/-- Audit a lemma the rewrite adds: a new private theorem that hides no name. -/
def auditHelperDecl (ctx : Ctx) (before : Environment) (n : Name) : CoreM Report :=
  unbounded do
    let info ← getConstInfo n
    let userName := privateToUserName n
    let mut violations := #[]
    unless info matches .thmInfo _ do
      violations := violations.push s!"helper is not a theorem: {n}"
    unless isPrivateName n do violations := violations.push s!"helper is not private: {n}"
    if before.contains n || before.contains userName ||
        ctx.declarations.contains n.toString || ctx.declarations.contains userName.toString then
      violations := violations.push s!"helper name collides: {n}"
    match info.value? (allowOpaque := true) with
    | some value =>
      if let some err ← kernelCheck {} value info.type then
        violations := violations.push s!"{err}: {n}"
    | none => violations := violations.push s!"helper without a proof: {n}"
    report ctx before #[n] violations

/-- Audit one elaborated proof; must run in the local context of the unit. -/
def auditUnit (ctx : Ctx) (before : Environment) (id : String) (goal proof : Expr) :
    MetaM Report := do
  let goal ← instantiateMVars goal
  let proof ← instantiateMVars proof
  -- In a dependent binder such as ∃ x h, P x h, the local type of h
  -- may have been assigned only after the tactic's context was captured.
  let lctx ← instantiateLCtxMVars (← getLCtx)
  let (levels, closed) ← closeGoal goal
  let mut violations := #[]
  if let some err ← compareType ctx (unitKey id) levels closed then
    violations := violations.push s!"{err}: {id}"
  if goal.hasLevelMVar && !goal.hasExprMVar && !proof.hasExprMVar then
    -- The tactic snapshot can predate header universe generalization.
    -- Generalize only levels in the goal. The kernel still checks the
    -- entire proof, and independent unsolved proof levels are rejected.
    let err ← withoutModifyingState do
      let used := lctx.foldl (fun s d => collectLevelParams s d.type) (collectLevelParams {} goal)
      let rigid := (← getMCtx).levelMVarToParam (fun n => used.params.contains n) (fun _ => false) goal
      setMCtx rigid.mctx
      let rigidProof ← instantiateMVars proof
      if rigidProof.hasMVar then return some "unresolved proof levels"
      kernelCheck (← instantiateLCtxMVars lctx) rigidProof rigid.expr
    if let some err := err then violations := violations.push s!"{err}: {id}"
  else if proof.hasMVar || goal.hasMVar then
    violations := violations.push s!"unresolved metavariables: {id}"
  else if let some err ← kernelCheck lctx proof goal then
    violations := violations.push s!"{err}: {id}"
  -- Local definitions are part of the proof's dependencies.
  let mut roots := proof.getUsedConstants ++ goal.getUsedConstants
  for decl in lctx do
    roots := roots ++ decl.type.getUsedConstants
    if let some value := decl.value? then roots := roots ++ value.getUsedConstants
  report ctx before roots violations

/-- Declarations and units that are missing from, or foreign to, the rewritten module. -/
def auditComplete (ctx : Ctx) (seenNames : Array Name) (seenIds expectedIds : Array String) :
    Array String := Id.run do
  let names : Std.HashSet String := .ofArray (seenNames.map Name.toString)
  let ids : Std.HashSet String := .ofArray seenIds
  let expected : Std.HashSet String := .ofArray expectedIds
  let mut violations := #[]
  for (name, _) in ctx.declarations do
    unless names.contains name do violations := violations.push s!"missing declaration: {name}"
  for id in expectedIds do
    unless ids.contains id do violations := violations.push s!"unit not audited: {id}"
  for id in seenIds do
    unless expected.contains id do violations := violations.push s!"unexpected unit: {id}"
  return violations.qsort (· < ·)

/-- `auditComplete` for a rewrite that may add lemmas: `seenNames` must be exactly the
original declarations, `helperNames` distinct additions, and every unit audited once. -/
def auditCompleteWith (ctx : Ctx) (seenNames helperNames : Array Name)
    (seenIds expectedIds : Array String) : Array String := Id.run do
  let mut violations := auditComplete ctx seenNames seenIds expectedIds
  let mut names : Std.HashSet String := {}
  for n in seenNames do
    let name := n.toString
    unless ctx.declarations.contains name do
      violations := violations.push s!"unexpected declaration: {name}"
    if names.contains name then violations := violations.push s!"duplicate declaration: {name}"
    names := names.insert name
  let mut helpers : NameSet := {}
  for n in helperNames do
    if helpers.contains n then violations := violations.push s!"duplicate helper: {n}"
    helpers := helpers.insert n
    let userName := (privateToUserName n).toString
    if names.contains n.toString || ctx.declarations.contains n.toString ||
        ctx.declarations.contains userName then
      violations := violations.push s!"helper name collides: {n}"
  let mut ids : Std.HashSet String := {}
  for id in seenIds do
    if ids.contains id then violations := violations.push s!"unit audited twice: {id}"
    ids := ids.insert id
  return violations.qsort (· < ·)

end Corpus.Compare
