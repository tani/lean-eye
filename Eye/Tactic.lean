module
public import Eye.Enhanced
public meta import Eye.Enhanced

public meta section

namespace Eye
open Lean Meta Elab Tactic

register_option eye.discovery : Bool := {
  defValue := true
  descr := "Try to discover algebraic lemmas after the first heuristic pass"
}

/-- A proposition is a required claim. A term inhabiting a proposition is a
supplied proof. No item in the first category becomes a free assumption. -/
private def parseAdvice (ts : Array (TSyntax `term)) :
    TacticM (Array Expr × List Fact) := do
  let mut claims := #[]
  let mut supplied := []
  for stx in ts do
    -- Delay instance synthesis for a bare theorem until matching has
    -- determined its type parameters. Preserve ordinary local resolution.
    let mut term := stx
    if eye.specialize.get (← getOptions) && stx.raw.isIdent &&
        ((← getLCtx).findFromUserName? stx.raw.getId).isNone then
      if let some n ← observing? (resolveGlobalConstNoOverload stx.raw) then
        let c ← getConstInfo n
        if c.isTheorem && (← forallTelescope c.type fun xs _ =>
            xs.anyM fun x => return (← x.fvarId!.getDecl).binderInfo.isInstImplicit) then
          let id : Ident := ⟨stx.raw⟩
          term ← `(@$id:ident)
    let e ← elabTerm term none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar && stx.raw.isIdent then
      -- A bare polymorphic proof may have unsolved implicit arguments.
      -- Keep its binders and try the universes already in the goal.
      if let .const n us := e.consumeMData.getAppFn then
        let info ← getConstInfo n
        if ← isProp info.type then
          let sc ← captureScope #[← getMainTarget]
          let ls := Level.zero :: sc.levels.toList.map Level.param
          for l in ls do
            let v := mkConst n (List.replicate us.length l)
            supplied := ⟨← inferType v, v⟩ :: supplied
          continue
    if e.hasMVar || e.hasSorry then
      throwErrorAt stx "eye requires fully elaborated advice without placeholders"
    if ← isProp e then
      claims := claims.push e
    else
      let ty ← instantiateMVars (← inferType e)
      unless ← isProp ty do throwErrorAt stx "expected a proposition or a proof"
      supplied := ⟨ty, e⟩ :: supplied
  return (claims, supplied.reverse)

/-- Keep the required goals independent of heuristic failure. -/
private def initialHints (target : Expr) (claims : Array Expr) (supplied : List Fact) :
    TacticM (Expr → List Expr) := do
  let saved ← Tactic.saveState
  let available ← getRemainingHeartbeats
  let limit := if (← getMaxHeartbeats) == 0 then 100000000 else max 1 (available / 2)
  withCurrHeartbeats do
    tryCatchRuntimeEx
      (withTheReader Core.Context (fun c => { c with maxHeartbeats := limit }) do
        withOptions (fun o => Grind.grind.warning.set o false) do
          Portfolio.prepare target claims supplied (eye.discovery.get (← getOptions)))
      fun ex => do
        if ex.isInterrupt then throw ex
        saved.restore
        trace[Eye] "heuristics failed, continuing with enumeration: {ex.toMessageData}"
        return fun _ : Expr => ([] : List Expr)

private def prepareHints (target : Expr) (claims : Array Expr) (supplied : List Fact) :
    TacticM (Expr → List Expr) := do
  let base ← initialHints target claims supplied
  let opts ← getOptions
  if !(eye.specialize.get opts || eye.library.get opts || eye.generalize.get opts ||
      eye.skeleton.get opts) then return base
  let mut extra := #[]
  for t in claims.push target do
    if !(base t).isEmpty then continue
    let saved ← Tactic.saveState
    let remaining ← getRemainingHeartbeats
    let limit := if (← getMaxHeartbeats) == 0 then 150000000 else max 1 (remaining * 3 / 4)
    let stats ← IO.mkRef (0,0)
    let result ← withCurrHeartbeats do
      tryCatchRuntimeEx
        (withTheReader Core.Context (fun c => {c with maxHeartbeats := limit}) do
          withOptions (fun o => Grind.grind.warning.set o false) do
            Enhanced.search? t supplied stats)
        fun ex => do
          if ex.isInterrupt then throw ex
          trace[Eye] "additional search failed: {ex.toMessageData}"
          return none
    if let some p := result.filter (accepts (← captureScope #[t]) t) then
      extra := extra.push (t,p)
    else
      saved.restore
    if eye.stats.get (← getOptions) then
      let (hits,calls) ← stats.get
      logInfo m!"eye-cache {hits} {calls}"
  return fun t => base t ++ (extra.find? (·.1 == t)).toList.map Prod.snd

/-- Exponential deepening never changes the scope or the hints. -/
private partial def deepen (s : Scope) (jobs : List Job) (k : Nat) :
    TacticM (List Expr) := do
  checkSystem "eye"
  match block s jobs k with
  | some (.solved ps) => return ps
  | some (.paused next) => deepen s jobs next
  | none => throwError "invalid eye block result"

private def solve (budget : Option Nat) (usePortfolio : Bool)
    (claims : Array Expr) (supplied : List Fact) (candidate : Option Expr := none) :
    TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if target.hasMVar then
    throwError "eye needs a fully instantiated target"
  let hints ← if usePortfolio && (candidate.isNone || !claims.isEmpty) then
                prepareHints target claims supplied
              else pure (fun _ : Expr => ([] : List Expr))
  let jobs := plan target claims.toList fun t =>
    if t == target && candidate.isSome then candidate.toList else hints t
  let s ← captureScope (#[target] ++ claims)
  let answers ← match budget with
    | none => deepen s jobs 0
    | some fuel => do
      let some ps := search s jobs fuel | do
        for j in jobs do
          if (scan (stream (localsOf s)) s j 0 fuel).isNone then
            throwError "eye exhausted {fuel} rounds on{indentExpr j.target}"
        throwError "eye exhausted {fuel} rounds"
      pure ps
  let p :: _ := answers | throwError "eye returned no certificate"
  closeMainGoal `eye p

/-- A sketch is elaborated against the target. Each proof hole gets its own
search in its local context. The assembled term still goes through the same
kernel-checked search as any other hint. -/
private def execute (terms : Array (TSyntax `term)) (budget : Option Nat)
    (usePortfolio : Bool) : TacticM Unit := withMainContext do
  let start ← IO.getNumHeartbeats
  try
    run
  finally
    if eye.stats.get (← getOptions) then
      logInfo m!"eye-hb {((← IO.getNumHeartbeats) - start) / 1000}"
where
 run : TacticM Unit := do
  let (sketches, advice) := terms.partition fun t =>
    (t.raw.find? (·.isOfKind ``Parser.Term.syntheticHole)).isSome
  let (claims, supplied) ← parseAdvice advice
  if sketches.isEmpty then return ← solve budget usePortfolio claims supplied
  unless sketches.size == 1 do throwError "eye expects at most one proof sketch"
  let sketch := sketches[0]!
  let (term, holes) ← elabTermWithHoles sketch (← getMainTarget) `eye
  if holes.isEmpty then throwErrorAt sketch "eye expected an open proof hole"
  let goals ← getGoals
  for hole in holes do
    unless ← hole.isAssigned do
      hole.withContext do
        unless ← isProp (← hole.getType) do
          throwErrorAt sketch "eye can only fill proof holes"
        setGoals [hole]
        solve budget usePortfolio #[] supplied
  setGoals goals
  let proof ← instantiateMVars term
  if proof.hasMVar || proof.hasSorry then throwErrorAt sketch "incomplete eye proof sketch"
  solve budget usePortfolio claims supplied (some proof)

syntax (name := eyeTac) "eye" (" (" "fuel" " := " num ")")?
  (" [" term,* "]")? : tactic
syntax (name := eyeDeep) "eye!" (" [" term,* "]")? : tactic
syntax (name := eyeEnumTac) "eye_enum" (" (" "fuel" " := " num ")")? : tactic
syntax (name := eyeEnumDeep) "eye_enum!" : tactic

elab_rules : tactic
  | `(tactic| eye $[(fuel := $n:num)]? $[[$ts,*]]?) =>
    execute (ts.map (·.getElems) |>.getD #[]) (some (n.map (·.getNat) |>.getD 64)) true
  | `(tactic| eye! $[[$ts,*]]?) =>
    execute (ts.map (·.getElems) |>.getD #[]) none true
  | `(tactic| eye_enum $[(fuel := $n:num)]?) =>
    execute #[] (some (n.map (·.getNat) |>.getD 64)) false
  | `(tactic| eye_enum!) => execute #[] none false

end Eye
