import Eye.Portfolio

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
  let mut given := []
  for stx in ts do
    let e ← elabTerm stx none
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
            given := ⟨← inferType v, v⟩ :: given
          continue
    if e.hasMVar || e.hasSorry then
      throwErrorAt stx "eye requires fully elaborated advice without placeholders"
    if ← isProp e then
      claims := claims.push e
    else
      let ty ← instantiateMVars (← inferType e)
      unless ← isProp ty do throwErrorAt stx "expected a proposition or a proof"
      given := ⟨ty, e⟩ :: given
  return (claims, given.reverse)

/-- Keep the required goals independent of heuristic failure. -/
private def prepareHints (target : Expr) (claims : Array Expr) (given : List Fact) :
    TacticM (Expr → List Expr) := do
  let saved ← Tactic.saveState
  let available ← getRemainingHeartbeats
  let limit := if (← getMaxHeartbeats) == 0 then 100000000 else max 1 (available / 2)
  withCurrHeartbeats do
    tryCatchRuntimeEx
      (withTheReader Core.Context (fun c => { c with maxHeartbeats := limit }) do
        withOptions (fun o => Grind.grind.warning.set o false) do
          Portfolio.prepare target claims given (eye.discovery.get (← getOptions)))
      fun ex => do
        if ex.isInterrupt then throw ex
        saved.restore
        trace[Eye] "heuristics failed, continuing with enumeration: {ex.toMessageData}"
        return fun _ : Expr => ([] : List Expr)

/-- Exponential deepening never changes the scope or the hints. -/
private partial def deepen (s : Scope) (jobs : List Job) (k : Nat) :
    TacticM (List Expr) := do
  checkSystem "eye"
  match block s jobs k with
  | some (.solved ps) => return ps
  | some (.paused next) => deepen s jobs next
  | none => throwError "invalid eye block result"

private def execute (terms : Array (TSyntax `term)) (budget : Option Nat)
    (usePortfolio : Bool) : TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if target.hasMVar then
    throwError "eye needs a fully instantiated target"
  let (claims, given) ← parseAdvice terms
  let hints ← if usePortfolio then prepareHints target claims given
              else pure (fun _ : Expr => ([] : List Expr))
  let jobs := plan target claims.toList hints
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
