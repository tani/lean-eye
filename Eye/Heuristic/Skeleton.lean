module
public import Eye.Heuristic.Cache
public meta import Eye.Heuristic.Cache

public meta section
namespace Eye
open Lean Meta Elab Tactic

namespace Enhanced

/-- Detect parameters passed a changed value on the recursive call. -/
def changing (cfg : Config) (body : Expr) (major : FVarId) : MetaM (Array FVarId) := do
  let excluded ← mkGeneralizationForbiddenSet #[mkFVar major]
  let out ← IO.mkRef #[]
  body.forEach fun app => do
    let .const n _ := app.getAppFn | return
    unless app.isApp && app.getAppArgs.contains (mkFVar major) do return
    let some eqns ← getEqnsFor? n | return
    for eqn in eqns do
      forallTelescope (← getConstInfo eqn).type fun _ ty => do
        let some (_, lhs, rhs) := ty.eq? | return
        rhs.forEach fun call => do
          unless call.isAppOf n do return
          for a in app.getAppArgs, b in lhs.getAppArgs, c in call.getAppArgs do
            if b == c || !a.isFVar || a.fvarId! == major then continue
            let id := a.fvarId!
            if excluded.contains id || (← out.get).contains id then continue
            let d ← id.getDecl
            if d.isImplementationDetail || d.binderInfo.isInstImplicit || (← isProp d.type) then continue
            out.modify (·.push id)
  return (← out.get).take cfg.limits.generalize_variables

def attempt (act : TacticM Bool) : TacticM Bool := do
  let saved ← Tactic.saveState
  try
    if ← withoutRecover act then return true
  catch e =>
    if e.isInterrupt || e.isMaxHeartbeat then throw e
  saved.restore
  return false

def finish (cfg : Config) (g : MVarId) : TacticM Bool := attempt do
  let tac ← finishTactic cfg cfg.limits.grind_finishGen
  return (← evalTacticAt tac g).isEmpty

def generalize (cfg : Config) (g : MVarId) : TacticM Bool := attempt do
  let (_, g) ← g.intros
  g.withContext do
    let body ← g.getType
    for d in ← getLCtx do
      if !body.containsFVar d.fvarId || d.isImplementationDetail then continue
      let .const n _ := (← whnf d.type).getAppFn | continue
      let some (.inductInfo _) := (← getEnv).find? n | continue
      let xs ← changing cfg body d.fvarId
      let mut sets := if cfg.limits.generalize_single then xs.map (fun x => #[x]) else #[]
      for i in [:xs.size] do
        for j in [i+1:xs.size] do
          if cfg.limits.generalize_pairs then sets := sets.push #[xs[i]!, xs[j]!]
      if cfg.limits.generalize_all && xs.size > 2 then sets := sets.push xs
      for ids in sets do
        if ← attempt do
          let (_, root) ← g.revert ids
          let branches ← root.induction d.fvarId (mkRecName n) #[]
          for b in branches do
            let (_, sub) ← b.mvarId.intros
            unless ← finish cfg sub do return false
          return true
        then return true
    return false

-- The cache is private to a single goal, its local facts and options.
partial def construct (cfg : Config) (r : IO.Ref Cache) (g : MVarId) (depth limit : Nat)
    (path : List Expr := []) : TacticM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.hasMVar || path.contains t || (← r.get).nodes >= limit then return false
  let key := (t, (← getLCtx).getFVarIds)
  r.modify fun s => {s with nodes := s.nodes + 1, calls := s.calls + 1}
  if cfg.methods.memo && cfg.cache.memo_success then
    if let some p := (← r.get).proofs[key]? then
      if accepts (← captureScope #[t]) t p then
        r.modify fun s => {s with hits := s.hits + 1}
        g.assign p
        return true
  let save := fun (_ : Unit) => do
    let p ← instantiateMVars (mkMVar g)
    if cfg.methods.memo && cfg.cache.memo_success && !p.hasMVar then
      r.modify fun s => {s with proofs := s.proofs.insert key p}
    return true
  if !path.isEmpty then
    if cfg.methods.memo && cfg.cache.memo_failure && (← r.get).failedLeaves.contains key then
      r.modify fun s => {s with hits := s.hits + 1}
    else
      if ← finish cfg g then return ← save ()
      if cfg.methods.memo && cfg.cache.memo_failure then
        r.modify fun s => {s with failedLeaves := s.failedLeaves.insert key}
  if depth == 0 then return false
  let branch := fun (make : TacticM (List MVarId)) => attempt do
    let subgoals ← make
    for sub in subgoals do
      if ← sub.isAssigned then continue
      unless ← construct cfg r sub (depth-1) limit (t :: path) do return false
    return true
  let opt := cfg.skeleton
  for rule in cfg.order.order_skeleton do
    if rule == "cases" && opt.skeleton_cases && cfg.methods.split && path.isEmpty then
      for d in ← getLCtx do
        if d.isImplementationDetail || !(← isProp d.type) then continue
        if (← whnf d.type).isAppOf ``Exists then
          if ← branch (do return (← g.cases d.fvarId).toList.map (·.mvarId)) then return ← save ()
    if rule == "intro" && opt.skeleton_intro && t.isForall then
      if ← branch (do return [(← g.intro1P).2]) then return ← save ()
    if rule == "witness" && opt.skeleton_witness && t.isAppOf ``Exists then
      for d in ← getLCtx do
        if d.isImplementationDetail || !(← isDefEq d.type t.appFn!.appArg!) then continue
        if ← branch (do
          let h ← mkFreshExprSyntheticOpaqueMVar (mkApp t.appArg! d.toExpr)
          g.assign (mkAppN (mkConst ``Exists.intro t.getAppFn.constLevels!) (t.getAppArgs ++ #[d.toExpr,h]))
          return [h.mvarId!]) then return ← save ()
    if t.isAppOf ``Eq then
      if rule == "funext" && opt.skeleton_funext && cfg.methods.funext then
        if ← branch (evalTacticAt (← `(tactic| funext)) g) then return ← save ()
      if rule == "congr" && opt.skeleton_congr && cfg.methods.congr then
        let tac ← `(tactic| congr $(numeral cfg.limits.congr_depth):num)
        if ← branch (evalTacticAt tac g) then return ← save ()
    if rule == "constructor" && opt.skeleton_constructor && cfg.methods.constructor then
      if ← branch g.constructor then return ← save ()
  return false

end Enhanced
end Eye
