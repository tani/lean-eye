module
public import Eye.Resolution.State
public meta import Eye.Resolution.State
public meta import Lean.Meta.Tactic.Rewrite
public meta import Lean.Meta.Tactic.Replace
public meta import Lean.Meta.Tactic.Congr
public meta import Lean.Meta.Tactic.Symm

public meta section
namespace Eye.Resolution
open Lean Meta Elab Tactic

private def relationType (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun _ body => do
    let body ← whnf body
    return body.eq?.isSome || body.iff?.isSome

private def rewriteStep (g : MVarId) (proof : MetaM Expr) (symm : Bool)
    (occs : Occurrences) : TacticM (List MVarId) := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let result ← g.rewrite target (← proof) symm { occs := occs }
  let newTarget ← instantiateMVars result.eNew
  if target == newTarget then
    throwError "rewrite did not change the target"
  let next ← g.replaceTargetEq newTarget result.eqProof
  return next :: result.mvarIds

/-- Independent, backtrackable equality transformations. -/
def equalitySteps (c : Config) (g : MVarId) (facts : List Fact)
    (names : Array Name) : TacticM (Array Rule) := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let mut steps : Array (TacticM (List MVarId)) := #[]
  if target.isAppOf ``Eq && c.methods.congr && c.skeleton.skeleton_congr &&
      c.order.order_skeleton.contains "congr" then
    steps := steps.push do
      let some (_, a, b) := target.eq? | failure
      let a ← whnf a
      let b ← whnf b
      unless a.isApp && b.isApp && a.getAppFn == b.getAppFn do failure
      let goal ← g.change (← mkEq a b)
      goal.congrN c.limits.congr_depth
  if c.methods.funext && c.skeleton.skeleton_funext && c.order.order_skeleton.contains "funext" then
    if let some (ty, _, _) := target.eq? then
      if (← whnf ty).isForall then
        steps := steps.push do
          g.apply (← mkConstWithFreshMVarLevels ``funext)
  let mut proofs : Array (MetaM Expr) := #[]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      if ← relationType decl.type then
        proofs := proofs.push (pure (mkFVar decl.fvarId))
  for fact in facts do
    if ← relationType fact.statement then
      proofs := proofs.push (pure fact.proof)
  for name in names do
    if let some info := (← getEnv).find? name then
      if ← relationType info.type then
        proofs := proofs.push (mkConstWithFreshMVarLevels name)
  if target.getAppNumArgs >= 2 && (!proofs.isEmpty || !names.isEmpty) then
    steps := steps.push do
      let next ← g.applySymm
      if (← instantiateMVars (← next.getType)) == target then failure
      return [next]
  let mut rules := steps.map fun act => Rule.single act true
  if proofs.isEmpty then return rules
  for proof in proofs do
    for reverse in #[false, true] do
      rules := rules.push (.single (rewriteStep g proof reverse .all) true)
  -- Interleave lemmas and directions within each occurrence number.
  let perOcc := 2 * proofs.size
  let run := fun i => rewriteStep g proofs[(i % perOcc) / 2]! (i % 2 == 1) (.pos [i / perOcc + 1])
  return rules.push (.indexed run 0 (target.sizeWithoutSharing * perOcc))

end Eye.Resolution
