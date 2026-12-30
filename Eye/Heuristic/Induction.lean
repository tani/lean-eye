module
public import Eye.Heuristic.Basic
public meta import Eye.Heuristic.Basic

public meta section
namespace Eye
open Lean Meta Elab Tactic

namespace Resolution

/-- Parameters passed a different value by a recursive equation are useful
    candidates for generalization before induction. -/
private def changing (cfg : Config) (body : Expr) (major : FVarId) : MetaM (Array FVarId) := do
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

/-- Inspect the enclosing declaration, not the current subgoal: a proof of
a field in a data definition can still change the definition's signature.
In theorem bodies Lean has already restricted the section context to the
header and `include`d variables, which may be essential for elimination. -/
private def proofBody (ctx : LocalContext) : TacticM Bool := do
  let some name ← Term.getDeclName? | return false
  for d in ctx do
    if d.isAuxDecl && ctx.auxDeclToFullName.get? d.fvarId == some name then
      return ← isProp d.type
  return false

/-- Introduced data can expose evidence even when absent from the target. -/
private def candidates (g : MVarId) : TacticM (Array (FVarId × InductiveVal)) := g.withContext do
  let body ← instantiateMVars (← g.getType)
  let ctx ← getLCtx
  let sectionVars := (← readThe Term.Context).sectionFVars
  let protect := !sectionVars.isEmpty && !(← proofBody ctx)
  let mut ids := #[]
  for d in ctx do
    if d.isImplementationDetail || d.binderInfo.isInstImplicit || d.type.isSort then continue
    let .const n _ := (← whnf d.type).getAppFn | continue
    let some (.inductInfo info) := (← getEnv).find? n true | continue
    let direct := body.containsFVar d.fvarId
    if protect && !direct && sectionVars.any (fun _ x => x == d.toExpr) then continue
    if direct || !info.isRec || (← isProp d.type) ||
        ctx.any (fun other => other.fvarId != d.fvarId && other.type.containsFVar d.fvarId) then
      ids := ids.push (d.fvarId, info)
  return ids

/-- Each action is independent and may be run in a saved metavariable state. -/
def caseSteps (c : Config) (g : MVarId) (recursive : Option Bool := none) :
    TacticM (Array (TacticM (List MVarId))) := do
  unless c.methods.split do return #[]
  let ids := (← candidates g).filter fun (_, info) => recursive.all (· == info.isRec)
  return ids.map fun (id, _) => g.withContext do
    return (← g.cases id).toList.map (·.mvarId)

/-- Varying recursive arguments come first. Compute the sets once per major. -/
private def generalized (c : Config) (g : MVarId) (major : FVarId) :
    TacticM (Array (Array FVarId)) := g.withContext do
  let body ← g.getType
  let forbidden ← mkGeneralizationForbiddenSet #[mkFVar major]
  let mut xs ← changing c body major
  for d in ← getLCtx do
    if xs.size >= c.limits.generalize_variables then break
    if d.fvarId == major || xs.contains d.fvarId || forbidden.contains d.fvarId ||
        d.isImplementationDetail || d.binderInfo.isInstImplicit || !(body.containsFVar d.fvarId) then continue
    if ← isProp d.type then continue
    xs := xs.push d.fvarId
  let mut sets : Array (Array FVarId) := #[]
  if c.limits.generalize_single then
    for x in xs do sets := sets.push #[x]
  if c.limits.generalize_pairs then
    for i in [:xs.size] do
      for j in [i+1:xs.size] do sets := sets.push #[xs[i]!, xs[j]!]
  if c.limits.generalize_all && xs.size > 2 then sets := sets.push xs
  return sets

def inductionSteps (c : Config) (g : MVarId) : TacticM (Array (TacticM (List MVarId))) := g.withContext do
  unless c.methods.induction do return #[]
  let mut actions := #[]
  for (id, info) in ← candidates g do
    let custom ← getCustomEliminator? #[mkFVar id] true
    if !info.isRec && custom.isNone then continue
    let recursors := (custom.toList ++ [mkRecName info.name]).eraseDups
    let sets ← if c.methods.generalize then generalized c g id else pure #[]
    for recursor in recursors do
      for xs in #[#[]] ++ sets do
        actions := actions.push (g.withContext do
          let root ← if xs.isEmpty then pure g else Prod.snd <$> g.revert xs
          let branches ← root.induction id recursor #[]
          branches.toList.mapM fun b => do
            if xs.isEmpty then return b.mvarId
            return (← b.mvarId.intros).2)
  return actions

end Resolution

namespace Portfolio

/-- Keep successful equation lemmas in the environment. Undo failed attempts,
including their local metavariables. Never swallow cancellation. -/
def attempt (x : TacticM (Option Expr)) : TacticM (Option Expr) := do
  let saved ← Tactic.saveState
  try
    if let some p ← withoutRecover x then
      let p ← instantiateMVars p
      if !p.hasMVar && !p.hasSorry then return some p
  catch ex =>
    if ex.isInterrupt || ex.isMaxHeartbeat then throw ex
  saved.restore
  return none

def byTactic? (t : Expr) (stx : Syntax) : TacticM (Option Expr) :=
  attempt do
    let g ← mkFreshExprSyntheticOpaqueMVar t
    unless (← evalTacticAt stx g.mvarId!).isEmpty do return none
    return some g

def induction? (t : Expr) (finish : Syntax) (casesOnly := false) : TacticM (Option Expr) :=
  attempt do
    let c ← Config.read (← getOptions)
    let root ← mkFreshExprSyntheticOpaqueMVar t
    let (_, g) ← root.mvarId!.intros
    let actions ← if casesOnly then Resolution.caseSteps c g else Resolution.inductionSteps c g
    for action in actions do
      let result ← attempt do
        for goal in ← action do
          unless (← evalTacticAt finish goal).isEmpty do return none
        return some root
      if result.isSome then return result
    return none

end Portfolio
end Eye
