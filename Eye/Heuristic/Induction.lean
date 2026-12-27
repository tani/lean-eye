module
public import Eye.Heuristic.Basic
public meta import Eye.Heuristic.Basic

public meta section
namespace Eye
open Lean Meta Elab Tactic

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
    let root ← mkFreshExprSyntheticOpaqueMVar t
    let (_, g) ← root.mvarId!.intros
    g.withContext do
      let body ← g.getType
      for h in ← getLCtx do
        if h.isImplementationDetail then continue
        let proof ← isProp h.type
        if proof then
          -- Equality elimination can refine other hypotheses even when the
          -- equality proof does not occur in the goal.
          unless casesOnly && (h.type.isAppOf ``HEq || h.type.isAppOf ``Eq) do continue
        else if !body.containsFVar h.fvarId then
          continue
        let .const n _ := (← whnf h.type).getAppFn | continue
        let some (.inductInfo _) := (← getEnv).find? n true | continue
        let result ← attempt do
          let goals ← if casesOnly then
              pure ((← g.cases h.fvarId).map (·.mvarId))
            else
              pure ((← g.induction h.fvarId (mkRecName n) #[]).map (·.mvarId))
          for goal in goals do
            unless (← evalTacticAt finish goal).isEmpty do return none
          return some root
        if result.isSome then return result
      return none

end Portfolio
end Eye
