module
public import Eye.Resolution.Fair
public meta import Eye.Resolution.Fair
public import Eye.Heuristic.Basic
public meta import Eye.Heuristic.Basic

public meta section
namespace Eye.Resolution
open Lean Meta Elab Tactic

structure Metrics where
  nodes : Nat := 0
  unifications : Nat := 0
  backtracks : Nat := 0
  deferred : Nat := 0
  hits : Nat := 0
  timeouts : Nat := 0
  deriving ToJson

/-- A rule runs only after restoring the snapshot of its parent and entering
its selected goal's local context. Returning an empty list closes that goal,
not necessarily the whole branch. -/
inductive Rule where
  | single (run : TacticM (List MVarId)) (unifies : Bool)
  | indexed (run : Nat → TacticM (List MVarId)) (index stop : Nat)

/-- Keep an indexed family suspended; do not construct a closure per occurrence. -/
def Rule.take (rule : Rule) (tail : List Rule) : TacticM (List MVarId) × Bool × List Rule :=
  match rule with
  | .single run unifies => (run, unifies, tail)
  | .indexed run i stop =>
    (run i, true, if i + 1 < stop then .indexed run (i+1) stop :: tail else tail)

/-- All siblings share the same persistent snapshot. It includes postponed
unification, universe and instance constraints, and term elaborator state. -/
structure Branch where
  saved : Tactic.SavedState
  goals : List MVarId
  skipped : List MVarId := []

/-- The second continuation is the untried tail of a choice point. A skip
moves a goal out of `goals` until a rule fires, so skips alone cannot loop. -/
inductive Work where
  | select (branch : Branch)
  | retry (branch : Branch) (rules : List Rule) (backtrack : Bool)

structure Program where
  cfg : Config
  scope : Scope
  target : Expr
  root : MVarId
  facts : List Fact
  names : Array Name

/-- Delay parameters that occur in another obligation. This is only a
preference: the scheduler also explores selecting the other goals first. -/
def prioritize (pending : List MVarId) : MetaM (List MVarId × Nat) := do
  let goals ← pending.filterM fun g => return !(← g.isAssigned)
  if goals.length < 2 then return (goals, 0)
  let types ← goals.mapM fun g => do instantiateMVars (← g.getType)
  let (wait, ready) := goals.partition fun g =>
    types.any fun t => (t.findMVar? (· == g)).isSome
  return (ready ++ wait, wait.length)

end Eye.Resolution
