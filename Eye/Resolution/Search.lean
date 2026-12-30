module
public import Eye.Resolution.Rules
public meta import Eye.Resolution.Rules
public import Eye.Resolution.Cache
public meta import Eye.Resolution.Cache

public meta section
namespace Eye.Resolution
open Lean Meta Elab Tactic

structure Machine where
  program : Program
  queue : Queue Work
  /-- A bounded, resumable depth-first prefix of one FIFO expansion. -/
  stack : List Work := []
  credit : Nat := 0
  cache : ProofCache := {}
  metrics : Metrics := {}

def start (c : Config) (target : Expr) (facts : List Fact := []) (names : Array Name := #[]) :
    TacticM Machine := do
  let scope ← captureScope #[target]
  let mut clauses := names
  let mut fixed := []
  for f in facts do
    if let .const n _ := f.proof then
      if c.methods.specialize && c.advice.advice_universes then
        unless clauses.contains n do clauses := clauses.push n
        continue
    fixed := f :: fixed
  -- Specifications associated with symbols in the goal may have a variable
  -- head, so a conclusion-head index alone cannot retrieve them.
  if c.methods.library && !c.methods.resolutionOnly then
    for symbol in target.getUsedConstants do
      let n := symbol.appendAfter "_spec"
      if let some info := scope.env.find? n then
        if info.isTheorem && !info.isUnsafe && !clauses.contains n && (← Term.getDeclName?) != some n then
          clauses := clauses.push n
  let ambient ← Tactic.saveState
  let root := (← mkFreshExprSyntheticOpaqueMVar target).mvarId!
  let program := { cfg := c, scope, target, root, facts := fixed.reverse, names := clauses : Program }
  let first : Branch := { saved := ← Tactic.saveState, goals := [root] }
  ambient.restore true
  return { program, queue := { front := [.select first] } }

/-- A local timeout rejects a proposal, not its siblings. In particular the
inner heartbeat allowance never resets the caller's budget or cancellation. -/
private def bounded (action : TacticM α) : TacticM (Option α × Bool) := do
  checkSystem "eye.resolution"
  let left ← getRemainingHeartbeats
  let limit := if (← getMaxHeartbeats) == 0 then 6000000 else min 6000000 left
  tryCatchRuntimeEx
    (withCurrHeartbeats do
      withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := max 1 limit }) do
        return (some (← withoutRecover action), false))
    fun ex => do
      if ex.isInterrupt then throw ex
      if ex.isMaxHeartbeat then
        checkSystem "eye.resolution"
        return (none, true)
      return (none, false)

private def focus (p : Program) (g : MVarId) (remaining : Option (List Rule))
    (cache : ProofCache) : TacticM (List Rule × Bool) := g.withContext do
  if let some rs := remaining then return (rs, false)
  let t ← instantiateMVars (← g.getType)
  let rs ← rules p g t
  if let some key ← cacheKey? p.cfg t then
    if let some proof ← cachedProof? cache key then
      return (.single (do g.assign proof; return []) false :: rs, true)
  return (rs, false)

/-- Run up to the first successful inference. A rotation consumes a turn
and may not select a skipped goal until there is a real inference. -/
private def expand (m : Machine) (b : Branch) (remaining : Option (List Rule)) :
    TacticM (Machine × Option Expr) := do
  b.saved.restore true
  let p := m.program
  let g :: rest := b.goals | return (m, none)
  let mut stats := m.metrics
  let mut cache := m.cache
  let mut next := []
  -- Independent ground obligations commute. Only open constraints need
  -- an alternative order. Never compare two open goals by expression alone.
  if remaining.isNone && !rest.isEmpty && (← b.goals.anyM fun goal => do
      return (← instantiateMVars (← goal.getType)).hasMVar) then
    next := [.select { b with goals := rest, skipped := g :: b.skipped }]
  let (available, timedOut) ← bounded (focus p g remaining cache)
  stats := { stats with timeouts := stats.timeouts + timedOut.toNat }
  if let some (actions, hit) := available then
    let mut tail := actions
    for i in [:17] do
      let r :: more := tail | break
      -- A chunk boundary isn't a backtrack: no inference succeeded yet.
      if i == 16 then
        next := .retry b tail false :: next
        break
      let (action, unifies, later) := r.take more
      tail := later
      b.saved.restore true
      stats := { stats with unifications := stats.unifications + unifies.toNat }
      let (result, timeout) ← bounded (g.withContext action)
      stats := { stats with timeouts := stats.timeouts + timeout.toNat }
      let some sub := result | continue
      unless ← g.isAssigned do continue
      if sub.isEmpty then
        if hit && i == 0 then stats := { stats with hits := stats.hits + 1 }
        let t ← instantiateMVars (← g.getType)
        if let some key ← g.withContext (cacheKey? p.cfg t) then
          let pr ← instantiateMVars (mkMVar g)
          unless pr.hasMVar || pr.hasSorry do cache := cache.insert key pr
      let (goals, delayed) ← prioritize (sub ++ rest ++ b.skipped.reverse)
      stats := { stats with deferred := stats.deferred + delayed + b.skipped.length }
      if goals.isEmpty then
        let proof ← instantiateMVars (mkMVar p.root)
        if accepts p.scope p.target proof then return ({ m with metrics := stats }, some proof)
        continue
      let child := Work.select { saved := ← Tactic.saveState, goals }
      unless tail.isEmpty do next := .retry b tail true :: next
      -- Postpone a direct loop behind its alternatives, without pruning
      -- any branch or treating an open expression as a state identifier.
      let repeats ← if let [goal] := sub then do
        let t ← instantiateMVars (← goal.getType)
        pure (!t.hasMVar && t == (← instantiateMVars (← g.getType)) &&
          (← goal.getDecl).lctx.getFVarIds == (← g.getDecl).lctx.getFVarIds)
      else pure false
      next := if repeats then next ++ [child] else child :: next
      break
  return ({ m with stack := next ++ m.stack, cache, metrics := stats }, none)

def Machine.done (m : Machine) : Bool :=
  m.stack.isEmpty && m.queue.front.isEmpty && m.queue.back.isEmpty

/-- One expansion in the FIFO model comprises at most 16 local steps. This
keeps deterministic chains cheap without letting a recursive clause starve
a sibling. The unvisited frontier, not just the last child, is enqueued. -/
private def run (machine : Machine) (fuel : Nat) : TacticM (Machine × Option Expr) := do
  let mut m := machine
  for _ in [:fuel] do
    checkSystem "eye.resolution"
    if m.stack.isEmpty || m.credit == 0 then
      let some (work, queue) := (m.queue.pushMany m.stack).pop? | break
      m := { m with queue, stack := [work], credit := 16 }
    let work :: stack := m.stack | break
    m := { m with stack, credit := m.credit - 1, metrics.nodes := m.metrics.nodes + 1 }
    let (updated, result) ← match work with
      | .select b => expand m b none
      | .retry b rs backtrack =>
        expand { m with metrics.backtracks := m.metrics.backtracks + backtrack.toNat } b (some rs)
    m := updated
    if result.isSome then return (m, result)
  return (m, none)

/-- The ambient elaboration is restored even on success: only a certificate
in the original scope escapes. Splitting a slice preserves its unused credit. -/
def advance (machine : Machine) (fuel : Nat) : TacticM (Machine × Option Expr) := do
  let saved ← Tactic.saveState
  let (m, result) ← try run machine fuel finally saved.restore true
  let c := machine.program.cfg
  if c.run.stats_json then
    let old := machine.metrics
    let now := m.metrics
    c.event "resolution" [("nodes", toJson (now.nodes - old.nodes)),
      ("unifications", toJson (now.unifications - old.unifications)),
      ("backtracks", toJson (now.backtracks - old.backtracks)),
      ("deferred", toJson (now.deferred - old.deferred)),
      ("hits", toJson (now.hits - old.hits)), ("timeouts", toJson (now.timeouts - old.timeouts))]
  return (m, result)

def search (c : Config) (target : Expr) (facts : List Fact := []) (names : Array Name := #[]) :
    TacticM (Option Expr × Metrics) := do
  let (m, result) ← advance (← start c target facts names) c.limits.resolutionNodes
  return (result, m.metrics)

end Eye.Resolution
