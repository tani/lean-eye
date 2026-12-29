module
public import Eye.Tactic.Advice
public meta import Eye.Tactic.Advice
public import Eye.Heuristic.Library
public meta import Eye.Heuristic.Library

public meta section
namespace Eye
open Lean Meta Elab Tactic

/-- Keep the required goals independent of heuristic failure. -/
private def initialHints (cfg : Config) (target : Expr) (claims : Array Expr) (supplied : List Fact) :
    TacticM (Expr → List Expr) := do
  let saved ← Tactic.saveState
  let available ← getRemainingHeartbeats
  let limit := if (← getMaxHeartbeats) == 0 then
    max 1 (cfg.budget.budget_initialLimit * 1000)
    else max 1 (available * cfg.budget.budget_initialPercent / 100)
  withCurrHeartbeats do
    tryCatchRuntimeEx
      (withTheReader Core.Context (fun c => { c with maxHeartbeats := limit }) do
        withOptions (fun o => Grind.grind.warning.set o false) do
          Portfolio.prepareWith cfg target claims supplied cfg.methods.discovery)
      fun ex => do
        if ex.isInterrupt then throw ex
        saved.restore
        trace[Eye] "heuristics failed, continuing with enumeration: {ex.toMessageData}"
        return fun _ : Expr => ([] : List Expr)

private def prepareHints (cfg : Config) (target : Expr) (claims : Array Expr) (supplied : List Fact) :
    TacticM (Expr → List Expr) := do
  let beginHB ← IO.getNumHeartbeats
  let base ← initialHints cfg target claims supplied
  cfg.event "initial" [("heartbeats", toJson (((← IO.getNumHeartbeats) - beginHB) / 1000))]
  let opts := cfg.methods
  if !(opts.specialize || opts.library || opts.generalize ||
      opts.skeleton || opts.suggestions || opts.grind_suggestions) then return base
  let mut extra := #[]
  for t in claims.push target do
    if !(base t).isEmpty then continue
    let saved ← Tactic.saveState
    let remaining ← getRemainingHeartbeats
    let limit := if (← getMaxHeartbeats) == 0 then
      max 1 (cfg.budget.budget_extraLimit * 1000)
      else max 1 (remaining * cfg.budget.budget_extraPercent / 100)
    let stats ← IO.mkRef (0,0)
    let extraHB ← IO.getNumHeartbeats
    let result ← withCurrHeartbeats do
      tryCatchRuntimeEx
        (withTheReader Core.Context (fun c => {c with maxHeartbeats := limit}) do
          withOptions (fun o => Grind.grind.warning.set o false) do
            Enhanced.searchWith cfg t supplied stats)
        fun ex => do
          if ex.isInterrupt then throw ex
          trace[Eye] "additional search failed: {ex.toMessageData}"
          return none
    if let some p := result.filter (accepts (← captureScope #[t]) t) then
      extra := extra.push (t,p)
    else
      saved.restore
    cfg.event "extra" [("heartbeats", toJson (((← IO.getNumHeartbeats) - extraHB) / 1000))]
    if let some ref := cfg.counters then
      let pair ← stats.get
      ref.modify (·.push pair)
  return fun t => base t ++ (extra.find? (·.1 == t)).toList.map Prod.snd

/-- Exponential deepening never changes the scope or the hints. -/
private partial def deepen (cfg : Config) (s : Scope) (jobs : List Job) (k : Nat) :
    TacticM (List Expr) := do
  checkSystem "eye"
  let w := cfg.deepening
  match Configured.block (cfg.enumeration.decode (localsOf s)) w.window w.blockSize s jobs k with
  | some (.solved ps) =>
    if cfg.run.stats_json then
      for i in [k:k+w.blockSize] do
        cfg.reportWindow s jobs (w.window i)
        if (searchWith cfg.enumeration s jobs (w.window i)).isSome then break
    return ps
  | some (.paused next) =>
    if cfg.run.stats_json then
      for i in [k:next] do cfg.reportWindow s jobs (w.window i)
    deepen cfg s jobs next
  | none => throwError "invalid eye block result"

/-- Inside a declaration header, `Sort _` may still have a pending level.
Check a local proof or witness at fresh, rigid levels without committing
them to the enclosing declaration. Return the original expression. -/
private def pendingLevelLocal? (cfg : Config) (target : Expr) : TacticM (Option Expr) := do
  if target.hasExprMVar then return none
  let witness := cfg.methods.constructor && target.isAppOfArity ``Nonempty 1
  let some proof ← (← getLCtx).findDeclM? fun d => do
      if d.isImplementationDetail then return none
      let ty ← instantiateMVars d.type
      if cfg.methods.assumption && ty == target then return some d.toExpr
      if witness then
        let carrier := target.appArg!
        let matchesCarrier ← if ty.isMVar then isDefEq ty carrier else pure (ty == carrier)
        if matchesCarrier then
          return some (mkApp2 (mkConst ``Nonempty.intro target.getAppFn.constLevels!) carrier d.toExpr)
      return none
    | return none
  let saved ← Tactic.saveState
  try
    let rigid ← Term.levelMVarToParam target
    let scope ← captureScope #[rigid]
    return if accepts scope rigid (← instantiateMVars proof) then some proof else none
  finally
    saved.restore

private def solve (cfg : Config) (budget : Option Nat) (usePortfolio : Bool)
    (claims : Array Expr) (supplied : List Fact) (candidate : Option Expr := none) :
    TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if target.hasMVar then
    if usePortfolio && budget != some 0 && claims.isEmpty && candidate.isNone then
      if let some proof ← pendingLevelLocal? cfg target then
        return ← closeMainGoal `eye proof
    throwError "eye needs a fully instantiated target"
  let hints ← if usePortfolio && (candidate.isNone || !claims.isEmpty) then
                prepareHints cfg target claims supplied
              else pure (fun _ : Expr => ([] : List Expr))
  let jobs := plan target claims.toList fun t =>
    if t == target && candidate.isSome then candidate.toList else hints t
  let s ← captureScope (#[target] ++ claims)
  let answers ← match budget with
    | none => deepen cfg s jobs 0
    | some fuel => do
      cfg.reportWindow s jobs fuel
      let some ps := searchWith cfg.enumeration s jobs fuel | do
        for j in jobs do
          if (scan (cfg.enumeration.decode (localsOf s)) s j 0 fuel).isNone then
            throwError "eye exhausted {fuel} rounds on{indentExpr j.target}"
        throwError "eye exhausted {fuel} rounds"
      pure ps
  let p :: _ := answers | throwError "eye returned no certificate"
  closeMainGoal `eye p

/-- A sketch is elaborated against the target. Each proof hole gets its own
search in its local context. The assembled term still goes through the same
kernel-checked search as any other hint. -/
def execute (terms : Array (TSyntax `term)) (explicitFuel : Option Nat)
    (portfolio unbounded : Bool) : TacticM Unit := withMainContext do
  let cfg ← Config.read (← getOptions) unbounded
  let budget := if unbounded then none else some (explicitFuel.getD cfg.run.fuel)
  let usePortfolio := portfolio && cfg.run.heuristics
  if cfg.run.stats_json then
    cfg.event "config" [("options", ← optionsJson (← getOptions)), ("fuel", toJson budget),
      ("portfolio", toJson usePortfolio), ("coverage", toJson (decide (cfg.enumeration.exprWeight > 0)))]
  let start ← IO.getNumHeartbeats
  let status ← IO.mkRef "failure"
  try
    withoutRecover (run cfg budget usePortfolio)
    status.set "success"
  catch ex =>
    if ex.isMaxHeartbeat then status.set "timeout"
    throw ex
  finally
    let elapsed := ((← IO.getNumHeartbeats) - start) / 1000
    cfg.event "result" [("status", toJson (← status.get)),
      ("heartbeats", toJson (((← IO.getNumHeartbeats) - start) / 1000))]
    if let some ref := cfg.events then
      for entry in ← ref.get do logInfo m!"eye-json {entry.compress}"
    if let some ref := cfg.counters then
      for (hits, calls) in ← ref.get do logInfo m!"eye-cache {hits} {calls}"
    if cfg.run.stats then logInfo m!"eye-hb {elapsed}"
where
 run (cfg : Config) (budget : Option Nat) (usePortfolio : Bool) : TacticM Unit := do
  let (sketches, advice) := terms.partition fun t =>
    (t.raw.find? (·.isOfKind ``Parser.Term.syntheticHole)).isSome
  let (claims, supplied) ← parseAdvice cfg advice
  if sketches.isEmpty then return ← solve cfg budget usePortfolio claims supplied
  unless cfg.advice.advice_sketches do throwError "eye.advice.sketches disabled"
  unless sketches.size == 1 do throwError "eye expects at most one proof sketch"
  let sketch := sketches[0]!
  let priorErrors ← MonadLog.hasErrors
  let (term, holes) ← elabTermWithHoles sketch (← getMainTarget) `eye
  if !priorErrors && (← MonadLog.hasErrors) then
    throwErrorAt sketch "eye rejected an ill-formed proof sketch"
  if holes.isEmpty then throwErrorAt sketch "eye expected an open proof hole"
  let goals ← getGoals
  for hole in holes do
    unless ← hole.isAssigned do
      hole.withContext do
        unless ← isProp (← hole.getType) do
          throwErrorAt sketch "eye can only fill proof holes"
        setGoals [hole]
        solve cfg budget usePortfolio #[] supplied
  setGoals goals
  let proof ← instantiateMVars term
  if proof.hasMVar || proof.hasSorry then throwErrorAt sketch "incomplete eye proof sketch"
  solve cfg budget usePortfolio claims supplied (some proof)

end Eye
