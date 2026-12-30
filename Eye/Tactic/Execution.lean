module
public import Eye.Resolution.Interleave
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
  if opts.resolutionOnly || !(opts.specialize || opts.library ||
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

/-- One bounded FIFO slice per unresolved job between enumeration blocks.
When a job has two scopes, alternate them, starting with the smaller one.
The stream of codes and its offset are independent of the heuristics. -/
private partial def deepen (cfg : Config) (s : Scope) (jobs : List Job) (k : Nat)
    (frontiers : List (List Resolution.Machine)) :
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
    if frontiers.isEmpty then return ← deepen cfg s jobs next []
    let mut updated := []
    let mut pending := []
    for j in jobs, machines in frontiers do
      if let machine :: rest := machines then
        let (m, proof) ← Resolution.advance machine (min cfg.limits.resolutionNodes 16)
        updated := { j with hints := proof.toList ++ j.hints } :: updated
        pending := (if proof.isSome then [] else if m.done then rest else rest ++ [m]) :: pending
      else
        updated := j :: updated
        pending := [] :: pending
    deepen cfg s updated.reverse next (if pending.all List.isEmpty then [] else pending.reverse)
  | none => throwError "invalid eye block result"

/-- Inside a declaration header, `Sort _` may still have a pending level.
Check a local proof or witness at fresh, rigid levels without committing
them to the enclosing declaration. Return the original expression. -/
private def pendingLevelLocal? (cfg : Config) (target : Expr) : TacticM (Option Expr) := do
  if target.hasExprMVar then return none
  let mut constructors := []
  if cfg.methods.constructor then
    if let some n := target.getAppFn.constName? then
      if let some (.inductInfo info) := (← getEnv).find? n then constructors := info.ctors
  -- Matching must not constrain a pending universe in the enclosing header.
  -- In particular, a fixed-level local hypothesis is not a polymorphic proof.
  let levels := (collectLevelMVars {} target).result
  let saved ← Tactic.saveState
  for ctor in (if cfg.methods.assumption then [none] else []) ++ constructors.map some do
    saved.restore true
    try
      let g := (← mkFreshExprSyntheticOpaqueMVar target).mvarId!
      let premises ← match ctor with
        | none => pure [g]
        | some n => g.apply (← mkConstWithFreshMVarLevels n) { newGoals := .all }
      if ← levels.anyM isLevelMVarAssigned then continue
      for premise in premises do
        unless ← premise.isAssigned do
          premise.withContext do
            let type ← premise.getType
            let found ← (← getLCtx).findDeclRevM? fun localDecl => do
              if localDecl.isImplementationDetail then return none
              let saved ← Tactic.saveState
              if (← isDefEq type localDecl.type) && !(← levels.anyM isLevelMVarAssigned) then
                return some localDecl.fvarId
              saved.restore true
              return none
            let some fvarId := found | throwError "no universe-independent local proof"
            premise.assign (mkFVar fvarId)
      let proof ← instantiateMVars (mkMVar g)
      let matched ← Tactic.saveState
      let rigid ← Term.levelMVarToParam target
      let scope ← captureScope #[rigid]
      if accepts scope rigid (← instantiateMVars proof) then
        matched.restore true
        return some proof
    catch ex =>
      if ex.isInterrupt || ex.isMaxHeartbeat then throw ex
  saved.restore true
  return none

/-- Both solvers use the same ordered scopes. Each machine owns its
substitutions and cache. Enumeration retains its original scope. -/
private structure Proposals where
  hints : Expr → List Expr
  scopes : List (LocalContext × LocalInstances)

/-- A theorem may already have been restricted by Lean to its header and
`include`d variables. In a definition (including Prop-valued instances)
referencing *any* extra section variable changes the signature. Start from
the transitive dependencies of the goal, parameters, and explicit inputs.
Restrict heuristic proposals, never the independent enumeration stream. -/
private def sectionHints (cfg : Config) (target : Expr) (claims : Array Expr) (facts : List Fact)
    (candidate : Option Expr) : TacticM Proposals := do
  let search := prepareHints cfg target claims facts
  let ctx ← getLCtx
  let unrestricted : TacticM Proposals := do return ⟨← search, [(ctx, ← getLocalInstances)]⟩
  let sectionVars := (← readThe Term.Context).sectionFVars
  if sectionVars.isEmpty then return ← unrestricted
  let name ← Term.getDeclName?
  if sectionVars.any (fun _ v => !ctx.contains v.fvarId!) ||
      (name.isSome && (← getEnv).asyncPrefix? == name) then return ← unrestricted
  let mut sections : FVarIdSet := {}
  for (_, x) in sectionVars do sections := sections.insert x.fvarId!
  let mut inputs := collectFVars {} target
  for t in claims do inputs := collectFVars inputs t
  for f in facts do inputs := collectFVars (collectFVars inputs f.statement) f.proof
  if let some e := candidate then inputs := collectFVars inputs e
  let mut vars := #[]
  let mut proofHeader := false
  for d in ctx do
    if sections.contains d.fvarId then
      vars := vars.push d.toExpr
    else
      inputs := inputs.add d.fvarId
      if d.isAuxDecl && ctx.auxDeclToFullName.get? d.fvarId == name then
        proofHeader ← isProp d.type
  let mut used ← inputs.addDependencies
  -- Keep instance arguments determined by the retained parameters, as
  -- Lean does when closing a theorem header.
  for v in vars do
    let d ← v.fvarId!.getDecl
    if d.binderInfo.isInstImplicit &&
        (collectFVars {} (← instantiateMVars d.type)).fvarIds.all used.fvarSet.contains then
      used := used.add d.fvarId
  if vars.all (fun x => used.fvarSet.contains x.fvarId!) then return ← unrestricted
  let (locals, insts, _) ← removeUnused vars used
  let hints ← withLCtx locals insts search
  let proposals : Proposals := ⟨hints, [(locals, insts)]⟩
  if !proofHeader || ((candidate.isSome || !(hints target).isEmpty) &&
      claims.all (fun t => !(hints t).isEmpty)) then return proposals
  -- In a synchronous theorem every section variable may have been
  -- explicitly included. Only widen for missing proofs, and never add
  -- new type parameters. Preserve successes from the smaller scope.
  let mut allowed := used
  for v in vars do
    let d ← v.fvarId!.getDecl
    let ty ← instantiateMVars d.type
    if !ty.isSort && (collectFVars {} ty).fvarIds.all allowed.fvarSet.contains then
      allowed := allowed.add d.fvarId
  if allowed.fvarIds.size == used.fvarIds.size then return proposals
  let (locals, insts, _) ← removeUnused vars allowed
  let extra ← withLCtx locals insts search
  return {
    hints := fun t => if (hints t).isEmpty then extra t else hints t
    scopes := proposals.scopes ++ [(locals, insts)]
  }

private def solve (cfg : Config) (budget : Option Nat) (usePortfolio : Bool)
    (claims : Array Expr) (supplied : List Fact) (candidate : Option Expr := none) :
    TacticM Unit := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  if target.hasMVar then
    if usePortfolio && budget != some 0 && claims.isEmpty && candidate.isNone then
      if let some proof ← pendingLevelLocal? cfg target then
        return ← closeMainGoal `eye proof
    throwError "eye needs a fully instantiated target"
  let proposals ← if usePortfolio && (candidate.isNone || !claims.isEmpty) then
      some <$> sectionHints cfg target claims supplied candidate
    else pure none
  let jobs := plan target claims.toList fun t =>
    if t == target && candidate.isSome then candidate.toList
    else (proposals.map (·.hints t)).getD []
  let s ← captureScope (#[target] ++ claims)
  let answers ← match budget with
    | none => do
      let frontiers ← match proposals with
        | some p =>
          if cfg.methods.skeleton && cfg.limits.resolutionNodes > 0 then
            jobs.mapM fun j => do
              if !j.hints.isEmpty then return []
              p.scopes.mapM fun (locals, insts) =>
                withLCtx locals insts (Resolution.start cfg j.target supplied)
          else pure []
        | none => pure []
      deepen cfg s jobs 0 frontiers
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
  let cfg ← if usePortfolio && cfg.methods.resolutionOnly then do
      if unbounded then throwError "eye.resolution.only requires bounded eye"
      pure { cfg with enumeration := { localWeight := 0, exprWeight := 0 } }
    else pure cfg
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
