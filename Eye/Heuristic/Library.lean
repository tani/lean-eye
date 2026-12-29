module
public import Eye.Heuristic.Portfolio
public meta import Eye.Heuristic.Portfolio
public import Eye.Heuristic.Skeleton
public meta import Eye.Heuristic.Skeleton

public meta import Lean.LibrarySuggestions.Default
public meta section
namespace Eye
open Lean Meta Elab Tactic

namespace Enhanced
private def lookup (l : LibrarySettings) (qs : Array Expr) : TacticM (Array Name) := do
  let mod ← LazyDiscrTree.createModuleTreeRef entries LibrarySearch.droppedKeys
  let mut scores : Std.HashMap Name Nat := {}
  let syms := qs.flatMap (·.getUsedConstants)
  for q in qs, i in [:l.library_indexQueries] do
    if !q.isApp || q.hasLooseBVars then continue
    let matches' ← LazyDiscrTree.findMatchesExt mod index entries LibrarySearch.droppedKeys l.library_constantsPerTask none
      (fun score name => (score, name)) q
    for (score, n) in matches'.take l.library_matches do
      if (← Term.getDeclName?) == some n then continue
      let some c := (← getEnv).find? n | continue
      let shared := (c.type.getUsedConstants.filter syms.contains).size
      let rank := l.library_matchWeight * score + l.library_sharedWeight * shared +
        (if i == 0 then l.library_targetBonus else 0) + l.library_arityOffset -
        l.library_arityWeight * c.type.getForallArity
      scores := scores.insert n (max rank (scores.getD n 0))
  return (scores.toArray.qsort fun a b =>
    a.2 > b.2 || (a.2 == b.2 && Name.quickLt a.1 b.1)).map Prod.fst

private def rewrite? (c : Config) (t : Expr) (names : Array Name) : TacticM (Option Expr) := do
  let g ← mkFreshExprSyntheticOpaqueMVar t
  let args ← names.mapM fun n => do
    let id := mkCIdent n
    `(Parser.Tactic.simpLemma| $id:ident)
  let steps := numeral c.library.library_simpSteps
  let mut tac ← `(tactic| simp (config := {maxSteps := $steps:num}) [*, $args,*])
  if c.methods.grind then tac ← `(tactic| $tac:tactic <;> grind (gen := $(numeral c.limits.grind_gen):num))
  if ← attempt (do return (← evalTacticAt tac g.mvarId!).isEmpty) then
    return some (← instantiateMVars g)
  return none


/-- Both sources feed the same replay pipeline. Never trust selector scores as evidence. -/
private def replay (c : Config) (t : Expr) (facts : List Fact) (r : IO.Ref Cache)
    (qs : Array Expr) (names : Array Name) (suggested : Bool) : TacticM (Option Expr) := do
  let l := c.library
  trace[Eye] "library candidates: {names.take c.run.traceLimit}"
  c.event "premises" [("suggested", toJson suggested), ("count", toJson names.size),
    ("names", toJson (names.take c.run.traceLimit |>.map toString))]
  if c.methods.simp && l.library_rewrite && (!suggested || l.suggestions_rewrite) then
    for size in l.library_rewriteSizes do
      if names.isEmpty then break
      if let some p ← rewrite? c t (names.take size) then return some p
      if names.size <= size then break
  let mut batch := facts
  let limit := min names.size l.library_applyLimit
  for n in names, i in [:limit] do
    if i >= l.library_reserveAfter && (← getMaxHeartbeats) != 0 &&
        (← getRemainingHeartbeats) < l.library_reserve * 1000 then break
    if l.library_apply && (!suggested || l.suggestions_apply) then
      let f ← mkConstWithFreshMVarLevels n
      let g ← mkFreshExprSyntheticOpaqueMVar t
      if ← attempt do
        for sub in ← g.mvarId!.apply f do
          unless ← finish c sub do return false
        return true
      then
        let p ← instantiateMVars g
        if !p.hasMVar && !p.hasSorry then return some p
    if c.methods.specialize && (!suggested || l.suggestions_specialize) then
      for p in ← cached c r n qs do
        batch := ⟨← inferType p, p⟩ :: batch
      if (i+1)%l.library_batch == 0 || i+1 == limit then
        if let some p ← Portfolio.tryWith c t batch true then return some p
        batch := facts
  return none

private def suggest (c : Config) (g : MVarId) : TacticM (Array Name) := do
  let limit := c.library.suggestions_limit
  if limit == 0 then return #[]
  let current ← Term.getDeclName?
  let env ← getEnv
  let valid := fun n => current != some n && !LibrarySuggestions.isDeniedPremise env n &&
    ((env.find? n).any fun info => info.isTheorem && !info.isUnsafe)
  let ps ← LibrarySuggestions.select g { maxSuggestions := limit, caller := some "eye", filter := fun n => pure (valid n) }
  let mut names := #[]
  for p in ps do
    if valid p.name && !names.contains p.name then names := names.push p.name
  return names.take limit

/-- Matching the conclusion can get stuck on an overloaded operation:
the action in a lemma may be multiplication in the goal. Try the goal's
data variables in declaration order, without enumerating permutations. -/
private def applyData? (t : Expr) (names : Array Name) : TacticM (Option Expr) := do
  let mut xs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.binderInfo.isInstImplicit || d.type.isSort ||
        !t.containsFVar d.fvarId || (← isProp d.type) then continue
    xs := xs.push d.toExpr
  if xs.isEmpty then return none
  for n in names do
    if let some p ← Portfolio.attempt do
      let e ← mkAppM n xs
      if ← isDefEq (← inferType e) t then return some e
      let rev ← e.applySymm
      if ← isDefEq (← inferType rev) t then return some rev
      return none
    then return some p
  return none

/-- A cut has fixed universe levels. A named lemma, in contrast, can be used
at different levels in each premise of a proof. Delay instantiation until
the current subgoal is known, including when chaining two supplied lemmas. -/
private def namedProof? (c : Config) (t : Expr) (names : Array Name) (facts : List Fact) :
    TacticM (Option Expr) := do
  if names.isEmpty then return none
  if c.methods.solveByElim && c.limits.solveByElim_depth > 0 then
    if t.isAppOf ``Eq || t.isAppOf ``Iff then
      if let some p ← applyData? t names then return some p
    let rules : List (Term.TermElabM Expr) := names.toList.map (fun n => liftM (mkConstWithFreshMVarLevels n)) ++
      facts.filterMap (fun f => if f.proof.isConst then none else some (pure f.proof))
    let cfg : Meta.SolveByElim.SolveByElimConfig := {
      maxDepth := c.limits.solveByElim_depth + 1
      constructor := c.methods.constructor
      exfalso := false
      allowSynthFailures := true
    }
    let solve (reverse : Bool) := Portfolio.attempt do
      let root ← mkFreshExprSyntheticOpaqueMVar t
      let goal ← if reverse then root.mvarId!.applySymm else pure root.mvarId!
      let pending ← Meta.SolveByElim.solveByElim cfg rules (fun _ => do return (← getLocalHyps).toList) [goal]
      unless pending.isEmpty do return none
      return some root
    if let some p ← solve false then return some p
    if t.isAppOf ``Eq || t.isAppOf ``Iff then
      if let some p ← solve true then return some p
  if c.methods.simp then return ← rewrite? c t names
  return none

private def runStage (c : Config) (name : String) (t : Expr) (facts : List Fact)
    (r : IO.Ref Cache) (qs : Array Expr) : TacticM (Option Expr) := do
  let m := c.methods
  let g ← mkFreshExprSyntheticOpaqueMVar t
  match name with
  | "specialize" =>
    if m.specialize then
      let mut names := #[]
      for f in facts do
        let .const n _ := f.proof | continue
        unless names.contains n do names := names.push n
      if c.advice.advice_universes && c.library.specialize_limit > 0 then
        if let some p ← namedProof? c t names facts then return some p
      let mut more := []
      for n in names do
        for p in ← cached c r n qs do
          more := (⟨← inferType p,p⟩ : Fact) :: more
      if !more.isEmpty then return ← Portfolio.tryWith c t (more ++ facts) true
  | "generalize" =>
    if m.generalize && m.induction && (← generalize c g.mvarId!) then return some (← instantiateMVars g)
  | "skeleton" =>
    if m.skeleton then
      for (d,k) in c.skeleton.skeleton_steps do
        let solved ← attempt (construct c r g.mvarId! d k)
        c.event "skeleton" [("depthLimit", toJson d), ("nodes", toJson (← r.get).nodes)]
        if solved then return some (← instantiateMVars g)
  | "library" =>
    if m.library then return ← replay c t facts r qs (← lookup c.library qs) false
  | "suggestions" =>
    if m.suggestions then return ← replay c t facts r qs (← suggest c g.mvarId!) true
  | "grindSuggestions" =>
    if m.grind && m.grind_suggestions && c.library.suggestions_limit > 0 then
      let lim := numeral c.library.suggestions_limit
      let gen := numeral c.limits.grind_gen
      return ← Portfolio.byTactic? t (← `(tactic| grind +suggestions (gen := $gen:num) (maxSuggestions := $lim:num)))
  | _ => pure ()
  return none

def searchWith (c : Config) (t : Expr) (facts : List Fact) (stats : IO.Ref (Nat × Nat)) :
    TacticM (Option Expr) := do
  let r ← IO.mkRef ({} : Cache)
  let qs ← queries c.library t
  try
    for name in c.order.order_enhanced do
      let start ← IO.getNumHeartbeats
      let result ← Portfolio.attempt (runStage c name t facts r qs)
      if c.run.stats_json then
        c.event "stage" [("method", toJson name), ("success", toJson result.isSome),
          ("heartbeats", toJson (((← IO.getNumHeartbeats) - start) / 1000))]
      if let some p := result then
        c.event "proposal" [("method", toJson name)]
        return some p
    return none
  finally
    let s ← r.get
    stats.set (s.hits, s.calls)
    c.event "cache" [("hits", toJson s.hits), ("calls", toJson s.calls),
      ("nodes", toJson s.nodes), ("specializations", toJson s.instances.size)]

def search? (t : Expr) (facts : List Fact) (stats : IO.Ref (Nat × Nat)) : TacticM (Option Expr) := do
  searchWith (← Config.read (← getOptions)) t facts stats

end Enhanced
end Eye
