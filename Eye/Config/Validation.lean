module
public import Eye.Config.Types
public meta import Eye.Config.Types
public meta section
namespace Eye
open Lean

private def numbers (s : String) : Option (List Nat) :=
  (s.splitOn ",").mapM String.toNat?

private def steps (s : String) : Option (List (Nat × Nat)) :=
  (s.splitOn ",").mapM fun row => do
    let [d,n] := row.splitOn ":" | none
    return (← d.toNat?, ← n.toNat?)

private def parseOrder (s allowed : String) : Option (List String) := do
  let names := if s.isEmpty then [] else s.splitOn ","
  guard (names.eraseDups == names && names.all (allowed.splitOn ",").contains)
  return names

def Config.read (o : Options) (unbounded := false) : CoreM Config := do
  let some library_rewriteSizes := numbers (eye.library.rewriteSizes.get o) | throwError "invalid eye.library.rewriteSizes"
  let some skeleton_steps := steps (eye.skeleton.steps.get o) | throwError "invalid eye.skeleton.steps"
  let some order_basic := parseOrder (eye.order.basic.get o) eye.order.basic.defValue | throwError "invalid eye.order.basic"
  let some order_cheap := parseOrder (eye.order.cheap.get o) eye.order.basic.defValue | throwError "invalid eye.order.cheap"
  let some order_enhanced := parseOrder (eye.order.enhanced.get o) eye.order.enhanced.defValue | throwError "invalid eye.order.enhanced"
  let some order_finish := parseOrder (eye.order.finish.get o) eye.order.finish.defValue | throwError "invalid eye.order.finish"
  let some order_skeleton := parseOrder (eye.order.skeleton.get o) eye.order.skeleton.defValue | throwError "invalid eye.order.skeleton"
  let c : Config := {
    run := {
      fuel := eye.fuel.get o
      heuristics := eye.heuristics.get o
      stats := eye.stats.get o
      stats_json := eye.stats.json.get o
      traceLimit := eye.traceLimit.get o
    }
    enumeration := {
      localWeight := eye.enum.localWeight.get o
      exprWeight := eye.enum.exprWeight.get o
    }
    deepening := {
      initial := eye.deepening.initial.get o
      factor := eye.deepening.factor.get o
      blockSize := eye.deepening.blockSize.get o
    }
    methods := {
      assumption := eye.assumption.get o
      rfl := eye.rfl.get o
      reflection := eye.reflection.get o
      simp := eye.simp.get o
      simpAll := eye.simpAll.get o
      unfold := eye.unfold.get o
      grind := eye.grind.get o
      omega := eye.omega.get o
      acRfl := eye.acRfl.get o
      solveByElim := eye.solveByElim.get o
      induction := eye.induction.get o
      generalize := eye.generalize.get o
      split := eye.split.get o
      constructor := eye.constructor.get o
      funext := eye.funext.get o
      congr := eye.congr.get o
      natArithmetic := eye.natArithmetic.get o
      choice := eye.choice.get o
      discovery := eye.discovery.get o
      library := eye.library.get o
      specialize := eye.specialize.get o
      skeleton := eye.skeleton.get o
      memo := eye.memo.get o
      suggestions := eye.suggestions.get o
      grind_suggestions := eye.grind.suggestions.get o
    }
    limits := {
      reflection_atoms := eye.reflection.atoms.get o
      reflection_cost := eye.reflection.cost.get o
      reflection_hypotheses := eye.reflection.hypotheses.get o
      unfold_depth := eye.unfold.depth.get o
      unfold_limit := eye.unfold.limit.get o
      grind_gen := eye.grind.gen.get o
      grind_finishGen := eye.grind.finishGen.get o
      solveByElim_depth := eye.solveByElim.depth.get o
      choice_depth := eye.choice.depth.get o
      congr_depth := eye.congr.depth.get o
      generalize_variables := eye.generalize.variables.get o
      generalize_single := eye.generalize.single.get o
      generalize_pairs := eye.generalize.pairs.get o
      generalize_all := eye.generalize.all.get o
    }
    laws := {
      discovery_limit := eye.discovery.limit.get o
      discovery_depth := eye.discovery.depth.get o
      discovery_leftIdentity := eye.discovery.leftIdentity.get o
      discovery_rightIdentity := eye.discovery.rightIdentity.get o
      discovery_associativity := eye.discovery.associativity.get o
      discovery_hom := eye.discovery.hom.get o
      discovery_antiHom := eye.discovery.antiHom.get o
      discovery_cheap := eye.discovery.cheap.get o
    }
    library := {
      library_rewrite := eye.library.rewrite.get o
      library_apply := eye.library.apply.get o
      library_hypotheses := eye.library.hypotheses.get o
      library_subterms := eye.library.subterms.get o
      library_queries := eye.library.queries.get o
      library_indexQueries := eye.library.indexQueries.get o
      library_matches := eye.library.matches.get o
      library_applyLimit := eye.library.applyLimit.get o
      library_constantsPerTask := eye.library.constantsPerTask.get o
      library_matchWeight := eye.library.matchWeight.get o
      library_sharedWeight := eye.library.sharedWeight.get o
      library_targetBonus := eye.library.targetBonus.get o
      library_arityOffset := eye.library.arityOffset.get o
      library_arityWeight := eye.library.arityWeight.get o
      library_rewriteSizes := library_rewriteSizes
      library_simpSteps := eye.library.simpSteps.get o
      library_batch := eye.library.batch.get o
      library_reserveAfter := eye.library.reserveAfter.get o
      library_reserve := eye.library.reserve.get o
      specialize_limit := eye.specialize.limit.get o
      suggestions_limit := eye.suggestions.limit.get o
      suggestions_rewrite := eye.suggestions.rewrite.get o
      suggestions_apply := eye.suggestions.apply.get o
      suggestions_specialize := eye.suggestions.specialize.get o
    }
    skeleton := {
      skeleton_steps := skeleton_steps
      skeleton_cases := eye.skeleton.cases.get o
      skeleton_intro := eye.skeleton.intro.get o
      skeleton_witness := eye.skeleton.witness.get o
      skeleton_funext := eye.skeleton.funext.get o
      skeleton_congr := eye.skeleton.congr.get o
      skeleton_constructor := eye.skeleton.constructor.get o
    }
    cache := {
      memo_success := eye.memo.success.get o
      memo_failure := eye.memo.failure.get o
      memo_specialize := eye.memo.specialize.get o
    }
    advice := {
      advice_facts := eye.advice.facts.get o
      advice_claims := eye.advice.claims.get o
      advice_sketches := eye.advice.sketches.get o
      advice_universes := eye.advice.universes.get o
    }
    budget := {
      budget_initialPercent := eye.budget.initialPercent.get o
      budget_extraPercent := eye.budget.extraPercent.get o
      budget_initialLimit := eye.budget.initialLimit.get o
      budget_extraLimit := eye.budget.extraLimit.get o
    }
    order := {
      order_basic := order_basic
      order_cheap := order_cheap
      order_enhanced := order_enhanced
      order_finish := order_finish
      order_skeleton := order_skeleton
    }
  }
  if unbounded && (c.enumeration.exprWeight == 0 || c.deepening.initial == 0 ||
      c.deepening.factor < 2 || c.deepening.blockSize == 0) then
    throwError "unbounded Eye requires exprWeight, initial, blockSize > 0 and factor ≥ 2"
  if c.library.library_batch == 0 || c.library.library_constantsPerTask == 0 ||
      c.budget.budget_initialPercent > 100 || c.budget.budget_extraPercent > 100 ||
      c.library.library_rewriteSizes.any (· == 0) then
    throwError "Eye requires positive batch sizes and percentages in 0..100"
  let c ← if c.run.stats then pure { c with counters := some (← IO.mkRef #[]) } else pure c
  if c.run.stats_json then return { c with events := some (← IO.mkRef #[]) }
  return c

def optionsJson (opts : Options) : IO Json := do
  let mut pairs := #[]
  let ds : NameMap OptionDecl ← getOptionDecls
  for (n, d) in ds.toList do
    if !(`eye).isPrefixOf n then continue
    let v := match opts.find? n with
      | some (v : DataValue) => v
      | none => d.defValue
    let j := match v with
      | .ofBool b => toJson b
      | .ofNat k => toJson k
      | .ofString s => toJson s
      | _ => Json.null
    pairs := pairs.push (toString n, j)
  return Json.mkObj pairs.toList

elab "#eye_config" : command => do
  Elab.Command.liftCoreM do
    let _ ← Config.read (← getOptions)
    logInfo (← optionsJson (← getOptions)).pretty

end Eye
