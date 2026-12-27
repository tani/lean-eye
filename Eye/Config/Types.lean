module
public import Eye.Config.Options
public meta import Eye.Config.Options
public import Eye.Core.Driver
public meta import Eye.Core.Driver
public meta section
namespace Eye
open Lean

structure RunSettings where
  fuel : Nat
  heuristics : Bool
  stats : Bool
  stats_json : Bool
  traceLimit : Nat

structure MethodsSettings where
  assumption : Bool
  rfl : Bool
  reflection : Bool
  simp : Bool
  simpAll : Bool
  unfold : Bool
  grind : Bool
  omega : Bool
  acRfl : Bool
  solveByElim : Bool
  induction : Bool
  generalize : Bool
  split : Bool
  constructor : Bool
  funext : Bool
  congr : Bool
  natArithmetic : Bool
  choice : Bool
  discovery : Bool
  library : Bool
  specialize : Bool
  skeleton : Bool
  memo : Bool
  suggestions : Bool
  grind_suggestions : Bool

structure LimitsSettings where
  reflection_atoms : Nat
  reflection_cost : Nat
  reflection_hypotheses : Bool
  unfold_depth : Nat
  unfold_limit : Nat
  grind_gen : Nat
  grind_finishGen : Nat
  solveByElim_depth : Nat
  choice_depth : Nat
  congr_depth : Nat
  generalize_variables : Nat
  generalize_single : Bool
  generalize_pairs : Bool
  generalize_all : Bool

structure LawsSettings where
  discovery_limit : Nat
  discovery_depth : Nat
  discovery_leftIdentity : Bool
  discovery_rightIdentity : Bool
  discovery_associativity : Bool
  discovery_hom : Bool
  discovery_antiHom : Bool
  discovery_cheap : Bool

structure LibrarySettings where
  library_rewrite : Bool
  library_apply : Bool
  library_hypotheses : Bool
  library_subterms : Bool
  library_queries : Nat
  library_indexQueries : Nat
  library_matches : Nat
  library_applyLimit : Nat
  library_constantsPerTask : Nat
  library_matchWeight : Nat
  library_sharedWeight : Nat
  library_targetBonus : Nat
  library_arityOffset : Nat
  library_arityWeight : Nat
  library_rewriteSizes : List Nat
  library_simpSteps : Nat
  library_batch : Nat
  library_reserveAfter : Nat
  library_reserve : Nat
  specialize_limit : Nat
  suggestions_limit : Nat
  suggestions_rewrite : Bool
  suggestions_apply : Bool
  suggestions_specialize : Bool

structure SkeletonSettings where
  skeleton_steps : List (Nat × Nat)
  skeleton_cases : Bool
  skeleton_intro : Bool
  skeleton_witness : Bool
  skeleton_funext : Bool
  skeleton_congr : Bool
  skeleton_constructor : Bool

structure CacheSettings where
  memo_success : Bool
  memo_failure : Bool
  memo_specialize : Bool

structure AdviceSettings where
  advice_facts : Bool
  advice_claims : Bool
  advice_sketches : Bool
  advice_universes : Bool

structure BudgetSettings where
  budget_initialPercent : Nat
  budget_extraPercent : Nat
  budget_initialLimit : Nat
  budget_extraLimit : Nat

structure OrderSettings where
  order_basic : List String
  order_cheap : List String
  order_enhanced : List String
  order_finish : List String
  order_skeleton : List String

structure Config where
  counters : Option (IO.Ref (Array (Nat × Nat))) := none
  events : Option (IO.Ref (Array Json)) := none
  run : RunSettings
  enumeration : EnumerationConfig
  deepening : DeepeningConfig
  methods : MethodsSettings
  limits : LimitsSettings
  laws : LawsSettings
  library : LibrarySettings
  skeleton : SkeletonSettings
  cache : CacheSettings
  advice : AdviceSettings
  budget : BudgetSettings
  order : OrderSettings

end Eye
