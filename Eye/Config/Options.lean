module
public import Lean
public meta section
namespace Eye
open Lean

register_option eye.fuel : Nat := {
  defValue := 64
  descr := "Eye run: fuel (default 64)"
}
register_option eye.heuristics : Bool := {
  defValue := true
  descr := "Eye run: heuristics (default true)"
}
register_option eye.stats : Bool := {
  defValue := false
  descr := "Eye run: stats (default false)"
}
register_option eye.stats.json : Bool := {
  defValue := false
  descr := "Eye run: stats.json (default false)"
}
register_option eye.traceLimit : Nat := {
  defValue := 16
  descr := "Eye run: traceLimit (default 16)"
}
register_option eye.enum.localWeight : Nat := {
  defValue := 1
  descr := "Eye enumeration: enum.localWeight (default 1)"
}
register_option eye.enum.exprWeight : Nat := {
  defValue := 1
  descr := "Eye enumeration: enum.exprWeight (default 1)"
}
register_option eye.deepening.initial : Nat := {
  defValue := 1
  descr := "Eye deepening: deepening.initial (default 1)"
}
register_option eye.deepening.factor : Nat := {
  defValue := 2
  descr := "Eye deepening: deepening.factor (default 2)"
}
register_option eye.deepening.blockSize : Nat := {
  defValue := 4
  descr := "Eye deepening: deepening.blockSize (default 4)"
}
register_option eye.assumption : Bool := {
  defValue := true
  descr := "Eye methods: assumption (default true)"
}
register_option eye.rfl : Bool := {
  defValue := true
  descr := "Eye methods: rfl (default true)"
}
register_option eye.reflection : Bool := {
  defValue := true
  descr := "Eye methods: reflection (default true)"
}
register_option eye.simp : Bool := {
  defValue := true
  descr := "Eye methods: simp (default true)"
}
register_option eye.simpAll : Bool := {
  defValue := true
  descr := "Eye methods: simpAll (default true)"
}
register_option eye.unfold : Bool := {
  defValue := true
  descr := "Eye methods: unfold (default true)"
}
register_option eye.grind : Bool := {
  defValue := true
  descr := "Eye methods: grind (default true)"
}
register_option eye.omega : Bool := {
  defValue := true
  descr := "Eye methods: omega (default true)"
}
register_option eye.acRfl : Bool := {
  defValue := true
  descr := "Eye methods: acRfl (default true)"
}
register_option eye.solveByElim : Bool := {
  defValue := true
  descr := "Eye methods: solveByElim (default true)"
}
register_option eye.induction : Bool := {
  defValue := true
  descr := "Eye methods: induction (default true)"
}
register_option eye.generalize : Bool := {
  defValue := true
  descr := "Eye methods: generalize (default true)"
}
register_option eye.split : Bool := {
  defValue := true
  descr := "Eye methods: split (default true)"
}
register_option eye.constructor : Bool := {
  defValue := true
  descr := "Eye methods: constructor (default true)"
}
register_option eye.funext : Bool := {
  defValue := true
  descr := "Eye methods: funext (default true)"
}
register_option eye.congr : Bool := {
  defValue := true
  descr := "Eye methods: congr (default true)"
}
register_option eye.natArithmetic : Bool := {
  defValue := true
  descr := "Eye methods: natArithmetic (default true)"
}
register_option eye.choice : Bool := {
  defValue := true
  descr := "Eye methods: choice (default true)"
}
register_option eye.discovery : Bool := {
  defValue := true
  descr := "Eye methods: discovery (default true)"
}
register_option eye.library : Bool := {
  defValue := true
  descr := "Eye methods: library (default true)"
}
register_option eye.specialize : Bool := {
  defValue := true
  descr := "Eye methods: specialize (default true)"
}
register_option eye.skeleton : Bool := {
  defValue := true
  descr := "Eye methods: skeleton (default true)"
}
register_option eye.memo : Bool := {
  defValue := true
  descr := "Eye methods: memo (default true)"
}
register_option eye.suggestions : Bool := {
  defValue := false
  descr := "Eye methods: suggestions (default false)"
}
register_option eye.grind.suggestions : Bool := {
  defValue := false
  descr := "Eye methods: grind.suggestions (default false)"
}
register_option eye.reflection.atoms : Nat := {
  defValue := 8
  descr := "Eye limits: reflection.atoms (default 8)"
}
register_option eye.reflection.cost : Nat := {
  defValue := 256
  descr := "Eye limits: reflection.cost (default 256)"
}
register_option eye.reflection.hypotheses : Bool := {
  defValue := true
  descr := "Eye limits: reflection.hypotheses (default true)"
}
register_option eye.unfold.depth : Nat := {
  defValue := 3
  descr := "Eye limits: unfold.depth (default 3)"
}
register_option eye.unfold.limit : Nat := {
  defValue := 12
  descr := "Eye limits: unfold.limit (default 12)"
}
register_option eye.grind.gen : Nat := {
  defValue := 4
  descr := "Eye limits: grind.gen (default 4)"
}
register_option eye.grind.finishGen : Nat := {
  defValue := 3
  descr := "Eye limits: grind.finishGen (default 3)"
}
register_option eye.solveByElim.depth : Nat := {
  defValue := 4
  descr := "Eye limits: solveByElim.depth (default 4)"
}
register_option eye.choice.depth : Nat := {
  defValue := 8
  descr := "Eye limits: choice.depth (default 8)"
}
register_option eye.congr.depth : Nat := {
  defValue := 1
  descr := "Eye limits: congr.depth (default 1)"
}
register_option eye.generalize.variables : Nat := {
  defValue := 3
  descr := "Eye limits: generalize.variables (default 3)"
}
register_option eye.generalize.single : Bool := {
  defValue := true
  descr := "Eye limits: generalize.single (default true)"
}
register_option eye.generalize.pairs : Bool := {
  defValue := true
  descr := "Eye limits: generalize.pairs (default true)"
}
register_option eye.generalize.all : Bool := {
  defValue := true
  descr := "Eye limits: generalize.all (default true)"
}
register_option eye.discovery.limit : Nat := {
  defValue := 12
  descr := "Eye laws: discovery.limit (default 12)"
}
register_option eye.discovery.depth : Nat := {
  defValue := 1
  descr := "Eye laws: discovery.depth (default 1)"
}
register_option eye.discovery.leftIdentity : Bool := {
  defValue := true
  descr := "Eye laws: discovery.leftIdentity (default true)"
}
register_option eye.discovery.rightIdentity : Bool := {
  defValue := true
  descr := "Eye laws: discovery.rightIdentity (default true)"
}
register_option eye.discovery.associativity : Bool := {
  defValue := true
  descr := "Eye laws: discovery.associativity (default true)"
}
register_option eye.discovery.hom : Bool := {
  defValue := true
  descr := "Eye laws: discovery.hom (default true)"
}
register_option eye.discovery.antiHom : Bool := {
  defValue := true
  descr := "Eye laws: discovery.antiHom (default true)"
}
register_option eye.discovery.cheap : Bool := {
  defValue := true
  descr := "Eye laws: discovery.cheap (default true)"
}
register_option eye.library.rewrite : Bool := {
  defValue := true
  descr := "Eye library: library.rewrite (default true)"
}
register_option eye.library.apply : Bool := {
  defValue := true
  descr := "Eye library: library.apply (default true)"
}
register_option eye.library.hypotheses : Bool := {
  defValue := true
  descr := "Eye library: library.hypotheses (default true)"
}
register_option eye.library.subterms : Bool := {
  defValue := true
  descr := "Eye library: library.subterms (default true)"
}
register_option eye.library.queries : Nat := {
  defValue := 12
  descr := "Eye library: library.queries (default 12)"
}
register_option eye.library.indexQueries : Nat := {
  defValue := 6
  descr := "Eye library: library.indexQueries (default 6)"
}
register_option eye.library.matches : Nat := {
  defValue := 64
  descr := "Eye library: library.matches (default 64)"
}
register_option eye.library.applyLimit : Nat := {
  defValue := 32
  descr := "Eye library: library.applyLimit (default 32)"
}
register_option eye.library.constantsPerTask : Nat := {
  defValue := 6500
  descr := "Eye library: library.constantsPerTask (default 6500)"
}
register_option eye.library.matchWeight : Nat := {
  defValue := 5
  descr := "Eye library: library.matchWeight (default 5)"
}
register_option eye.library.sharedWeight : Nat := {
  defValue := 3
  descr := "Eye library: library.sharedWeight (default 3)"
}
register_option eye.library.targetBonus : Nat := {
  defValue := 8
  descr := "Eye library: library.targetBonus (default 8)"
}
register_option eye.library.arityOffset : Nat := {
  defValue := 8
  descr := "Eye library: library.arityOffset (default 8)"
}
register_option eye.library.arityWeight : Nat := {
  defValue := 1
  descr := "Eye library: library.arityWeight (default 1)"
}
register_option eye.library.rewriteSizes : String := {
  defValue := "1,4,16"
  descr := "Eye library: library.rewriteSizes (default 1,4,16)"
}
register_option eye.library.simpSteps : Nat := {
  defValue := 250
  descr := "Eye library: library.simpSteps (default 250)"
}
register_option eye.library.batch : Nat := {
  defValue := 8
  descr := "Eye library: library.batch (default 8)"
}
register_option eye.library.reserveAfter : Nat := {
  defValue := 16
  descr := "Eye library: library.reserveAfter (default 16)"
}
register_option eye.library.reserve : Nat := {
  defValue := 20000
  descr := "Eye library: library.reserve (default 20000)"
}
register_option eye.specialize.limit : Nat := {
  defValue := 3
  descr := "Eye library: specialize.limit (default 3)"
}
register_option eye.suggestions.limit : Nat := {
  defValue := 16
  descr := "Eye library: suggestions.limit (default 16)"
}
register_option eye.suggestions.rewrite : Bool := {
  defValue := true
  descr := "Eye library: suggestions.rewrite (default true)"
}
register_option eye.suggestions.apply : Bool := {
  defValue := true
  descr := "Eye library: suggestions.apply (default true)"
}
register_option eye.suggestions.specialize : Bool := {
  defValue := true
  descr := "Eye library: suggestions.specialize (default true)"
}
register_option eye.skeleton.steps : String := {
  defValue := "4:64,6:128"
  descr := "Eye skeleton: skeleton.steps (default 4:64,6:128)"
}
register_option eye.skeleton.cases : Bool := {
  defValue := true
  descr := "Eye skeleton: skeleton.cases (default true)"
}
register_option eye.skeleton.intro : Bool := {
  defValue := true
  descr := "Eye skeleton: skeleton.intro (default true)"
}
register_option eye.skeleton.witness : Bool := {
  defValue := true
  descr := "Eye skeleton: skeleton.witness (default true)"
}
register_option eye.skeleton.funext : Bool := {
  defValue := true
  descr := "Eye skeleton: skeleton.funext (default true)"
}
register_option eye.skeleton.congr : Bool := {
  defValue := true
  descr := "Eye skeleton: skeleton.congr (default true)"
}
register_option eye.skeleton.constructor : Bool := {
  defValue := true
  descr := "Eye skeleton: skeleton.constructor (default true)"
}
register_option eye.memo.success : Bool := {
  defValue := true
  descr := "Eye cache: memo.success (default true)"
}
register_option eye.memo.failure : Bool := {
  defValue := true
  descr := "Eye cache: memo.failure (default true)"
}
register_option eye.memo.specialize : Bool := {
  defValue := true
  descr := "Eye cache: memo.specialize (default true)"
}
register_option eye.advice.facts : Bool := {
  defValue := true
  descr := "Eye advice: advice.facts (default true)"
}
register_option eye.advice.claims : Bool := {
  defValue := true
  descr := "Eye advice: advice.claims (default true)"
}
register_option eye.advice.sketches : Bool := {
  defValue := true
  descr := "Eye advice: advice.sketches (default true)"
}
register_option eye.advice.universes : Bool := {
  defValue := true
  descr := "Eye advice: advice.universes (default true)"
}
register_option eye.budget.initialPercent : Nat := {
  defValue := 50
  descr := "Eye budget: budget.initialPercent (default 50)"
}
register_option eye.budget.extraPercent : Nat := {
  defValue := 75
  descr := "Eye budget: budget.extraPercent (default 75)"
}
register_option eye.budget.initialLimit : Nat := {
  defValue := 100000
  descr := "Eye budget: budget.initialLimit (default 100000)"
}
register_option eye.budget.extraLimit : Nat := {
  defValue := 150000
  descr := "Eye budget: budget.extraLimit (default 150000)"
}
register_option eye.order.basic : String := {
  defValue := "assumption,rfl,reflection,simp,ext,acRfl,elim,induction,omega,choice,nat,grind,finish,cases,splitInduction,parts"
  descr := "Eye order: order.basic (default assumption,rfl,reflection,simp,ext,acRfl,elim,induction,omega,choice,nat,grind,finish,cases,splitInduction,parts)"
}
register_option eye.order.cheap : String := {
  defValue := "assumption,rfl,reflection,simp,induction"
  descr := "Eye order: order.cheap (default assumption,rfl,reflection,simp,induction)"
}
register_option eye.order.enhanced : String := {
  defValue := "specialize,generalize,skeleton,grindSuggestions,suggestions,library"
  descr := "Eye order: order.enhanced (default specialize,generalize,skeleton,grindSuggestions,suggestions,library)"
}
register_option eye.order.finish : String := {
  defValue := "rfl,assumption,omega,grind"
  descr := "Eye order: order.finish (default rfl,assumption,omega,grind)"
}
register_option eye.order.skeleton : String := {
  defValue := "cases,intro,witness,funext,congr,constructor"
  descr := "Eye order: order.skeleton (default cases,intro,witness,funext,congr,constructor)"
}

end Eye
