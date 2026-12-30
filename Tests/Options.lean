import Eye

open Lean Eye

-- The first admissible closed witness for Type has code 585.
section
set_option eye.enum.localWeight 0
set_option eye.enum.exprWeight 1
example : Type := by
  fail_if_success eye_enum (fuel := 585)
  eye_enum (fuel := 586)
set_option eye.deepening.initial 3
set_option eye.deepening.factor 3
set_option eye.deepening.blockSize 1
example : Type := by eye_enum!
end

section
set_option eye.enum.localWeight 1
set_option eye.enum.exprWeight 3
example : Type := by
  fail_if_success eye_enum (fuel := 781)
  eye_enum (fuel := 782)
end

section
set_option eye.enum.localWeight 3
set_option eye.enum.exprWeight 1
example : Type := by
  fail_if_success eye_enum (fuel := 2343)
  eye_enum (fuel := 2344)
end

section
set_option eye.enum.exprWeight 0
example (p : Prop) (h : p) : p := by
  fail_if_success eye!
  fail_if_success eye_enum!
  eye_enum
set_option eye.enum.localWeight 0
set_option eye.fuel 0
example : True := by
  fail_if_success eye
  fail_if_success eye_enum (fuel := 1)
  eye (fuel := 1)
end

section
set_option eye.heuristics false
example : True := by
  fail_if_success eye (fuel := 1)
  trivial
example (p : Prop) (h : p) : p := by eye
end

section
set_option eye.deepening.factor 1
example : True := by
  fail_if_success eye!
  eye
end

section
set_option eye.order.basic "rfl,rfl"
example : True := by
  fail_if_success eye
  trivial
end
section
set_option eye.order.basic "bad"
example : True := by
  fail_if_success eye
  trivial
end

section
set_option eye.advice.facts false
set_option eye.advice.sketches false
set_option eye.advice.claims false
example : True := by
  fail_if_success eye [True.intro]
  fail_if_success eye [True]
  fail_if_success eye [id ?_]
  eye
end

section
set_option eye.discovery false
set_option eye.order.basic ""
set_option eye.order.enhanced "grindSuggestions"
set_option eye.grind.suggestions true
example (p : Prop) : p → p := by eye
set_option eye.grind false
example (p : Prop) : p → p := by
  fail_if_success eye
  exact id
end

-- Only the selected lemma can solve this goal. No simp, grind or index lookup.
namespace Selected
opaque predicate : Nat → Prop := fun _ => True
theorem fromHyp (h : ∀ x, predicate x) : predicate 37 := h 37
set_library_suggestions (fun _ _ => pure #[{ name := ``fromHyp, score := 1.0 }])
set_option eye.discovery false
set_option eye.order.basic ""
set_option eye.order.cheap ""
set_option eye.order.enhanced "suggestions"
set_option eye.suggestions true
set_option eye.grind false
set_option eye.simp false
set_option eye.library false
set_option eye.specialize false
set_option eye.enum.localWeight 0
example (h : ∀ x, predicate x) : predicate 37 := by eye
set_option eye.suggestions.apply false
example (h : ∀ x, predicate x) : predicate 37 := by
  fail_if_success eye
  exact h 37
end Selected

section
set_option eye.order.basic "rfl"
set_option eye.discovery false
set_option eye.order.enhanced ""
set_option eye.enum.localWeight 0
example (x : Nat) : x = x := by eye
set_option eye.rfl false
example (x : Nat) : x = x := by
  fail_if_success eye
  rfl
end

section
set_option eye.order.basic "omega"
set_option eye.discovery false
set_option eye.order.enhanced ""
example (x : Nat) : x < x + 1 := by eye
set_option eye.omega false
example (x : Nat) : x < x + 1 := by
  fail_if_success eye
  omega
end

section
set_option eye.deepening.initial 0
example : True := by
  fail_if_success eye!
  eye
end
section
set_option eye.deepening.blockSize 0
example : True := by
  fail_if_success eye!
  eye
end
section
set_option eye.library.batch 0
example : True := by
  fail_if_success eye
  trivial
end
section
set_option eye.budget.extraPercent 101
example : True := by
  fail_if_success eye
  trivial
end
section
set_option eye.library.rewriteSizes "4:"
example : True := by
  fail_if_success eye
  trivial
end
section
set_option eye.advice.sketches true
example : True := by
  fail_if_success eye [match true, true with | true => id ?_]
  eye
end

-- A sparse schedule with general expressions disabled never reaches Prop.
section
set_option eye.enum.exprWeight 0
example : Type := by
  fail_if_success eye_enum (fuel := 1172)
  exact Prop
end
