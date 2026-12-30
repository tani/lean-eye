import Eye

/-! Regression tests. Every positive example is elaborated and checked by Lean. -/
namespace EyeTests
open Lean Eye

example (P Q R : Prop) (p : P) (f : P → Q) (g : Q → R) : R := by eye [Q]
universe u
-- Universe inference in declaration headers finishes after the proof argument.
example {α β : Sort _} (e : α = β) (x : α) :
    cast (by eye : α = β) x = cast e x := by eye
example {α : Sort _} (h : Nonempty α) (p : Nonempty α → Prop) :
    p (by eye : Nonempty α) ↔ p h := by eye
example {α : Sort _} (h : Nonempty α) (p : Nonempty α → Prop) :
    p (by
      fail_if_success eye (fuel := 0)
      fail_if_success eye [False]
      eye : Nonempty α) ↔ p h := by eye
example {α : Sort _} (a : α) (p : Nonempty α → Prop) :
    p (by eye : Nonempty α) ↔ p ⟨a⟩ := by eye

example {α} (p : Nonempty α → Prop) :
    (∀ a, p (by eye : Nonempty α)) ↔ ∀ a : α, p ⟨a⟩ := by eye

private def fixedHeader (_h : Nonempty PUnit.{1}) (p : Nonempty PUnit.{_} → Prop) :=
  p (by
    fail_if_success eye
    exact ⟨PUnit.unit⟩)

private def generalHeader {α : Sort _} (h : Nonempty α) (p : Nonempty α → Prop) :=
  p (by eye)

private def competingHeaders {α : Sort _} (h : Nonempty α)
    (_fixed : Nonempty PUnit.{1}) (p : Nonempty α → Prop) :=
  p (by eye)

run_meta do
  unless (← getConstInfo ``fixedHeader).levelParams.length == 1 do
    throwError "fixed-level hypothesis constrained the header universe"
  unless (← getConstInfo ``generalHeader).levelParams.length == 1 do
    throwError "general header proof lost its universe parameter"
  unless (← getConstInfo ``competingHeaders).levelParams.length == 1 do
    throwError "competing hypothesis constrained the header universe"

private structure PulledTrans {α : Type} (r : α → α → Prop) : Prop where
  trans : ∀ x y z, r x y → r y z → r x z

example {α β : Type} (r : β → β → Prop) (f : α → β)
    (h : ∀ x y z, r x y → r y z → r x z) :
    PulledTrans (fun a b => r (f a) (f b)) := by eye [h]

private class ReflexiveLaw {α : Type} (r : α → α → Prop) : Prop where
  refl : ∀ x, r x x

private class RelationLaws {α : Type} (r : α → α → Prop) : Prop extends ReflexiveLaw r where
  trans : ∀ x y z, r x y → r y z → r x z

example {α : Type} (r : α → α → Prop) (h : Equivalence r) :
    RelationLaws r := by eye [h.refl, @Equivalence.trans α r h]

example (α : Type) : RelationLaws (α := α) (fun a b => a = b) := by eye

private structure Cancellation {α : Type} (f : α → α) : Prop where
  cancel : ∀ a b, f a = f b → a = b

set_option eye.order.basic "parts" in
example {α : Type} [Subsingleton α] (f : α → α) : Cancellation f := by eye

set_option eye.order.basic "elim" in
example {α : Type} {p : α → Prop} : (∃ a, p a) ↔ ∃ x : PLift α, p x.down := by eye

set_option eye.order.basic "elim" in
example {α β : Sort _} (x : α) (f : α → β) : Nonempty β := by eye

example (α : Sort u) (P : Prop) : (∃ _ : α, P) ↔ Nonempty α ∧ P := by eye
example (α β : Type) : Nonempty (α ⊕ β) ↔ Nonempty α ∨ Nonempty β := by eye
example {α : Type} {β : α → Type} :
    Nonempty (Sigma β) ↔ ∃ a, Nonempty (β a) := by eye

example (P : Prop) (h : P) : P := by eye [LawfulFunctor.mk]
example (P : Prop) (h : P) : P := by
  fail_if_success eye [Nat.succ]
  eye

section Enumeration

-- The closed term 'Prop : Type' is reached through the complete lane at
-- position 2 * 585 + 1. The smaller window ends immediately before its code.
#guard decodeCandidate (WireCode.pack (.leaf (2 ^ 30))) == none
#guard encodeExpr (.sort .zero) == 585
example : Type := by
  fail_if_success eye_enum (fuel := 1171)
  eye_enum (fuel := 1172)
-- Requires several resumptions and a genuine odd slot, without any heuristic.
example : Type := by eye_enum!
example (P Q : Prop) (f : P → Q) (p : P) : Q := by eye_enum
example (α : Type u) (P : α → Prop) (x : α) (p : P x) : P x := by eye_enum
example (α : Type u) (x : α) : α := by eye
example : True := by
  fail_if_success eye (fuel := 0)
  eye (fuel := 1)
example (P : Prop) (p : P) : P := by eye!

-- The codec includes metadata, syntax, binder annotations, and universe levels.
-- Syntax coverage does not give a free pass to ill-typed terms.
private def sample : Expr :=
  .mdata { entries := [(`source, .ofSyntax (.node .none `κ #[.atom .none "語",
    .ident .none "変数".toRawSubstring `α [.decl `b ["c"]]])), (`offset, .ofInt (-43))] }
    (.lam `x (.sort (.imax (.param `u) (.succ .zero)))
      (.proj `Pair 0 (.bvar 0)) .strictImplicit)
#guard (decodeExpr (encodeExpr sample)).map encodeExpr == some (encodeExpr sample)

run_meta do
  let s : Scope := ⟨← getEnv, {}, #[]⟩
  let truth := mkConst ``True
  let p := mkConst ``True.intro
  let bad : List Expr := [.bvar 0, .mvar ⟨`hole⟩, .fvar ⟨`orphan⟩, .sort (.param `foreign),
    .const `notRegistered [], .app p p, .const ``True.intro [.zero],
    .proj `Nat 0 (mkRawNatLit 0),
    mkApp2 (mkConst ``sorryAx [.zero]) truth (mkConst ``Bool.true)]
  for e in bad do
    if accepts s truth e then throwError "invalid expression accepted"
  unless accepts s truth p do throwError "valid proof rejected"
  let j : Job := ⟨truth, bad ++ [p]⟩
  unless (search s [j] (bad.length+1)).isSome do throwError "lost later suggestion"
  if (search s [j] bad.length).isSome then throwError "window off by one"
  -- Invalid advice does not starve the full expression decoder.
  let adv := List.replicate 1172 (mkRawNatLit 0)
  unless (search s [⟨mkSort (.succ .zero), adv⟩] 1172).isSome do
    throwError "priority suggestions starved enumeration"
  -- No scan from zero is needed for this very large witness code.
  let idx := 2 * encodeExpr p + 1
  unless (scan (stream #[]) s ⟨truth, []⟩ idx 1).isSome do
    throwError "the complete stream did not reconstruct True.intro"
  if (search s [⟨truth, [p]⟩, ⟨mkConst ``False, [p]⟩] 1).isSome then
    throwError "an invalid second obligation was ignored"

end Enumeration

section Reflection
open Eye.PropSearch
#guard decideValid (.impl (.neg (.neg (.atom 123))) (.atom 123))
#guard !(decideValid (.impl (.atom 0) (.atom 1)))
#guard decideValid (.iff (.conj (.atom 0) (.atom 1)) (.conj (.atom 1) (.atom 0)))
theorem peirce (P Q : Prop) : ((P → Q) → P) → P := by eye_prop
example (P Q R : Prop) (h : P → Q) (p : P ∨ R) (r : ¬R) : Q := by eye_prop
example {α : Type u} (x y : α) : x = y ∨ x ≠ y := by eye_prop
example (p : Nat → Prop) (h : ∀ i, p i) : p 3 := by
  fail_if_success eye_prop
  eye
end Reflection

section Advice
private class AdviceLaw (α : Type) where
  law : ∀ x : α, x = x

private theorem adviceLaw {α : Type} [AdviceLaw α] (x : α) : x = x :=
  AdviceLaw.law x

-- The expected proposition determines the class parameter of an applied hint.
example {α : Type} [AdviceLaw α] (x : α) : x = x := by
  eye [id (adviceLaw _)]

-- The same recovery can use a local proposition when the goal is unrelated.
example {α : Type} [AdviceLaw α] (x : α) (_h : x = x) (P : Prop) (p : P) : P := by
  eye [id (adviceLaw _)]

example {α : Type} (x : α) : x = x := by
  fail_if_success eye [id (adviceLaw _)]
  eye

example (xs ys zs : List Nat) : xs ++ ys ++ zs = xs ++ (ys ++ zs) := by
  eye [List.append_assoc]
example (P Q : Prop) (h : P → Q) (p : P) : Q := by
  eye [h, P, P]
example (P Q : Prop) (h : P → Q) (g : Q → P) : True := by
  fail_if_success eye [P, Q]
  fail_if_success eye [False]
  fail_if_success eye [42]
  eye
example (a b : Nat) : 2 ^ (a + b) = 2 ^ a * 2 ^ b := by eye
example (a b c : Nat) (h : a + 1 ≤ b) (k : b + 1 ≤ c) : a < c := by eye
example (α : Type u) (P : α → Prop) (h : ∃ x, P x) : ¬ ∀ x, ¬P x := by eye
end Advice

-- Fresh operations without registered algebraic simp theorems.
def stitch {α : Type u} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: stitch xs ys

def turn {α : Type u} : List α → List α
  | [] => []
  | x :: xs => stitch (turn xs) [x]

-- Reverse dependency order. Only required claims can supply cuts in this test.
set_option eye.discovery false in
theorem byClaims {α : Type u} (xs : List α) : turn (turn xs) = xs := by
  fail_if_success eye
  eye [
    ∀ ys zs : List α, turn (stitch ys zs) = stitch (turn zs) (turn ys),
    ∀ ys : List α, stitch ys [] = ys,
    ∀ ys zs ws : List α, stitch (stitch ys zs) ws = stitch ys (stitch zs ws)]

theorem byDiscovery {α : Type u} (xs : List α) : turn (turn xs) = xs := by
  eye

theorem quantified : ∀ {α : Type u} (xs : List α), turn (turn xs) = xs := by
  eye!

-- Non-list carrier. Of the two possible orientations suggested by discovery,
-- only the order-reversing law is valid.
inductive Word where
  | empty
  | push : Bool → Word → Word
def joinWord : Word → Word → Word
  | .empty, b => b
  | .push x a, b => .push x (joinWord a b)
def mirror : Word → Word
  | .empty => .empty
  | .push x a => joinWord (mirror a) (.push x .empty)
theorem involution (a : Word) : mirror (mirror a) = a := by eye
example : True := by
  fail_if_success eye [∀ a b, mirror (joinWord a b) = joinWord (mirror a) (mirror b)]
  eye

end EyeTests

set_option eye.split true in
example {α β γ : Sort u} {f : α → γ} {g : β → γ} {x : α} {y : β}
    (hf : HEq f g) (hx : HEq x y) : f x = g y := by
  fail_if_success eye (fuel := 0)
  eye

section Sketches

-- Local assumptions introduced by the term are available only in its holes.
example (P Q : Prop) : P ∧ Q → Q ∧ P := by
  eye [fun h => And.intro ?_ ?_]

example (P : Prop) (h : P) : P ∧ P := by
  fail_if_success eye (fuel := 0) [And.intro ?_ ?_]
  fail_if_success eye [And.intro ?_ ?_, False]
  fail_if_success eye [And.intro ?_ ?_, And.intro ?_ ?_]
  eye [And.intro ?_ ?_, P]

example : True := by
  fail_if_success eye [(fun (_ : False) => True.intro) ?_]
  fail_if_success eye [(fun (_ : Nat) => True.intro) ?_]
  eye

end Sketches

namespace EyeTests
open Lean Meta Eye

-- Two independent universe parameters and a polymorphic class argument.
example {α : Type u} {β : Type v} (xs : List α) (f : α → β) :
    (xs.map f).length = xs.length := by eye [List.length_map]

example {α : Type u} [BEq α] [LawfulBEq α] (a : α) :
    (a == a) = true := by eye [beq_iff_eq]

-- Require two uses of the same rule, with independent and swapped universe
-- levels. Neither the premise nor the conclusion can be found by rewriting.
section
private class Link (α : Type u) (β : Type v) where
  src : α → β → Prop
  dst : α → β → Prop
  step : ∀ a b, src a b → dst a b
  law : ∀ a b, src a b ↔ dst a b

set_option eye.order.basic ""
set_option eye.order.cheap ""
set_option eye.order.enhanced "specialize"
set_option eye.discovery false
set_option eye.simp false
set_option eye.solveByElim.depth 5

example {α : Type u} {β : Type v} [Link α β] [Link β α] (a : α) (b : β)
    (h : Link.src a b) (k : Link.src b a) : Link.dst a b ∧ Link.dst b a := by
  fail_if_success eye [False, Link.step]
  eye [Link.step]

example {α : Type u} {β : Type v} [Link α β] (a : α) (b : β)
    (h : Link.src a b) (p : Prop) (f : Link.dst a b → p) : p := by
  eye [Link.step]

example {α : Type u} {β : Type v} [Link α β] (a : α) (b : β) :
    Link.dst a b ↔ Link.src a b := by eye [Link.law]

-- A local name must not silently turn into a global projection.
open Link in
example {α : Type u} {β : Type v} [Link α β] (a : α) (b : β)
    (P : Prop) (step : P) (h : Link.src a b) : P ∧ Link.dst a b := by
  fail_if_success eye [step]
  eye [step, Link.step]
end

-- Check the actual specializer independently of simp and library search.
run_meta do
  let goal ← inferType (mkApp2 (mkConst ``Nat.add_comm) (mkNatLit 7) (mkNatLit 3))
  let some (_, t, _) := goal.eq? | throwError "expected equality"
  let ps ← Enhanced.specialize ``Nat.add_comm #[t]
  unless ps.any (accepts ⟨← getEnv, ← getLCtx, #[]⟩ goal) do
    throwError "no well-scoped specialization"

example (P Q : Prop) (h : P → Q) (k : Q → P) : True := by
  fail_if_success eye [And.intro ?_ ?_]
  fail_if_success eye [(fun (_ : P ∧ Q) => True.intro) ?_]
  eye

-- Reusing a result must not leak the first branch's local assumption.
example (P Q : Prop) : True ∨ (P ∧ Q) := by
  fail_if_success eye [(fun (_ : (P → P) ∧ (Q → P)) => (Or.inl True.intro : True ∨ (P ∧ Q))) (And.intro ?_ ?_)]
  eye
end EyeTests
