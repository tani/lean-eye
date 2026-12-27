import Eye

/-! Regression tests. Every positive example is elaborated and checked by Lean. -/
namespace EyeTests
open Lean Eye

example (P Q R : Prop) (p : P) (f : P → Q) (g : Q → R) : R := by eye [Q]
universe u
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
    .ident .none "変数".toSubstring `α [.decl `b ["c"]]])), (`offset, .ofInt (-43))] }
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
