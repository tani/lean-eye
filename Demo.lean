import Eye

namespace Demo

def cat {α : Type u} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: cat xs ys

def rev {α : Type u} : List α → List α
  | [] => []
  | x :: xs => cat (rev xs) [x]

-- 1. Only statements are given. The first one depends on the others.
set_option eye.discovery false in
theorem reverseTwice {α : Type u} (xs : List α) : rev (rev xs) = xs := by
  eye [
    ∀ a b : List α, rev (cat a b) = cat (rev b) (rev a),
    ∀ a : List α, cat a [] = a,
    ∀ a b c : List α, cat (cat a b) c = cat a (cat b c)]

-- 2. Use the recursive definitions to propose and prove laws automatically.
set_option trace.Eye true in
theorem reverseTwiceAuto {α : Type u} (xs : List α) : rev (rev xs) = xs := by
  eye

-- 3. Unbounded mode checks the same first-stage hints as bounded search.
example (a b c : Nat) : a ^ (b + c) = a ^ b * a ^ c := by eye!

-- 4. No heuristics at all. Apply a local function to a local proof.
example (P Q : Prop) (f : P → Q) (p : P) : Q := by eye_enum

-- 5. The classical propositional fragment has its own complete procedure.
example (P Q : Prop) : ((P → Q) → P) → P := by eye_prop

#check Eye.eye_iff
#check Eye.PropSearch.decideValid_iff
#print axioms Eye.eye_iff
#print axioms reverseTwiceAuto
end Demo
