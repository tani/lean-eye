import Eye

/-!
A Lean 4 development suite following the 48 *statements* in HOL.jl's
`tools/auto_candidates.tsv`. Source HOL Light revision:
`2363e2280b480f751c65f1f1975070b42eec37a2`.

The comparison is qualitative. Lean's default simplifier and `grind` may already
have library facts for these functions. It is not a dependency-isolated replay
of HOL Light proofs, and there is no numerical comparison with HOL.jl's budget.
No answer theorem is supplied as advice.
-/
namespace EyeBench

universe u v
variable {α : Type u} {β : Type v}

section Logic
-- HOL booleans in logical positions become propositions. Quantification over
-- arbitrary Lean types also covers empty types, except for Hilbert choice.
theorem CONJ_ASSOC (p q r : Prop) : (p ∧ q ∧ r) ↔ (p ∧ q) ∧ r := by eye
theorem IMP_CONJ (p q r : Prop) : (p ∧ q → r) ↔ (p → q → r) := by eye
theorem SWAP_EXISTS_THM (P : α → β → Prop) :
    (∃ x y, P x y) ↔ (∃ y x, P x y) := by eye
theorem SWAP_FORALL_THM (P : α → β → Prop) :
    (∀ x y, P x y) ↔ (∀ y x, P x y) := by eye
theorem FORALL_AND_THM (P Q : α → Prop) :
    (∀ x, P x ∧ Q x) ↔ (∀ x, P x) ∧ (∀ x, Q x) := by eye
theorem EXISTS_OR_THM (P Q : α → Prop) :
    (∃ x, P x ∨ Q x) ↔ (∃ x, P x) ∨ (∃ x, Q x) := by eye
theorem LEFT_EXISTS_AND_THM (P : α → Prop) (q : Prop) :
    (∃ x, P x ∧ q) ↔ (∃ x, P x) ∧ q := by eye
theorem EXISTS_REFL (a : α) : ∃ x, x = a := by eye
theorem UNWIND_THM1 (P : α → Prop) (a : α) : (∃ x, a = x ∧ P x) ↔ P a := by eye
theorem MONO_EXISTS (P Q : α → Prop) :
    (∀ x, P x → Q x) → (∃ x, P x) → (∃ x, Q x) := by eye
theorem SELECT_UNIQUE [Nonempty α] (P : α → Prop) (x : α) :
    (∀ y, P y ↔ y = x) → Classical.epsilon P = x := by eye
theorem COND_SWAP (p : Prop) [Decidable p] (x y : α) :
    (if ¬p then x else y) = if p then y else x := by eye
end Logic

section Arithmetic
theorem ADD_SUC (m n : Nat) : m + n.succ = (m + n).succ := by eye
theorem ADD_EQ_0 (m n : Nat) : m + n = 0 ↔ m = 0 ∧ n = 0 := by eye
theorem EQ_ADD_LCANCEL (m n p : Nat) : m + n = m + p ↔ n = p := by eye
theorem EQ_ADD_RCANCEL (m n p : Nat) : m + p = n + p ↔ m = n := by eye
theorem MULT_0 (m : Nat) : m * 0 = 0 := by eye
theorem MULT_SUC (m n : Nat) : m * n.succ = m + m * n := by eye
theorem MULT_SYM (m n : Nat) : m * n = n * m := by eye
theorem LEFT_ADD_DISTRIB (m n p : Nat) : m * (n + p) = m * n + m * p := by eye
theorem MULT_ASSOC (m n p : Nat) : m * (n * p) = m * n * p := by eye
theorem EXP_ADD (m n p : Nat) : m ^ (n + p) = m ^ n * m ^ p := by eye
theorem SUB_REFL (n : Nat) : n - n = 0 := by eye
-- Evenness by its residue class.
theorem EVEN_ADD (m n : Nat) : (m+n) % 2 = 0 ↔ (m % 2 = 0 ↔ n % 2 = 0) := by eye
end Arithmetic

section Lists
theorem MAP_APPEND (f : α → β) (xs ys : List α) :
    (xs ++ ys).map f = xs.map f ++ ys.map f := by eye
theorem LENGTH_MAP (xs : List α) (f : α → β) : (xs.map f).length = xs.length := by eye
theorem ITLIST_APPEND (f : α → β → β) (a : β) (xs ys : List α) :
    (xs ++ ys).foldr f a = xs.foldr f (ys.foldr f a) := by eye
theorem MAP_REVERSE (f : α → β) (xs : List α) :
    (xs.map f).reverse = xs.reverse.map f := by eye
theorem REVERSE_EQ_EMPTY (xs : List α) : xs.reverse = [] ↔ xs = [] := by eye
theorem APPEND_LCANCEL (xs ys zs : List α) : xs ++ ys = xs ++ zs ↔ ys = zs := by eye
theorem APPEND_RCANCEL (xs ys zs : List α) : xs ++ zs = ys ++ zs ↔ xs = ys := by eye
theorem LENGTH_REPLICATE (n : Nat) (x : α) : (List.replicate n x).length = n := by eye
-- ALL and FILTER use Boolean-valued predicates in Lean's list API.
theorem ALL_MAP (P : β → Bool) (f : α → β) (xs : List α) :
    (xs.map f).all P = true ↔ xs.all (P ∘ f) = true := by eye
theorem MEM_MAP (f : α → β) (y : β) (xs : List α) :
    y ∈ xs.map f ↔ ∃ x, x ∈ xs ∧ y = f x := by eye
theorem FILTER_APPEND (P : α → Bool) (xs ys : List α) :
    (xs ++ ys).filter P = xs.filter P ++ ys.filter P := by eye
theorem MEM_FILTER (P : α → Bool) (xs : List α) (x : α) :
    x ∈ xs.filter P ↔ P x = true ∧ x ∈ xs := by eye
end Lists

section Sets
-- Sets are predicates. The conclusions use equality of functions, not a
-- weakened pointwise reformulation.
def sub (s t : α → Prop) := ∀ x, s x → t x
def emp : α → Prop := fun _ => False
def cup (s t : α → Prop) : α → Prop := fun x => s x ∨ t x
def cap (s t : α → Prop) : α → Prop := fun x => s x ∧ t x
def diff (s t : α → Prop) : α → Prop := fun x => s x ∧ ¬t x
def insert (x : α) (s : α → Prop) : α → Prop := fun y => y = x ∨ s y
def disjoint (s t : α → Prop) := cap s t = emp
variable (s t r : α → Prop)
theorem SUBSET_REFL : sub s s := by eye
theorem SUBSET_TRANS : sub s t ∧ sub t r → sub s r := by eye
theorem SUBSET_ANTISYM : sub s t ∧ sub t s → s = t := by eye
theorem EMPTY_SUBSET : sub emp s := by eye
theorem UNION_COMM : cup s t = cup t s := by eye
theorem UNION_ASSOC : cup (cup s t) r = cup s (cup t r) := by eye
-- Despite its HOL name the original formula distributes intersection over union.
theorem UNION_OVER_INTER : cap s (cup t r) = cup (cap s t) (cap s r) := by eye
theorem INTER_SUBSET :
    (∀ s t : α → Prop, sub (cap s t) s) ∧ (∀ s t : α → Prop, sub (cap t s) s) := by eye
theorem DIFF_EQ_EMPTY : diff s s = emp := by eye
theorem SUBSET_UNION :
    (∀ s t : α → Prop, sub s (cup s t)) ∧ (∀ s t : α → Prop, sub s (cup t s)) := by eye
theorem INSERT_COMM (x y : α) : insert x (insert y s) = insert y (insert x s) := by eye
theorem DISJOINT_SYM : disjoint s t ↔ disjoint t s := by eye
end Sets

end EyeBench
