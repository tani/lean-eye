module
public import Init

@[expose] public section

/-!
A reflective tautology checker. Compiling with a success and a failure
continuation makes short-circuit evaluation explicit. A branch only splits
on atoms that the current path has not already assigned.
-/
namespace Eye.PropSearch

inductive Formula where
  | atom (index : Nat)
  | top
  | bot
  | neg (p : Formula)
  | conj (p q : Formula)
  | disj (p q : Formula)
  | impl (p q : Formula)
  | iff (p q : Formula)
  deriving Repr, DecidableEq, Inhabited

def eval (v : Nat → Prop) : Formula → Prop
  | .atom i => v i
  | .top => True
  | .bot => False
  | .neg p => ¬ eval v p
  | .conj p q => eval v p ∧ eval v q
  | .disj p q => eval v p ∨ eval v q
  | .impl p q => eval v p → eval v q
  | .iff p q => eval v p ↔ eval v q

inductive Tree where
  | accept
  | reject
  | test (i : Nat) (yes no : Tree)

/-- On success continue with `yes`, on failure with `no`. -/
def compile : Formula → Tree → Tree → Tree
  | .atom i, yes, no => .test i yes no
  | .top, yes, _ => yes
  | .bot, _, no => no
  | .neg p, yes, no => compile p no yes
  | .conj p q, yes, no => compile p (compile q yes no) no
  | .disj p q, yes, no => compile p yes (compile q yes no)
  | .impl p q, yes, no => compile p (compile q yes no) yes
  | .iff p q, yes, no => compile p (compile q yes no) (compile q no yes)

/-- Interpret a decision tree at a single total valuation. -/
def accepts (v : Nat → Prop) : Tree → Prop
  | .accept => True
  | .reject => False
  | .test i yes no => (v i → accepts v yes) ∧ (¬ v i → accepts v no)

theorem compile_correct (v : Nat → Prop) (p : Formula) (yes no : Tree) :
    accepts v (compile p yes no) ↔
    (eval v p → accepts v yes) ∧ (¬ eval v p → accepts v no) := by
  induction p generalizing yes no with
  | atom i => rfl
  | top | bot => simp [compile, eval]
  | neg p ih => simp [compile, eval, ih, and_comm]
  | conj p q hp hq | disj p q hp hq | impl p q hp hq | iff p q hp hq =>
    by_cases h : eval v p <;> simp [compile, eval, hp, hq, h, and_comm]

abbrev Assignment := Nat → Option Bool

def extend (a : Assignment) (i : Nat) (b : Bool) : Assignment :=
  fun j => if i == j then some b else a j

def Agrees (a : Assignment) (v : Nat → Prop) : Prop :=
  ∀ i b, a i = some b → (v i ↔ b = true)

theorem agrees_extend (a : Assignment) (v : Nat → Prop) (i : Nat) (b : Bool)
    (unknown : a i = none) :
    Agrees (extend a i b) v ↔ Agrees a v ∧ (v i ↔ b = true) := by
  constructor
  · intro h
    refine ⟨?_, h i b (by simp [extend])⟩
    intro j c hc
    have hne : i ≠ j := by
      intro he
      subst j
      simp [unknown] at hc
    exact h j c (by simp [extend, hne, hc])
  · rintro ⟨ha, hb⟩ j c hc
    by_cases he : i = j
    · subst j
      have : b = c := by simpa [extend] using hc
      subst c
      exact hb
    · exact ha j c (by simpa [extend, he] using hc)

/-- Test all paths consistent with the decisions already made. -/
def search : Tree → Assignment → Bool
  | .accept, _ => true
  | .reject, _ => false
  | .test i yes no, a =>
    match a i with
    | some true => search yes a
    | some false => search no a
    | none => search yes (extend a i true) && search no (extend a i false)

theorem search_correct (t : Tree) (a : Assignment) :
    search t a = true ↔ ∀ v, Agrees a v → accepts v t := by
  induction t generalizing a with
  | accept => simp [search, accepts]
  | reject =>
    refine ⟨by simp [search], fun h => False.elim (h (fun i => a i = some true) ?_)⟩
    intro i b hb
    simp [hb]
  | test i yes no hy hn =>
    cases hi : a i with
    | some b =>
      cases b with
      | true =>
        simp only [search, hi, hy, accepts]
        exact ⟨fun h v hv => ⟨fun _ => h v hv,
                    fun hnv => False.elim (hnv ((hv i true hi).mpr rfl))⟩,
               fun h v hv => (h v hv).1 ((hv i true hi).mpr rfl)⟩
      | false =>
        simp only [search, hi, hn, accepts]
        have neg (v) (hv : Agrees a v) : ¬ v i := fun h => Bool.false_ne_true ((hv i false hi).mp h)
        exact ⟨fun h v hv => ⟨fun hp => False.elim (neg v hv hp), fun _ => h v hv⟩,
               fun h v hv => (h v hv).2 (neg v hv)⟩
    | none =>
      simp only [search, hi, Bool.and_eq_true_iff, hy, hn, agrees_extend _ _ _ _ hi, accepts]
      simp only [Bool.false_eq_true, iff_true, iff_false]
      exact ⟨fun h v hv =>
                ⟨fun hp => h.1 v ⟨hv, hp⟩, fun hnp => h.2 v ⟨hv, hnp⟩⟩,
             fun h => ⟨fun v hv => (h v hv.1).1 hv.2, fun v hv => (h v hv.1).2 hv.2⟩⟩

def decideValid (p : Formula) : Bool :=
  search (compile p .accept .reject) (fun _ => none)

theorem decideValid_iff (p : Formula) :
    decideValid p = true ↔ ∀ v, eval v p := by
  simp [decideValid, search_correct, Agrees, compile_correct, accepts]

theorem sound (p : Formula) (h : decideValid p = true) (v : Nat → Prop) : eval v p :=
  (decideValid_iff p).mp h v

theorem complete (p : Formula) (h : ∀ v, eval v p) : decideValid p = true :=
  (decideValid_iff p).mpr h

end Eye.PropSearch
