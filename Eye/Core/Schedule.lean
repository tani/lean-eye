module
public import Eye.Core.Kernel

@[expose] public section

/-!
Fair dovetailing. The decoder is a parameter here so that the provenance of
each completeness assumption is visible. Search.lean discharges coverage of all admissible witnesses.
-/
namespace Eye
open Lean

abbrev Decoder := Nat → Option Expr

def checked (s : Scope) (t : Expr) : Option Expr → Option Expr
  | none => none
  | some p => if accepts s t p then some p else none

/-- One priority proposal cannot displace even one code unless it solves the goal. -/
def step (d : Decoder) (s : Scope) (j : Job) (i : Nat) : Option Expr :=
  match checked s j.target j.hints[i]? with
  | some p => some p
  | none => checked s j.target (d i)

/-- The half-open window [start, start + fuel). -/
def scan (d : Decoder) (s : Scope) (j : Job) : Nat → Nat → Option Expr
  | _, 0 => none
  | start, fuel+1 =>
    match step d s j start with
    | some p => some p
    | none => scan d s j (start+1) fuel

variable {d : Decoder} {s : Scope} {j : Job} {p t : Expr} {i a k : Nat}

theorem checked_sound {o : Option Expr} (h : checked s t o = some p) :
    Proves s t p := by
  cases o with
  | none => contradiction
  | some e =>
    simp only [checked] at h
    split at h
    · cases h
      exact (accepts_iff ..).mp ‹_›
    · contradiction

theorem step_sound (h : step d s j i = some p) : Proves s j.target p := by
  unfold step at h
  split at h
  · cases h
    exact checked_sound ‹_›
  · exact checked_sound h

theorem scan_sound (h : scan d s j a k = some p) : Proves s j.target p := by
  induction k generalizing a with
  | zero => contradiction
  | succ k ih =>
    rw [scan] at h
    split at h
    · cases h
      exact step_sound ‹_›
    · exact ih h

/-- No entry of either stream can be skipped in an unsuccessful window. -/
theorem scan_fair (miss : scan d s j a k = none) (lo : a ≤ i) (hi : i < a+k) :
    checked s j.target j.hints[i]? = none ∧ checked s j.target (d i) = none := by
  have h : step d s j i = none := by
    induction k generalizing a with
    | zero => omega
    | succ k ih =>
      rw [scan] at miss
      cases e : step d s j a with
      | some q => simp [e] at miss
      | none =>
        simp only [e] at miss
        by_cases h : i = a
        · exact h.symm ▸ e
        · exact ih miss (by omega) (by omega)
  unfold step at h
  cases e : checked s j.target j.hints[i]? <;> simp_all

/-- A concrete witness code gives a sufficient finite budget, for arbitrary hints. -/
theorem scan_hit (code : d i = some p) (hp : Proves s j.target p)
    (lo : a ≤ i) (hi : i < a+k) : ∃ q, scan d s j a k = some q := by
  cases h : scan d s j a k with
  | some q => exact ⟨q, rfl⟩
  | none =>
    have bad := (scan_fair h lo hi).2
    simp [code, checked, (accepts_iff ..).mpr hp] at bad

/-- More fuel cannot change an answer already found. -/
theorem scan_stable (h : scan d s j a k = some p) {n : Nat} (le : k ≤ n) :
    scan d s j a n = some p := by
  induction k generalizing a n with
  | zero => contradiction
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [scan] at h ⊢
      split at h <;> simp_all

/-- A finite list of *required* statements. The order of the answers is preserved. -/
def batch (d : Decoder) (s : Scope) (k : Nat) : List Job → Option (List Expr)
  | [] => some []
  | j :: js => do
    let p ← scan d s j 0 k
    let ps ← batch d s k js
    return p :: ps

inductive Certificates (s : Scope) : List Job → List Expr → Prop where
  | nil : Certificates s [] []
  | cons {j js p ps} : Proves s j.target p → Certificates s js ps →
      Certificates s (j :: js) (p :: ps)

theorem batch_sound {js ps} (h : batch d s k js = some ps) :
    Certificates s js ps := by
  induction js generalizing ps with
  | nil =>
    simp [batch] at h
    subst ps
    exact .nil
  | cons j js ih =>
    cases ep : scan d s j 0 k <;> cases es : batch d s k js <;> simp [batch, ep, es] at h
    subst ps
    exact .cons (scan_sound ep) (ih es)

theorem Certificates.derivable {js ps} (h : Certificates s js ps) :
    ∀ j ∈ js, Derivable s j.target := by
  induction h with
  | nil => simp
  | cons hp _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ⟨_, hp⟩
    · exact ih j hj

/-- There is a single threshold and a stable list of certificates for all larger
budgets. This includes the empty list and duplicated or reordered obligations. -/
theorem batch_complete_of_coverage
    (coverage : ∀ t e, Proves s t e → ∃ i, d i = some e) (js : List Job)
    (h : ∀ j ∈ js, Derivable s j.target) :
    ∃ k ps, ∀ n ≥ k, batch d s n js = some ps := by
  induction js with
  | nil => exact ⟨0, [], fun _ _ => rfl⟩
  | cons j js ih =>
    obtain ⟨k, ps, hk⟩ := ih (fun x hx => h x (List.mem_cons_of_mem j hx))
    obtain ⟨e, he⟩ := h j (by simp)
    obtain ⟨i, hi⟩ := coverage j.target e he
    obtain ⟨p, hp⟩ := scan_hit (j := j) (k := i+1) hi he (Nat.zero_le i) (by omega)
    refine ⟨max (i+1) k, p :: ps, ?_⟩
    intro n hn
    simp [batch, scan_stable hp (show i+1 ≤ n by omega), hk n (by omega)]

end Eye
