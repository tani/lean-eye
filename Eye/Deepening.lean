module
public import Eye.Search

@[expose] public section

/-!
A resumable least-fixed-point driver. The tactic runs this exact function
in blocks to let Lean process interrupts. The pause-free semantics and the
effect of resuming a paused invocation are both proved here.
-/
namespace Eye
open Lean

inductive Result where
  | paused (next : Nat)
  | solved (certs : List Expr)

/-- The result `none` denotes divergence in the least fixed point.
The caller can install a pause boundary to poll Lean for cancellation. -/
def drive (s : Scope) (js : List Job) (pause : Nat → Bool) (k : Nat) : Option Result :=
  if pause k then some (.paused k) else
    match search s js (2 ^ k) with
    | some ps => some (.solved ps)
    | none => drive s js pause (k+1)
partial_fixpoint

def nonstop (_ : Nat) : Bool := false

variable {s : Scope} {js : List Job}

def Outcome (s : Scope) (js : List Job) (pause : Nat → Bool) (i : Nat) : Result → Prop
  | .solved ps => ∃ n, i ≤ n ∧ search s js (2 ^ n) = some ps
  | .paused k => i ≤ k ∧ pause k = true ∧
    drive s js nonstop i = drive s js nonstop k

/-- No oracle for termination. Every reported success has finite evidence. -/
theorem drive_spec (s : Scope) (js : List Job) (pause : Nat → Bool) :
    ∀ i r, drive s js pause i = some r → Outcome s js pause i r := by
  refine drive.fixpoint_induct s js pause
    (fun f => ∀ i r, f i = some r → Outcome s js pause i r) ?_ ?_
  · exact Lean.Order.admissible_pi_apply _
      (fun _ => Lean.Order.admissible_pi _ (fun r => Lean.Order.Option.admissible_eq_some _ r))
  intro f ih i r eq
  dsimp only at eq
  split at eq
  · cases eq
    exact ⟨Nat.le_refl _, ‹_›, rfl⟩
  · cases h : search s js (2 ^ i) with
    | some ps =>
      simp [h] at eq
      subst r
      exact ⟨i, Nat.le_refl _, h⟩
    | none =>
      simp only [h] at eq
      have hr := ih (i+1) r eq
      cases r with
      | solved ps =>
        obtain ⟨n, hle, yes⟩ := hr
        exact ⟨n, Nat.le_of_succ_le hle, yes⟩
      | paused k =>
        obtain ⟨hle, stop, same⟩ := hr
        refine ⟨Nat.le_of_succ_le hle, stop, ?_⟩
        rw [drive.eq_1]
        simp [nonstop, h] at same ⊢
        exact same

theorem drive_sound {pause i ps} (h : drive s js pause i = some (.solved ps)) :
    Certificates s js ps := by
  obtain ⟨_, _, yes⟩ := drive_spec s js pause i _ h
  exact sound yes

/-- Pausing at a finite boundary does not lose the witness. -/
theorem resume {pause i k} (h : drive s js pause i = some (.paused k)) :
    drive s js nonstop i = drive s js nonstop k :=
  And.right (And.right (drive_spec s js pause i _ h))

theorem drive_complete (s : Scope) (js : List Job) (h : ∀ j ∈ js, Derivable s j.target) :
    ∃ ps, drive s js nonstop 0 = some (.solved ps) := by
  obtain ⟨n, ps, hn⟩ := doubling_complete s js h
  suffices aux : ∀ m k, k + m = n → ∃ qs, drive s js nonstop k = some (.solved qs) from
    aux n 0 (Nat.zero_add n)
  intro m
  induction m with
  | zero =>
    intro k eq
    have hk : k = n := by omega
    subst k
    exact ⟨ps, by rw [drive.eq_1]; simp [nonstop, hn]⟩
  | succ m ih =>
    intro k eq
    rw [drive.eq_1]
    cases e : search s js (2^k) with
    | some qs => exact ⟨qs, rfl⟩
    | none => exact ih (k+1) (by omega)

theorem unbounded_iff (s : Scope) (js : List Job) :
    (∃ ps, drive s js nonstop 0 = some (.solved ps)) ↔
    ∀ j ∈ js, Derivable s j.target := by
  constructor
  · rintro ⟨_, h⟩
    exact (drive_sound h).derivable
  · exact drive_complete s js

end Eye
