module
public import Eye.Core.Search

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

structure DeepeningConfig where
  initial : Nat := 1
  factor : Nat := 2
  blockSize : Nat := 4
  deriving Inhabited, Repr

def DeepeningConfig.window (c : DeepeningConfig) (i : Nat) := c.initial * c.factor ^ i

def DeepeningConfig.Valid (c : DeepeningConfig) : Prop :=
  0 < c.initial ∧ 2 ≤ c.factor ∧ 0 < c.blockSize

theorem DeepeningConfig.grows (c : DeepeningConfig) (h : c.Valid) (i : Nat) :
    i ≤ c.window i := by
  unfold window
  exact Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := i)))
    (Nat.le_trans (Nat.pow_le_pow_left h.2.1 i) (Nat.le_mul_of_pos_left _ h.1))

/-- The result `none` denotes divergence in the least fixed point.
The caller can install a pause boundary to poll Lean for cancellation. -/
def driveWith (d : Decoder) (w : Nat → Nat) (s : Scope) (js : List Job) (pause : Nat → Bool) (k : Nat) : Option Result :=
  if pause k then some (.paused k) else
    match batch d s (w k) js with
    | some ps => some (.solved ps)
    | none => driveWith d w s js pause (k+1)
partial_fixpoint

abbrev drive (s : Scope) := driveWith (stream (localsOf s)) (fun k => 2 ^ k) s

def nonstop (_ : Nat) : Bool := false

variable {s : Scope} {js : List Job}

namespace Configured
variable (d : Decoder) (w : Nat → Nat)
def Outcome (s : Scope) (js : List Job) (pause : Nat → Bool) (i : Nat) : Result → Prop
  | .solved ps => ∃ n, i ≤ n ∧ batch d s (w n) js = some ps
  | .paused k => i ≤ k ∧ pause k = true ∧
    driveWith d w s js nonstop i = driveWith d w s js nonstop k

/-- No oracle for termination. Every reported success has finite evidence. -/
theorem drive_spec (s : Scope) (js : List Job) (pause : Nat → Bool) :
    ∀ i r, driveWith d w s js pause i = some r → Outcome d w s js pause i r := by
  refine driveWith.fixpoint_induct d w s js pause
    (fun f => ∀ i r, f i = some r → Outcome d w s js pause i r) ?_ ?_
  · exact Lean.Order.admissible_pi_apply _
      (fun _ => Lean.Order.admissible_pi _ (fun r => Lean.Order.Option.admissible_eq_some _ r))
  intro f ih i r eq
  dsimp only at eq
  split at eq
  · cases eq
    exact ⟨Nat.le_refl _, ‹_›, rfl⟩
  · cases h : batch d s (w i) js with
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
        rw [driveWith.eq_1]
        simp [nonstop, h] at same ⊢
        exact same

theorem drive_sound {pause i ps} (h : driveWith d w s js pause i = some (.solved ps)) :
    Certificates s js ps := by
  obtain ⟨_, _, yes⟩ := drive_spec d w s js pause i _ h
  exact batch_sound yes

/-- Pausing at a finite boundary does not lose the witness. -/
theorem resume {pause i k} (h : driveWith d w s js pause i = some (.paused k)) :
    driveWith d w s js nonstop i = driveWith d w s js nonstop k :=
  And.right (And.right (drive_spec d w s js pause i _ h))


end Configured
abbrev Outcome (s : Scope) := Configured.Outcome (stream (localsOf s)) (fun k => 2 ^ k) s
theorem drive_spec (s : Scope) (js : List Job) (pause : Nat → Bool) :
    ∀ i r, drive s js pause i = some r → Outcome s js pause i r :=
  Configured.drive_spec _ _ s js pause

theorem drive_sound {pause i ps} (h : drive s js pause i = some (.solved ps)) :
    Certificates s js ps := Configured.drive_sound _ _ h

theorem resume {pause i k} (h : drive s js pause i = some (.paused k)) :
    drive s js nonstop i = drive s js nonstop k := Configured.resume _ _ h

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
    exact ⟨ps, by unfold drive; rw [driveWith.eq_1]; unfold search at hn; simp [nonstop, hn]⟩
  | succ m ih =>
    intro k eq
    unfold drive; rw [driveWith.eq_1]
    cases e : batch (stream (localsOf s)) s (2^k) js with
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
