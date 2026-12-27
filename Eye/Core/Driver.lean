module
public import Eye.Core.Deepening

@[expose] public section

namespace Eye
open Lean

/-- Only the suggestions are allowed to depend on heuristic preparation. -/
def plan (target : Expr) (claims : List Expr) (hints : Expr → List Expr) : List Job :=
  (target :: claims).map fun t => ⟨t, hints t⟩

namespace Configured
variable (d : Decoder) (w : Nat → Nat) (width : Nat)
/-- The same block as in the tactic loop. This uses up to a configurable number of
search stages, then yields the next stage index to the elaborator. -/
def block (s : Scope) (js : List Job) (i : Nat) : Option Result :=
  driveWith d w s js (fun n => decide (i + width ≤ n)) i

/-- Executable blocks always finish by the boundary in the mathematical model. -/
theorem block_total (s : Scope) (js : List Job) (i : Nat) :
    (∃ ps, block d w width s js i = some (.solved ps)) ∨
    block d w width s js i = some (.paused (i+width)) := by
  let pause := fun n => decide (i+width ≤ n)
  suffices aux : ∀ m k, k + m = i + width →
      (∃ ps, driveWith d w s js pause k = some (.solved ps)) ∨
      driveWith d w s js pause k = some (.paused (i+width)) from aux width i rfl
  intro m
  induction m with
  | zero =>
    intro k eq
    have : k = i+width := by omega
    subst k
    right
    rw [driveWith.eq_1]
    simp [pause]
  | succ m ih =>
    intro k eq
    have hp : pause k = false := by simp [pause]; omega
    rw [driveWith.eq_1, ite_eq_right (by simp [hp])]
    cases h : batch d s (w k) js with
    | none => exact ih (k+1) (by omega)
    | some ps => exact .inl ⟨ps, rfl⟩

/-- Finite execution trace of the actual interruptible loop, with no interrupt. -/
inductive Returns (d : Decoder) (w : Nat → Nat) (width : Nat) (s : Scope) (js : List Job) : Nat → List Expr → Prop where
  | done {i ps} : block d w width s js i = some (.solved ps) → Returns d w width s js i ps
  | more {i k ps} : block d w width s js i = some (.paused k) → Returns d w width s js k ps → Returns d w width s js i ps

theorem returns_sound {s js i ps} (h : Returns d w width s js i ps) : Certificates s js ps := by
  induction h with
  | done h => exact drive_sound d w h
  | more _ _ ih => exact ih

theorem returns_complete
    (positive : 0 < width) (grows : ∀ k, ∃ n, ∀ i ≥ n, k ≤ w i) (s : Scope) (js : List Job)
    (coverage : ∀ t e, Proves s t e → ∃ i, d i = some e)
    (h : ∀ j ∈ js, Derivable s j.target) : ∃ ps, Returns d w width s js 0 ps := by
  obtain ⟨threshold, ps, stable⟩ := batch_complete_of_coverage coverage js h
  obtain ⟨start, large⟩ := grows threshold
  suffices aux : ∀ m i, start ≤ i + m → ∃ qs, Returns d w width s js i qs from
    aux start 0 (by omega)
  intro m
  induction m with
  | zero =>
    intro i hi
    refine ⟨ps, .done ?_⟩
    unfold block
    rw [driveWith.eq_1]
    have ge : threshold ≤ w i := large i (by simpa using hi)
    simp [stable _ ge, positive]
  | succ m ih =>
    intro i hi
    rcases block_total d w width s js i with ⟨qs, yes⟩ | pause
    · exact ⟨qs, .done yes⟩
    · obtain ⟨qs, rest⟩ := ih (i+width) (by omega)
      exact ⟨qs, .more pause rest⟩


theorem iff_of_coverage (positive : 0 < width) (grows : ∀ k, ∃ n, ∀ i ≥ n, k ≤ w i)
    (s : Scope) (coverage : ∀ t e, Proves s t e → ∃ i, d i = some e)
    (target : Expr) (claims : List Expr) (hints : Expr → List Expr) :
    (∃ ps, Returns d w width s (plan target claims hints) 0 ps) ↔
    Derivable s target ∧ ∀ c ∈ claims, Derivable s c := by
  have eq : (∀ j ∈ plan target claims hints, Derivable s j.target) ↔
      Derivable s target ∧ ∀ c ∈ claims, Derivable s c := by simp [plan]
  rw [← eq]
  exact ⟨fun ⟨_, h⟩ => (returns_sound d w width h).derivable,
    returns_complete d w width positive grows s _ coverage⟩
end Configured

theorem eye_iff_config (c : EnumerationConfig) (w : DeepeningConfig)
    (he : 0 < c.exprWeight) (hw : w.Valid) (s : Scope) (target : Expr)
    (claims : List Expr) (hints : Expr → List Expr) :
    (∃ ps, Configured.Returns (c.decode (localsOf s)) w.window w.blockSize s
      (plan target claims hints) 0 ps) ↔ Derivable s target ∧ ∀ t ∈ claims, Derivable s t :=
  Configured.iff_of_coverage _ _ _ hw.2.2
    (fun k => ⟨k, fun i hi => Nat.le_trans hi (w.grows hw i)⟩) s
    (fun _ _ h => ⟨_, c.coverage he _ h⟩) target claims hints

theorem bare_iff (c : EnumerationConfig) (w : DeepeningConfig)
    (he : 0 < c.exprWeight) (hw : w.Valid) (s : Scope) (target : Expr) :
    (∃ ps, Configured.Returns (c.decode (localsOf s)) w.window w.blockSize s
      (plan target [] (fun _ => [])) 0 ps) ↔ Derivable s target := by
  simp [eye_iff_config c w he hw]

abbrev block (s : Scope) := Configured.block (stream (localsOf s)) (fun i => 2 ^ i) 4 s
abbrev Returns (s : Scope) := Configured.Returns (stream (localsOf s)) (fun i => 2 ^ i) 4 s

theorem block_total (s : Scope) (js : List Job) (i : Nat) :
    (∃ ps, block s js i = some (.solved ps)) ∨ block s js i = some (.paused (i+4)) :=
  Configured.block_total _ _ _ s js i

theorem returns_sound {s js i ps} (h : Returns s js i ps) : Certificates s js ps :=
  Configured.returns_sound _ _ _ h

theorem returns_complete (s : Scope) (js : List Job)
    (h : ∀ j ∈ js, Derivable s j.target) : ∃ ps, Returns s js 0 ps :=
  Configured.returns_complete _ _ _ (by decide)
    (fun k => ⟨k, fun i hi => Nat.le_trans hi (Nat.le_of_lt (Nat.lt_two_pow_self (n := i)))⟩) s js
    (fun _ _ hp => ⟨_, stream_coverage _ hp⟩) h

/-- The front end may propose *any* terms. Success requires and suffices for
independent derivability of the goal and every claim in the original scope. -/
theorem eye_iff (s : Scope) (target : Expr) (claims : List Expr)
    (hints : Expr → List Expr) :
    (∃ ps, Returns s (plan target claims hints) 0 ps) ↔
    Derivable s target ∧ ∀ c ∈ claims, Derivable s c := by
  have e : ({} : EnumerationConfig).decode (localsOf s) = stream (localsOf s) :=
    funext (EnumerationConfig.default_decode _)
  have f : ({} : DeepeningConfig).window = fun i => 2 ^ i := by
    funext i; simp [DeepeningConfig.window]
  simpa only [e, f, Returns] using
    (eye_iff_config {} {} (by decide) (by unfold DeepeningConfig.Valid; decide) s target claims hints)

end Eye
