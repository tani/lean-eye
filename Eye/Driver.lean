module
public import Eye.Deepening

@[expose] public section

namespace Eye
open Lean

/-- Only the suggestions are allowed to depend on heuristic preparation. -/
def plan (target : Expr) (claims : List Expr) (hints : Expr → List Expr) : List Job :=
  (target :: claims).map fun t => ⟨t, hints t⟩

/-- The same block as in the tactic loop. This uses up to four consecutive
doubling stages, then yields the next stage index to the elaborator. -/
def block (s : Scope) (js : List Job) (i : Nat) : Option Result :=
  drive s js (fun n => decide (i + 4 ≤ n)) i

/-- Executable blocks always finish by the boundary in the mathematical model. -/
theorem block_total (s : Scope) (js : List Job) (i : Nat) :
    (∃ ps, block s js i = some (.solved ps)) ∨
    block s js i = some (.paused (i+4)) := by
  let pause := fun n => decide (i+4 ≤ n)
  suffices aux : ∀ m k, k + m = i + 4 →
      (∃ ps, drive s js pause k = some (.solved ps)) ∨
      drive s js pause k = some (.paused (i+4)) from aux 4 i rfl
  intro m
  induction m with
  | zero =>
    intro k eq
    have : k = i+4 := by omega
    subst k
    right
    rw [drive.eq_1]
    simp [pause]
  | succ m ih =>
    intro k eq
    have hp : pause k = false := by simp [pause]; omega
    rw [drive.eq_1, ite_eq_right (by simp [hp])]
    cases h : search s js (2 ^ k) with
    | none => exact ih (k+1) (by omega)
    | some ps => exact .inl ⟨ps, rfl⟩

/-- Finite execution trace of the actual interruptible loop, with no interrupt. -/
inductive Returns (s : Scope) (js : List Job) : Nat → List Expr → Prop where
  | done {i ps} : block s js i = some (.solved ps) → Returns s js i ps
  | more {i k ps} : block s js i = some (.paused k) → Returns s js k ps → Returns s js i ps

theorem returns_sound {s js i ps} (h : Returns s js i ps) : Certificates s js ps := by
  induction h with
  | done h => exact drive_sound h
  | more _ _ ih => exact ih

theorem returns_complete (s : Scope) (js : List Job)
    (h : ∀ j ∈ js, Derivable s j.target) : ∃ ps, Returns s js 0 ps := by
  obtain ⟨threshold, ps, stable⟩ := complete s js h
  suffices aux : ∀ m i, threshold ≤ i + m → ∃ qs, Returns s js i qs from
    aux threshold 0 (by omega)
  intro m
  induction m with
  | zero =>
    intro i hi
    refine ⟨ps, .done ?_⟩
    unfold block
    rw [drive.eq_1]
    have ge : threshold ≤ 2 ^ i := by have := Nat.lt_two_pow_self (n := i); omega
    simp [stable _ ge]
  | succ m ih =>
    intro i hi
    rcases block_total s js i with ⟨qs, yes⟩ | pause
    · exact ⟨qs, .done yes⟩
    · obtain ⟨qs, rest⟩ := ih (i+4) (by omega)
      exact ⟨qs, .more pause rest⟩

/-- The front end may propose *any* terms. Success requires and suffices for
independent derivability of the goal and every claim in the original scope. -/
theorem eye_iff (s : Scope) (target : Expr) (claims : List Expr)
    (hints : Expr → List Expr) :
    (∃ ps, Returns s (plan target claims hints) 0 ps) ↔
    Derivable s target ∧ ∀ c ∈ claims, Derivable s c := by
  have eq : (∀ j ∈ plan target claims hints, Derivable s j.target) ↔
      Derivable s target ∧ ∀ c ∈ claims, Derivable s c := by
    simp [plan]
  rw [← eq]
  exact ⟨fun ⟨_, h⟩ => (returns_sound h).derivable, returns_complete s _⟩

end Eye
