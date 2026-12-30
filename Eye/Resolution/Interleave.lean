module
public import Eye.Core.Driver

@[expose] public section
namespace Eye.Configured
open Lean

/-- Between blocks the elaborator may change every priority stream. Only
`Job.target` and the order of the obligations must stay fixed. -/
inductive Interleaved (d : Decoder) (w : Nat → Nat) (width : Nat) (s : Scope)
    (jobs : Nat → List Job) : Nat → List Expr → Prop where
  | done {i ps} : block d w width s (jobs i) i = some (.solved ps) →
      Interleaved d w width s jobs i ps
  | more {i k ps} : block d w width s (jobs i) i = some (.paused k) →
      Interleaved d w width s jobs k ps → Interleaved d w width s jobs i ps

variable {d : Decoder} {w : Nat → Nat} {width : Nat} {s : Scope} {jobs : Nat → List Job}

/-- A common threshold, not a common list of proofs: a new hint may win. -/
theorem uniform_threshold (coverage : ∀ t e, Proves s t e → ∃ i, d i = some e)
    (ts : List Expr) (h : ∀ t ∈ ts, Derivable s t) :
    ∃ k, ∀ n ≥ k, ∀ js : List Job, js.map Job.target = ts → ∃ ps, batch d s n js = some ps := by
  induction ts with
  | nil =>
    refine ⟨0, fun n _ js hj => ?_⟩
    simp at hj
    exact ⟨[], by simp [hj, batch]⟩
  | cons t ts ih =>
    obtain ⟨k, tail⟩ := ih (fun u hu => h u (List.mem_cons_of_mem t hu))
    obtain ⟨e, hp⟩ := h t (by simp)
    obtain ⟨i, hi⟩ := coverage t e hp
    refine ⟨max (i + 1) k, ?_⟩
    intro n hn js hj
    cases js with
    | nil => simp at hj
    | cons j js =>
      simp only [List.map_cons, List.cons.injEq] at hj
      obtain ⟨ps, hps⟩ := tail n (by omega) js hj.2
      have hp' : Proves s j.target e := hj.1.symm ▸ hp
      obtain ⟨p, found⟩ := scan_hit (j := j) (k := n) hi hp' (Nat.zero_le i) (by omega)
      exact ⟨p :: ps, by simp [batch, found, hps]⟩

/-- Applies to the interruptible loop even if a heuristic adds bad hints
or never finds a proof. It does not assert termination of any MetaM call. -/
theorem interleaved_iff (positive : 0 < width) (grows : ∀ k, ∃ n, ∀ i ≥ n, k ≤ w i)
    (coverage : ∀ t e, Proves s t e → ∃ i, d i = some e)
    (ts : List Expr) (fixed : ∀ i, (jobs i).map Job.target = ts) :
    (∃ ps, Interleaved d w width s jobs 0 ps) ↔ ∀ t ∈ ts, Derivable s t := by
  constructor
  · suffices ∀ i ps, Interleaved d w width s jobs i ps → ∀ t ∈ ts, Derivable s t from
      fun ⟨ps, h⟩ => this 0 ps h
    intro i ps h
    induction h with
    | @done i ps done =>
      intro t ht
      rw [← fixed i, List.mem_map] at ht
      obtain ⟨j, hj, rfl⟩ := ht
      exact (drive_sound d w done).derivable j hj
    | more _ _ ih => exact ih
  · intro h
    obtain ⟨k, hk⟩ := uniform_threshold coverage ts h
    obtain ⟨start, large⟩ := grows k
    suffices ∀ m i, start ≤ i + m → ∃ ps, Interleaved d w width s jobs i ps from
      this start 0 (by omega)
    intro m
    induction m with
    | zero =>
      intro i hi
      obtain ⟨ps, yes⟩ := hk (w i) (large i (by omega)) (jobs i) (fixed i)
      refine ⟨ps, .done ?_⟩
      unfold block
      rw [driveWith.eq_1]
      simp [yes, positive]
    | succ m ih =>
      intro i hi
      rcases block_total d w width s (jobs i) i with ⟨ps, yes⟩ | pause
      · exact ⟨ps, .done yes⟩
      · obtain ⟨ps, rest⟩ := ih (i + width) (by omega)
        exact ⟨ps, .more pause rest⟩

end Eye.Configured
