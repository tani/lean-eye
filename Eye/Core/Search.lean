module
public import Eye.Core.Schedule
public import Eye.Core.Preflight

@[expose] public section

namespace Eye
open Lean

/-- Small codes for local variables and their pairwise applications. These
speed up open goals without altering the codes of general expressions. -/
def localCandidate (xs : Array Expr) (n : Nat) : Option Expr := do
  let x ← xs[n % xs.size]?
  match n / xs.size with
  | 0 => return x
  | k+1 => return .app (← xs[k]?) x

def localsOf (s : Scope) : Array Expr :=
  s.locals.foldl (fun xs h =>
    if h.isImplementationDetail then xs else xs.push h.toExpr) #[]

/-- The complete stream is independent of all hints. -/
def stream (xs : Array Expr) (n : Nat) : Option Expr :=
  if n % 2 = 0 then localCandidate xs (n / 2) else decodeCandidate (n / 2)

theorem stream_coverage (xs : Array Expr) {s : Scope} {t e : Expr} (hp : Proves s t e) :
    stream xs (2 * encodeExpr e + 1) = some e := by
  simp [stream, decodeCandidate_encodeExpr hp,
    show (2 * encodeExpr e + 1) / 2 = encodeExpr e by omega]

/-- This exact function is used by the tactic on both required lemmas and goal. -/
def search (s : Scope) (jobs : List Job) (fuel : Nat) : Option (List Expr) :=
  batch (stream (localsOf s)) s fuel jobs

theorem sound {s : Scope} {jobs : List Job} {fuel : Nat} {answers : List Expr}
    (h : search s jobs fuel = some answers) : Certificates s jobs answers :=
  batch_sound h

/-- A bound in terms of *any* admissible witness, independent of the quality
or number of proposals. This bound is deliberately not a complexity estimate. -/
theorem witness_bound {s : Scope} {j : Job} {e : Expr} (hp : Proves s j.target e)
    {fuel : Nat} (h : 2 * encodeExpr e + 1 < fuel) :
    ∃ q, search s [j] fuel = some [q] := by
  obtain ⟨q, hq⟩ := scan_hit (j := j) (k := fuel) (stream_coverage (localsOf s) hp)
    hp (Nat.zero_le _) (by omega)
  exact ⟨q, by simp [search, batch, hq]⟩

/-- No decoder, scheduler or fairness hypotheses remain. -/
theorem complete (s : Scope) (jobs : List Job)
    (h : ∀ j ∈ jobs, Derivable s j.target) :
    ∃ k answers, ∀ n ≥ k, search s jobs n = some answers :=
  batch_complete_of_coverage (fun _ _ hp => ⟨_, stream_coverage _ hp⟩) jobs h

/-- All and only jointly provable obligations are eventually accepted. -/
theorem search_iff (s : Scope) (jobs : List Job) :
    (∃ n answers, search s jobs n = some answers) ↔
      ∀ j ∈ jobs, Derivable s j.target := by
  constructor
  · rintro ⟨_, _, yes⟩
    exact (sound yes).derivable
  · intro all
    obtain ⟨k, ps, h⟩ := complete s jobs all
    exact ⟨k, ps, h k (Nat.le_refl k)⟩

/-- Success of a single tactic invocation at the level of expressions. -/
theorem single_iff (s : Scope) (t : Expr) (advice : List Expr) :
    (∃ n p, search s [⟨t, advice⟩] n = some [p]) ↔ Derivable s t := by
  constructor
  · rintro ⟨_, _, yes⟩
    have h := (sound yes).derivable (Job.mk t advice) (List.mem_cons_self ..)
    exact h
  · rintro ⟨p, hp⟩
    exact ⟨_, witness_bound (j := ⟨t, advice⟩) hp (Nat.lt_succ_self _)⟩

/-- The unbounded front end tests budgets 1, 2, 4, ... . -/
theorem doubling_complete (s : Scope) (jobs : List Job)
    (h : ∀ j ∈ jobs, Derivable s j.target) :
    ∃ k answers, search s jobs (2 ^ k) = some answers := by
  obtain ⟨k, ps, hk⟩ := complete s jobs h
  exact ⟨k, ps, hk _ (Nat.le_of_lt (Nat.lt_two_pow_self (n := k)))⟩

end Eye

namespace Eye
open Lean

structure EnumerationConfig where
  localWeight : Nat := 1
  exprWeight : Nat := 1
  deriving Inhabited, Repr

namespace EnumerationConfig
def period (c : EnumerationConfig) := c.localWeight + c.exprWeight

def decode (c : EnumerationConfig) (xs : Array Expr) (i : Nat) : Option Expr :=
  if c.period == 0 then none else
  let offset := i % c.period
  let cycle := i / c.period
  if offset < c.localWeight then localCandidate xs (cycle * c.localWeight + offset)
  else decodeCandidate (cycle * c.exprWeight + (offset - c.localWeight))

def position (c : EnumerationConfig) (n : Nat) :=
  c.period * (n / c.exprWeight) + (c.localWeight + n % c.exprWeight)

theorem coverage (c : EnumerationConfig) (he : 0 < c.exprWeight)
    (xs : Array Expr) {s : Scope} {t e : Expr} (hp : Proves s t e) :
    c.decode xs (c.position (encodeExpr e)) = some e := by
  let n := encodeExpr e
  have h := Nat.mod_lt n he
  have lt : c.localWeight + n % c.exprWeight < c.period := by unfold period; omega
  have pos : 0 < c.period := by omega
  unfold decode position
  rw [Nat.add_comm (c.period * _), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt lt, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt lt]
  simp [show c.period ≠ 0 by omega, Nat.mul_comm (n / c.exprWeight),
    Nat.div_add_mod, decodeCandidate_encodeExpr hp, n] <;> omega

theorem default_decode (xs : Array Expr) (i : Nat) :
    ({} : EnumerationConfig).decode xs i = stream xs i := by
  simp [decode, period, stream]
  split <;> congr 1 <;> omega
end EnumerationConfig

def searchWith (c : EnumerationConfig) (s : Scope) (jobs : List Job) (fuel : Nat) :=
  batch (c.decode (localsOf s)) s fuel jobs

theorem witness_bound_config (c : EnumerationConfig) (he : 0 < c.exprWeight)
    {s : Scope} {j : Job} {e : Expr} (hp : Proves s j.target e)
    {fuel : Nat} (h : c.position (encodeExpr e) < fuel) :
    ∃ q, searchWith c s [j] fuel = some [q] := by
  obtain ⟨q, hq⟩ := scan_hit (j := j) (k := fuel) (c.coverage he (localsOf s) hp)
    hp (Nat.zero_le _) (by omega)
  exact ⟨q, by simp [searchWith, batch, hq]⟩

end Eye
