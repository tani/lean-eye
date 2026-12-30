import Eye

open Lean Meta Elab Tactic Eye

set_option eye.resolution.only true
set_option eye.resolution.nodes 256
set_option eye.simp false
set_option eye.simpAll false
set_option eye.grind false
set_option eye.solveByElim false
set_option eye.enum.localWeight 0
set_option eye.enum.exprWeight 0
set_option eye.discovery false
set_option eye.library false

namespace ResolutionTests

-- Inspect the engine itself, not the portfolio or an inferred trace message.
elab "resolution_metrics" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let cfg ← Config.read (← getOptions)
    let machine ← Resolution.start cfg (← goal.getType)
    let (paused, answer) ← Resolution.advance machine 1
    unless answer.isNone && !paused.done && paused.metrics.nodes == 1 do
      throwError "expected a suspended frontier"
    let (finished, proof) ← Resolution.advance paused (cfg.limits.resolutionNodes - 1)
    let metrics := finished.metrics
    unless metrics.backtracks > 0 do
      throwError "resolution did not backtrack"
    unless metrics.deferred > 0 do
      throwError "resolution did not defer a goal"
    let some proof := proof | throwError "resolution failed"
    goal.assign proof
    replaceMainGoal []

elab "check_cache" : tactic => withMainContext do
  let cfg ← Config.read (← getOptions)
  let (proof, metrics) ← Resolution.search cfg (← getMainTarget)
  unless (metrics.hits > 0) == cfg.methods.memo do throwError "unexpected cache use"
  let some proof := proof | throwError "cache changed provability"
  closeMainGoal `check_cache proof

set_option eye.memo true in
example (P : Prop) (h : P) : P ∧ P := by check_cache
set_option eye.memo false in
example (P : Prop) (h : P) : P ∧ P := by check_cache

-- Multi-step chaining and a rule with multiple premises.
example (P Q R S : Prop) (p : P) (f : P → Q) (g : Q → R) (h : R → S) : S := by
  eye

example (P Q R : Prop) (p : P) (q : Q) (h : P → Q → R) : R := by
  eye

example (P Q R : Prop) (p : P) (f : P → Q) (g : Q → R) : R := by
  eye [Q]

example (α : Type) (P Q : α → Prop) (a b : α)
    (_pa : P a) (pb : P b) (qb : Q b) : ∃ x, P x ∧ Q x := by
  eye

-- The same problem must actually exercise rollback and postponement.
example (α : Type) (P Q : α → Prop) (a b : α)
    (_pa : P a) (pb : P b) (qb : Q b) : ∃ x, P x ∧ Q x := by
  resolution_metrics

example (α β : Type) (f : α → β) (P : α → Prop) (Q : β → Prop)
    (a : α) (ha : P a) (h : ∀ x, P x → Q (f x)) : ∃ y, Q y := by
  eye

example (α : Type) (R : α → α → Prop) (a b c : α)
    (hab : R a b) (hbc : R b c) : ∃ x y z, R x y ∧ R y z := by
  eye

example (P Q R : Prop) (_loop : P → P) (f : Q → P) (g : R → Q) (r : R) : P := by
  eye

-- The first clause creates a genuinely infinite branch, not a repeated goal.
example (P : Nat → Prop) (_step : ∀ n, P (n+1) → P n) (p : P 0) : P 0 := by
  eye

example (α : Type) (β : α → Type) (a : α) (b : β a)
    (P : ∀ x, β x → Prop) (h : P a b) : ∃ x, ∃ y : β x, P x y := by
  eye

-- Higher-order argument inference and universe-polymorphic dependent arguments.
universe u v
example {α : Type u} {β : Type v} (a : α) (f : α → β)
    (P : β → Prop) (h : P (f a)) : ∃ g : α → β, P (g a) := by
  eye

private class Transfer (α : Type u) where
  src : α → Prop
  dst : α → Prop
  step : ∀ x, src x → dst x

example {α : Type u} [Transfer α] (x : α) (h : Transfer.src x) : Transfer.dst x := by
  eye [Transfer.step]

private inductive Pick (P Q : Prop) : Prop where
  | first : P → Pick P Q
  | second : Q → Pick P Q

-- The first constructor is applicable but its premise is unprovable.
example (P Q : Prop) (q : Q) : Pick P Q := by
  eye

private inductive Evidence (P Q : Prop) : Prop where
  | left : P → Evidence P Q
  | right : Q → Evidence P Q

example (P Q R : Prop) (h : Evidence P Q) (hp : P → R) (hq : Q → R) : R := by
  eye

private theorem forward (P Q : Prop) (h : P → Q) (p : P) : Q := h p
example (P Q : Prop) (p : P) (h : P → Q) : Q := by
  eye [forward]

example {α : Type u} (a b : α) (h : a = b) : b = a := by
  eye

example (n : Nat) : 0 + n = n := by
  eye

example (α β : Type) (f g : α → β) (h : ∀ x, f x = g x) : f = g := by eye

set_option eye.split false in
example (a b : Prop) (h : a ↔ b) (F : Prop → Prop) (k : F b) : F a := by eye

-- Independent witnesses cannot be identified. In contrast the shared
-- problem has no proof, even with positive caching enabled.
example (α : Type) (P Q : α → Prop) (a b : α) (pa : P a) (qb : Q b) :
    ∃ x y, P x ∧ Q y := by
  fail_if_success have : ∃ x, P x ∧ Q x := by eye
  eye

-- Cycles cannot justify themselves or turn unrelated propositions into facts.
example (P Q : Prop) (_f : P → Q) (_g : Q → P) : True := by
  fail_if_success have : P := by eye
  exact True.intro

-- A hypothesis introduced in one implication branch is not in the other.
example (P Q : Prop) : (P → P) ∧ (Q → Q) := by
  fail_if_success have : (P → P) ∧ (Q → P) := by eye
  eye

-- Backtracking must not leak a failed witness assignment into another branch.
example (α : Type) (P Q : α → Prop) (a b : α)
    (_pa : P a) (pb : P b) (qb : Q b) : (∃ x, P x ∧ Q x) ∧ Q b := by
  eye

-- A small expansion budget fails, while a larger one finds the same proof.
example (P Q R S : Prop) (p : P) (f : P → Q) (g : Q → R) (h : R → S) : S := by
  fail_if_success set_option eye.resolution.nodes 1 in eye
  set_option eye.resolution.nodes 4096 in eye

section
set_option eye.memo false
example (P Q : Prop) (p : P) (h : P → Q) : Q := by eye
example (P Q : Prop) (_f : P → Q) (_g : Q → P) : True := by
  fail_if_success have : P := by eye
  exact True.intro
end
section
set_option eye.memo true
example (P Q : Prop) (p : P) (h : P → Q) : Q := by eye
example (P Q : Prop) (_f : P → Q) (_g : Q → P) : True := by
  fail_if_success have : P := by eye
  exact True.intro
end

-- Eliminating `unused` would silently add two binders and a universe to
-- the definition, even though the proof of the field still typechecks.
section
variable {γ : Type u} {unused : Prod γ γ}
private def paired (P : Prop) (p : P) : PLift (P ∧ P) := ⟨by eye⟩
end
example : ∀ P : Prop, P → PLift (P ∧ P) := @paired

section
variable {γ : Type u} {unused : Prod γ γ}

private class TwoTruths : Prop where
  first : True
  second : True

private instance twoTruths : TwoTruths := by eye

set_option linter.defProp false in
private def pairedProof (P : Prop) (p : P) : P ∧ P := by eye
end

example : TwoTruths := @twoTruths
example : TwoTruths := inferInstance
example : ∀ P : Prop, P → P ∧ P := @pairedProof

section
variable (P : Nat → Prop) (h : ∃ x, P x)
include h
private theorem included_exists : ∃ y, P y ∧ True := by eye
end

section
variable (α : Type) (pair : α × α)
include pair
set_option Elab.async false in
private theorem included_pair : Nonempty α := by eye
end

-- The same kernel boundary used by Eye must reject malformed or escaping terms.
run_meta do
  let scope : Scope := ⟨← getEnv, {}, #[]⟩
  let target := mkConst ``True
  let bad : List Expr := [.bvar 0, .fvar ⟨`escaped⟩, .mvar ⟨`unresolved⟩,
    .app (mkConst ``True.intro) (mkConst ``True.intro)]
  for e in bad do
    if accepts scope target e then throwError "invalid proof accepted"
  unless accepts scope target (mkConst ``True.intro) do
    throwError "valid proof rejected"

-- Disable all preliminary proposals. One local step per pause must still
-- complete a chain unavailable to the first few windows of enumeration.
section
set_option eye.resolution.only false
set_option eye.resolution.nodes 1
set_option eye.order.basic ""
set_option eye.order.enhanced ""
set_option eye.enum.exprWeight 1
set_option eye.deepening.blockSize 1
example (P Q R : Prop) (p : P) (f : P → Q) (g : Q → R) : R := by
  fail_if_success eye_enum (fuel := 8)
  eye!

section
variable {γ : Type u} {unused : γ × γ}

private class DeepTwoTruths : Prop where
  first : True
  second : True

private instance deepTwoTruths : DeepTwoTruths := by eye!

private def pairD (P : Prop) (p : P) : PLift (P ∧ P) := ⟨by eye!⟩
end

example : DeepTwoTruths := @deepTwoTruths
example : DeepTwoTruths := inferInstance
example : ∀ P : Prop, P → PLift (P ∧ P) := @pairD

section
set_option Elab.async false
variable (P Q R : Prop) (p : P)
include p
set_option maxHeartbeats 5000 in
private theorem usesIncluded (f : P → Q) (g : Q → R) : R := by
  fail_if_success eye_enum (fuel := 8)
  eye!
end

section
variable {unused : Prod Nat Nat}

private class DeepNatTwoTruths : Prop where
  first : True
  second : True

private instance deepNatTwoTruths : DeepNatTwoTruths := by eye!
end

example : DeepNatTwoTruths := @deepNatTwoTruths
end

end ResolutionTests
