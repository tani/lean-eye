module
public import Lean

@[expose] public section

/-! The boundary with Lean's own type checker. The search never adds declarations. -/
namespace Eye
open Lean

/-- A fixed checking context. Universe parameters are part of the scope. -/
structure Scope where
  env : Environment
  locals : LocalContext
  levels : Array Name

/-- One obligation with a finite, untrusted stream of priority suggestions. -/
structure Job where
  target : Expr
  hints : List Expr := []

/-- Explicit scope checks before entering the native kernel on a raw expression. -/
def inScope (s : Scope) : Nat → Expr → Bool
  | d, .bvar i => i < d
  | _, .fvar x => match s.locals.find? x with
    | some decl => !decl.isImplementationDetail
    | none => false
  | _, .mvar _ => false
  | _, .sort _ | _, .lit _ => true
  | _, .const n us =>
    n != ``sorryAx && match s.env.toKernelEnv.find? n with
    | some c => !c.isUnsafe && c.numLevelParams == us.length
    | none => false
  | d, .app f a => inScope s d f && inScope s d a
  | d, .lam _ a b _ | d, .forallE _ a b _ => inScope s d a && inScope s (d+1) b
  | d, .letE _ a v b _ => inScope s d a && inScope s d v && inScope s (d+1) b
  | d, .mdata _ b => inScope s d b
  | d, .proj n i a =>
    i < 2 ^ 32 && (s.env.toKernelEnv.find? n).isSome && inScope s d a

def admissible (s : Scope) (target e : Expr) : Bool :=
  !e.hasMVar && !target.hasMVar && inScope s 0 e &&
  (collectLevelParams {} e).params.all s.levels.contains

/-- Proof-theoretic specification independent of the decoder and the search. -/
def Proves (s : Scope) (target e : Expr) : Prop :=
  admissible s target e = true ∧
  ∃ ty, Kernel.check s.env s.locals e = .ok ty ∧ ty.hasMVar = false ∧
    Kernel.isDefEq s.env s.locals ty target = .ok true

def Derivable (s : Scope) (target : Expr) : Prop := ∃ e, Proves s target e

/-- A check against the original context, even for a candidate built using cuts. -/
def accepts (s : Scope) (target e : Expr) : Bool :=
  admissible s target e &&
  match Kernel.check s.env s.locals e with
  | .ok ty => !ty.hasMVar && (if let .ok b := Kernel.isDefEq s.env s.locals ty target then b else false)
  | .error _ => false

theorem accepts_iff (s : Scope) (t e : Expr) :
    accepts s t e = true ↔ Proves s t e := by
  unfold accepts Proves
  cases h : Kernel.check s.env s.locals e with
  | error => simp
  | ok ty =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', Except.ok.injEq, exists_eq_left']
    cases Kernel.isDefEq s.env s.locals ty t <;> simp

end Eye
