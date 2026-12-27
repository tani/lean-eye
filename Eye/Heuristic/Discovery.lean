module
public import Eye.Config.Validation
public meta import Eye.Config.Validation
public import Lean
public meta import Lean

public meta section

/-!
Suggest algebraic laws from the signatures of calls visible in a goal and
in the right sides of their defining equations. The output is syntax only.
Each suggested proposition must be proved before it may be used.
-/

open Lean Lean.Meta

namespace Eye
namespace Discovery

private structure Op where
  fn : Expr
  carrier : Expr
  arity : Nat

/-- Retain homogeneous unary and binary operations. Resolve the fixed parameters
from the occurrence, including universe and implicit type arguments. -/
private def operation? (e : Expr) : MetaM (Option Op) := do
  let .const n _ := e.getAppFn | return none
  let .defnInfo info ← getConstInfo n | return none
  let arity := info.type.getForallArity
  if arity != e.getAppNumArgs || info.safety != .safe then return none
  for k in [2, 1] do
    if arity < k then continue
    let fn := mkAppN e.getAppFn (e.getAppArgs.extract 0 (arity - k))
    if fn.hasLooseBVars || fn.hasMVar then continue
    let some op ← forallTelescope (← inferType fn) fun xs ty => do
      if xs.size != k || ty.hasLooseBVars || ty.hasMVar || xs.any (ty.containsFVar ·.fvarId!) then
        return none
      let .const c _ := ty.getAppFn | return none
      let .inductInfo _ ← getConstInfo c | return none
      if ← isProp ty then return none
      for x in xs do
        unless ← isDefEq (← inferType x) ty do return none
      return some (Op.mk fn ty k)
      | continue
    return some op
  return none

private def collect (e : Expr) (ops : Array Op) : MetaM (Array Op) := do
  let pairs ← IO.mkRef ops
  e.forEach fun t => do
    if t.isApp then
      if let some op ← operation? t then
        pairs.modify fun ps => if ps.any (·.fn == op.fn) then ps else ps.push op
  pairs.get

/-- A single hop along definitions suffices to find a hidden binary operation
in a recursive equation for a unary function. Fresh pattern metavariables
are confined to this call and never occur in a returned operation. -/
private def dependencies (op : Op) (ops : Array Op) : MetaM (Array Op) := do
  let .const n lvls := op.fn.getAppFn | return ops
  let some eqns ← getEqnsFor? n | return ops
  let mut result := ops
  for eqn in eqns do
    let info ← getConstInfo eqn
    if info.numLevelParams != lvls.length then continue
    let type ← instantiateTypeLevelParams info.toConstantVal lvls
    result ← withoutModifyingState do
      let (_, _, body) ← forallMetaTelescope type
      let some (_, lhs, rhs) := body.eq? | return result
      unless lhs.isAppOf n && lhs.getAppNumArgs == op.fn.getAppNumArgs + op.arity do
        return result
      let pre := mkAppN lhs.getAppFn (lhs.getAppArgs.extract 0 op.fn.getAppNumArgs)
      unless ← isDefEq pre op.fn do return result
      collect (← instantiateMVars rhs) result
  return result

private def constants (carrier : Expr) : MetaM (Array Expr) := do
  let .const c lvls := carrier.getAppFn | return #[]
  let .inductInfo info ← getConstInfo c | return #[]
  let mut result := #[]
  for ctor in info.ctors do
    let .ctorInfo ct ← getConstInfo ctor | continue
    if ct.numFields != 0 then continue
    let v := mkAppN (mkConst ctor lvls) (carrier.getAppArgs.extract 0 info.numParams)
    if ← isDefEq (← inferType v) carrier then result := result.push v
  return result

private def laws (cfg : LawsSettings) (op : Op) (ops : Array Op) : MetaM (Array Expr) :=
  withLocalDeclD `x op.carrier fun x =>
  withLocalDeclD `y op.carrier fun y =>
  withLocalDeclD `z op.carrier fun z => do
    let mut out := #[]
    let f := mkApp2 op.fn
    for k in ← constants op.carrier do
      if cfg.discovery_rightIdentity then out := out.push (← mkForallFVars #[x] (← mkEq (f x k) x))
      if cfg.discovery_leftIdentity then out := out.push (← mkForallFVars #[x] (← mkEq (f k x) x))
    if cfg.discovery_associativity then out := out.push (← mkForallFVars #[x, y, z] (← mkEq (f (f x y) z) (f x (f y z))))
    for u in ops do
      if u.arity != 1 || !(← isDefEq u.carrier op.carrier) then continue
      let g := mkApp u.fn
      if cfg.discovery_antiHom then out := out.push (← mkForallFVars #[x, y] (← mkEq (g (f x y)) (f (g y) (g x))))
      if cfg.discovery_hom then out := out.push (← mkForallFVars #[x, y] (← mkEq (g (f x y)) (f (g x) (g y))))
    return out

end Discovery

/-- Generate conjectures, never assumptions. Generalize exactly the outer
binders that the generated statement depends on. -/
def conjecturesWith (cfg : LawsSettings) (target : Expr) : MetaM (Array Expr) :=
  forallTelescope target fun binders body => do
    let seeds ← Discovery.collect body #[]
    let mut ops := seeds
    let mut start := 0
    for _ in [:cfg.discovery_depth] do
      let layer := ops.extract start ops.size
      start := ops.size
      for op in layer do
        ops ← Discovery.dependencies op ops
      if start == ops.size then break
    let mut out := #[]
    for op in ops do
      if op.arity != 2 then continue
      for law in ← Discovery.laws cfg op ops do
        let stmt ← mkForallFVars binders law (usedOnly := true)
        unless stmt.hasMVar || stmt.hasLooseBVars || stmt == target || out.contains stmt do
          out := out.push stmt
    return out

def conjectures (target : Expr) : MetaM (Array Expr) := do
  conjecturesWith (← Config.read (← getOptions)).laws target

end Eye
