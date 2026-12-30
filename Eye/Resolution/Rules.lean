module
public import Eye.Resolution.State
public meta import Eye.Resolution.State
public import Eye.Resolution.Equality
public meta import Eye.Resolution.Equality
public import Eye.Heuristic.Induction
public meta import Eye.Heuristic.Induction

public meta section
namespace Eye.Resolution
open Lean Meta Elab Tactic

/-- Preserve *all* unassigned arguments, including instances whose types
are not yet known. The scheduler will choose which argument to solve next. -/
private def resolve (g : MVarId) (term : MetaM Expr) : Rule :=
  .single (do g.apply (← term) { newGoals := .all, allowSynthFailures := true }) true

/-- A universally quantified structure hypothesis also provides each of its
fields as a clause. No projection is available without a proof of the record. -/
private def projections (g : MVarId) (h : Expr) (ty : Expr) : MetaM (Array Rule) := do
  let .const n _ := ty.getForallBody.getAppFn | return #[]
  unless isStructure (← getEnv) n && (← isProp ty) do return #[]
  return (getStructureFields (← getEnv) n).map fun field => resolve g do
    forallTelescope ty fun args _ => do
      mkLambdaFVars args (← mkProjection (mkAppN h args) field)

/-- Sometimes class arguments block matching the result before explicit
arguments are known. Build an additional application from the data in scope,
then resolve it just like any other clause. -/
private def dataRules (g : MVarId) (t : Expr) (names : Array Name) : MetaM (Array Rule) := do
  if names.isEmpty || t.hasMVar then return #[]
  let mut xs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || d.binderInfo.isInstImplicit || d.type.isSort ||
        !t.containsFVar d.fvarId || (← isProp d.type) then continue
    xs := xs.push d.toExpr
  if xs.isEmpty then return #[]
  return names.map fun n => resolve g (mkAppM n xs)

/-- Negative and positive goals use the same Π-introduction and resolution
rules. The list is finite; none of these rules invokes the scheduler. -/
def rules (p : Program) (g : MVarId) (t : Expr) : TacticM (List Rule) := do
  let c := p.cfg
  let mut out : Array Rule := #[]
  let body ← whnf t
  let isProof ← isProp t
  if c.methods.rfl && t.getAppNumArgs ≥ 2 then
    out := out.push (.single (do g.applyRfl; return []) true)
  if (← isClass? t).isSome then out := out.push (.single (do g.inferInstance; return []) true)
  let mut fields := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail || (isProof && d.type.isSort) then continue
    if c.methods.assumption || d.type.isForall then
      out := out.push (resolve g (pure d.toExpr))
    if isProof then fields := fields ++ (← projections g d.toExpr d.type)
  for f in p.facts do
    out := out.push (resolve g (pure f.proof))
    fields := fields ++ (← projections g f.proof f.statement)
  for n in p.names do out := out.push (resolve g (mkConstWithFreshMVarLevels n))
  out := out ++ fields
  let eqs ← equalitySteps c g p.facts p.names
  if t.isAppOf ``Eq then out := out ++ eqs
  for name in c.order.order_skeleton do
    match name with
    | "intro" =>
      if c.skeleton.skeleton_intro && body.isForall then
        out := out.push (.single (do return [(← g.intro1P).2]) false)
    | "constructor" =>
      if c.skeleton.skeleton_constructor && c.methods.constructor then
        let .const n _ := body.getAppFn | continue
        let some (.inductInfo info) := (← getEnv).find? n | continue
        for ctor in info.ctors do
          out := out.push (resolve g (mkConstWithFreshMVarLevels ctor))
    | "cases" =>
      if c.methods.split && c.skeleton.skeleton_cases then
        out := out ++ (← caseSteps c g (some false)).map fun act => Rule.single act false
    | _ => pure ()
  out := out ++ (← dataRules g t p.names)
  if !t.isAppOf ``Eq then out := out ++ eqs
  if c.methods.induction then
    out := out ++ (← inductionSteps c g).map fun act => Rule.single act false
  if c.methods.split && c.skeleton.skeleton_cases && c.order.order_skeleton.contains "cases" then
    out := out ++ (← caseSteps c g (some true)).map fun act => Rule.single act false
  if !c.methods.resolutionOnly && !t.hasMVar then
    out := out.push (.single (do
      let finish ← finishTactic c c.limits.grind_finishGen
      unless (← evalTacticAt finish g).isEmpty do failure
      return []) false)
  return out.toList

end Eye.Resolution
