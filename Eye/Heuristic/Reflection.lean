module
public import Eye.Stats
public meta import Eye.Stats
public import Lean
public import Eye.Logic.Propositional
public meta import Lean
public meta import Eye.Logic.Propositional

public meta section

/-!
Connect the verified Boolean procedure to Lean goals. The reifier is a
metaprogram. Each answer is checked using ordinary definitional equality
against the target, including its atoms and hypotheses.
-/
namespace Eye
open Lean Meta Elab Tactic PropSearch

deriving instance Lean.ToExpr for Formula

private structure ReifyState where
  atoms : Array Expr := #[]
  cost : Nat := 0

private abbrev ReifyM := StateT ReifyState (OptionT MetaM)

/-- Count the duplicated continuation of an equivalence against the cap.
The caps constrain only the tactic, not the Boolean decision theorem. -/
private partial def reify (cfg : LimitsSettings) (e : Expr) (weight : Nat := 1) : ReifyM Formula := do
  let s ← get
  guard (s.cost + weight ≤ cfg.reflection_cost)
  set {s with cost := s.cost + weight}
  let t := e.consumeMData
  if t.isConstOf ``True then return .top
  if t.isConstOf ``False then return .bot
  if t.isAppOfArity ``Ne 3 then
    if let some ne ← unfoldDefinition? t then return ← reify cfg ne weight
  if t.isAppOfArity ``Not 1 then return .neg (← reify cfg t.appArg! weight)
  if t.isAppOfArity ``And 2 then
    return .conj (← reify cfg t.appFn!.appArg! weight) (← reify cfg t.appArg! weight)
  if t.isAppOfArity ``Or 2 then
    return .disj (← reify cfg t.appFn!.appArg! weight) (← reify cfg t.appArg! weight)
  if t.isAppOfArity ``Iff 2 then
    return .iff (← reify cfg t.appFn!.appArg! weight) (← reify cfg t.appArg! (2 * weight))
  if let .forallE _ p q _ := t then
    if !q.hasLooseBVars && (← isProp p) then
      return .impl (← reify cfg p weight) (← reify cfg q weight)
  -- Predicate applications, equalities and dependent products are opaque atoms.
  if let some i := s.atoms.idxOf? t then return .atom i
  guard (s.atoms.size < cfg.reflection_atoms)
  modify fun st => {st with atoms := st.atoms.push t}
  return .atom s.atoms.size

private def valuation (atoms : List Prop) (i : Nat) : Prop :=
  atoms.getD i False

private def prove? (cfg : LimitsSettings) (target : Expr) (premises : Array Expr) (arguments : Array Expr) :
    MetaM (Option Expr) := do
  let sequent ← premises.foldrM (fun p q => mkArrow p q) target
  let some (f, s) ← ((reify cfg sequent).run {}).run | return none
  unless decideValid f do return none
  let values ← mkListLit (mkSort .zero) s.atoms.toList
  let v := mkApp (mkConst ``valuation) values
  -- The kernel reduces `decideValid f` when checking this reflexivity proof.
  let rflProof ← mkEqRefl (mkConst ``Bool.true)
  let proof := mkApp3 (mkConst ``PropSearch.sound) (toExpr f) rflProof v
  let answer := mkAppN proof arguments
  check answer
  unless ← isDefEq (← inferType answer) target do return none
  return some answer

/-- Try the propositional skeleton of the goal and available hypotheses.
A syntactically new proposition becomes an independent atom. -/
def reflectWith (cfg : LimitsSettings) (target : Expr) : MetaM (Option Expr) := do
  let target ← instantiateMVars target
  if target.hasMVar || !(← isProp target) then return none
  let mut premises := #[]
  let mut arguments := #[]
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if !ty.hasMVar && (← isProp ty) then
      premises := premises.push ty
      arguments := arguments.push decl.toExpr
  if cfg.reflection_hypotheses && !premises.isEmpty then
    if let some answer ← prove? cfg target premises arguments then return some answer
  prove? cfg target #[] #[]

def reflect? (target : Expr) : MetaM (Option Expr) := do
  let cfg ← Config.read (← getOptions)
  if !cfg.methods.reflection then return none
  reflectWith cfg.limits target

/-- Close a goal by verified classical propositional reflection alone. -/
elab "eye_prop" : tactic => withMainContext do
  let some proof ← reflect? (← getMainTarget)
    | throwError "eye_prop could not close this goal within the propositional bounds"
  closeMainGoal `eye_prop proof

end Eye
