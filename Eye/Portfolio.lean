module
public import Eye.Driver
public import Eye.Reflect
public import Eye.Conjectures
public meta import Eye.Driver
public meta import Eye.Reflect
public meta import Eye.Conjectures

public meta section

namespace Eye
open Lean Meta Elab Tactic

initialize registerTraceClass `Eye

/-- Known proofs are kept in the original local context. -/
structure Fact where
  statement : Expr
  proof : Expr

def captureScope (targets : Array Expr) : TacticM Scope := do
  let lctx ← instantiateLCtxMVars (← getLCtx)
  let u := lctx.foldl (fun a d =>
    let a := collectLevelParams a d.type
    match d.value? with
    | some v => collectLevelParams a v
    | none => a) (targets.foldl collectLevelParams {})
  return ⟨← getEnv, lctx, u.params ++ (← Term.getLevelNames).toArray⟩

register_option eye.split : Bool := {
  defValue := true
  descr := "Try additional case splits and simplify hypotheses in each branch"
}

namespace Portfolio

/-- Keep successful equation lemmas in the environment. Undo failed attempts,
including their local metavariables. Never swallow cancellation. -/
private def attempt (x : TacticM (Option Expr)) : TacticM (Option Expr) := do
  let saved ← Tactic.saveState
  try
    if let some p ← withoutRecover x then
      let p ← instantiateMVars p
      if !p.hasMVar && !p.hasSorry then return some p
  catch ex =>
    if ex.isInterrupt || ex.isMaxHeartbeat then throw ex
  saved.restore
  return none

private def byTactic? (t : Expr) (stx : Syntax) : TacticM (Option Expr) :=
  attempt do
    let g ← mkFreshExprSyntheticOpaqueMVar t
    unless (← evalTacticAt stx g.mvarId!).isEmpty do return none
    return some g

/-- Select transparent function equations, using the statement and the types
of established cuts. Dependence on names of benchmark theorems is avoided. -/
private def definitions (t : Expr) (facts : List Fact) : MetaM (Array Ident) := do
  let env ← getEnv
  let mut ns := #[]
  -- Follow at most two additional layers of user definitions. This reaches
  -- e.g. union and intersection beneath a defined relation.
  let mut frontier := t :: facts.map (·.statement)
  for _ in [:3] do
    let layer := frontier
    frontier := []
    for e in layer do
      for n in e.getUsedConstants do
        if ns.size >= 12 || ns.contains n || n.isInternal then continue
        if isMatcherCore env n || isAuxRecursor env n || isNoConfusion env n then continue
        let some (.defnInfo d) := env.find? n true | continue
        if d.safety != .safe || d.type.getForallArity == 0 then continue
        let userDef := match env.getModuleIdxFor? n with
          | none => true
          | some i =>
            let root := env.header.moduleNames[i.toNat]!.getRoot
            ![`Lean, `Std, `Init].contains root
        if userDef then
          ns := ns.push n
          unless isRecCore env n do frontier := d.value :: frontier
        else if d.value.getUsedConstants.any (fun c => match env.find? c true with
            | some (.recInfo _) => true
            | _ => false) then
          ns := ns.push n
  return ns.map mkCIdent

private def induction? (t : Expr) (finish : Syntax) (casesOnly := false) : TacticM (Option Expr) :=
  attempt do
    let root ← mkFreshExprSyntheticOpaqueMVar t
    let (_, g) ← root.mvarId!.intros
    g.withContext do
      let body ← g.getType
      for h in ← getLCtx do
        if h.isImplementationDetail then continue
        let proof ← isProp h.type
        if proof then
          -- Equality elimination can refine other hypotheses even when the
          -- equality proof does not occur in the goal.
          unless casesOnly && (h.type.isAppOf ``HEq || h.type.isAppOf ``Eq) do continue
        else if !body.containsFVar h.fvarId then
          continue
        let .const n _ := (← whnf h.type).getAppFn | continue
        let some (.inductInfo _) := (← getEnv).find? n true | continue
        let result ← attempt do
          let goals ← if casesOnly then
              pure ((← g.cases h.fvarId).map (·.mvarId))
            else
              pure ((← g.induction h.fvarId (mkRecName n) #[]).map (·.mvarId))
          for goal in goals do
            unless (← evalTacticAt finish goal).isEmpty do return none
          return some root
        if result.isSome then return result
      return none

/-- Heuristics can only propose expressions. They have no authority to
declare success. The returned term is rechecked after discharging all cuts. -/
private def propose (t : Expr) (defs : Array Ident) (cheap : Bool) : TacticM (Option Expr) := do
  if let some p ← byTactic? t (← `(tactic| first | assumption | rfl)) then return some p
  if let some p ← attempt (reflect? t) then return some p
  let args ← defs.mapM fun i => `(Parser.Tactic.simpLemma| $i:ident)
  let reduce ← `(tactic| simp [*, $args,*])
  if let some p ← byTactic? t reduce then return some p
  if !cheap then
    let ext ← `(tactic| simp [*, funext_iff, $args,*] <;> first | eye_prop | grind (gen := 4))
    if let some p ← byTactic? t ext then return some p
    if let some p ← byTactic? t (← `(tactic| ac_rfl)) then return some p
    if let some p ← byTactic? t (← `(tactic| solve_by_elim (config := { maxDepth := 4 }))) then
      return some p
  if let some p ← induction? t reduce then return some p
  if cheap then return none
  if let some p ← byTactic? t (← `(tactic| omega)) then return some p
  let symbols := t.getUsedConstants
  if symbols.contains ``Classical.epsilon then
    if let some p ← byTactic? t (← `(tactic| (intro h; apply (h _).mp; apply Classical.epsilon_spec; exact ⟨_, (h _).mpr rfl⟩))) then return some p
    let choice ← `(tactic| (intros; solve_by_elim (config := { maxDepth := 8 })
      [Classical.epsilon_spec, Iff.mp, Iff.mpr, Exists.intro, Eq.refl]))
    if let some p ← byTactic? t choice then return some p
  if symbols.contains ``Nat then
    -- Normalize by constructor equations. The remaining equality can often
    -- be closed modulo associativity and commutativity.
    let arith ← `(tactic| simp only [*, Nat.add_succ, Nat.add_zero,
      Nat.mul_zero, Nat.mul_one, Nat.mul_succ, Nat.pow_zero, Nat.pow_succ] <;> ac_rfl)
    if let some p ← byTactic? t arith then return some p
    if let some p ← induction? t arith then return some p
    -- Keep numeral factors opaque when a product rewrite was too eager.
    if symbols.contains ``HPow.hPow then
      let exp ← `(tactic| simp only [*, Nat.add_succ, Nat.add_zero, Nat.mul_one,
        Nat.pow_zero, Nat.pow_succ] <;> ac_rfl)
      if let some p ← induction? t exp then return some p
  if let some p ← byTactic? t (← `(tactic| grind (gen := 4))) then return some p
  if eye.split.get (← getOptions) then
    let finish ← `(tactic| (try simp_all) <;> first | rfl | assumption | omega | grind (gen := 4))
    if let some p ← byTactic? t finish then return some p
    if let some p ← induction? t finish true then return some p
    if let some p ← induction? t finish then return some p
    let parts ← `(tactic| constructor <;> intros <;> (try simp_all) <;> grind (gen := 4))
    if let some p ← byTactic? t parts then return some p
  return none

private def underFacts (facts : List Fact) (xs : Array Expr)
    (k : Array Expr → TacticM (Option Expr)) : TacticM (Option Expr) :=
  match facts with
  | [] => k xs
  | f :: fs => do
    withLocalDeclD (← mkFreshUserName `cut) f.statement fun x =>
      underFacts fs (xs.push x) k

/-- Replace temporary local proofs by their already checked terms. The
kernel checks the result in the *original* scope. -/
def tryProof (target : Expr) (facts : List Fact) (cheap := false) :
    TacticM (Option Expr) := do
  let defs ← definitions target facts
  let some p ← underFacts facts #[] (fun xs => do
    let some p ← propose target defs cheap | return none
    return some (p.replaceFVars xs (facts.toArray.map (·.proof)))) | return none
  let s ← captureScope #[target]
  if accepts s target p then return some p
  trace[Eye] "rejected proposal for {target}"
  return none

/-- Try required statements in any order. Keep a certificate only when
the statement has been proved in the original scope. -/
def saturate (statements : Array Expr) (init : List Fact) (cheap := false) :
    TacticM (List Fact) := do
  let mut facts := init
  for _ in [:statements.size] do
    let mut progress := false
    for t in statements do
      if facts.any (·.statement == t) then continue
      if let some p ← tryProof t facts cheap then
        trace[Eye] "proved {t}"
        facts := facts ++ [⟨t, p⟩]
        progress := true
    if !progress || cheap then break
  return facts

/-- Automatic laws are optional. Input obligations are always retained. -/
def prepare (target : Expr) (claims : Array Expr) (supplied : List Fact) (discover : Bool) :
    TacticM (Expr → List Expr) := do
  let mut facts ← saturate claims supplied
  let mut goal ← tryProof target facts
  if discover && (goal.isNone || claims.any fun c => !facts.any (·.statement == c)) then
    let mut guesses := #[]
    for e in #[target] ++ claims do
      for law in ← conjectures e do
        if guesses.size < 12 && !guesses.contains law then guesses := guesses.push law
    facts ← saturate guesses facts true
    facts ← saturate claims facts
    if goal.isNone then goal ← tryProof target facts
  return fun t =>
    if t == target && goal.isSome then goal.toList
    else ((facts.find? (·.statement == t)).map (·.proof)).toList

end Portfolio
end Eye
