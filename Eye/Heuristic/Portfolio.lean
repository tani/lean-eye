module
public import Eye.Heuristic.Induction
public meta import Eye.Heuristic.Induction
public import Eye.Heuristic.Reflection
public meta import Eye.Heuristic.Reflection
public import Eye.Heuristic.Discovery
public meta import Eye.Heuristic.Discovery

public meta section
namespace Eye
open Lean Meta Elab Tactic

namespace Portfolio

/-- Select transparent function equations, using the statement and the types
of established cuts. Dependence on names of benchmark theorems is avoided. -/
private def definitions (c : Config) (t : Expr) (facts : List Fact) : MetaM (Array Ident) := do
  let env ← getEnv
  let mut ns := #[]
  let mut frontier := t :: facts.map (·.statement)
  for _ in [:c.limits.unfold_depth] do
    let layer := frontier
    frontier := []
    for e in layer do
      for n in e.getUsedConstants do
        if ns.size >= c.limits.unfold_limit || ns.contains n || n.isInternal then continue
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

private def specialized (c : Config) (name : String) (t : Expr) : TacticM (Option Expr) := do
  let m := c.methods
  let symbols := t.getUsedConstants
  if name == "choice" && m.choice && symbols.contains ``Classical.epsilon then
    if let some p ← byTactic? t (← `(tactic| (intro h; apply (h _).mp; apply Classical.epsilon_spec; exact ⟨_, (h _).mpr rfl⟩))) then return some p
    unless m.solveByElim do return none
    let choice ← `(tactic| (intros; solve_by_elim (maxDepth := $(numeral c.limits.choice_depth):num)
      [Classical.epsilon_spec, Iff.mp, Iff.mpr, Exists.intro, Eq.refl]))
    if let some p ← byTactic? t choice then return some p
  if name == "nat" && m.natArithmetic && m.simp && m.acRfl && symbols.contains ``Nat then
    -- Normalize by constructor equations. The remaining equality can often
    -- be closed modulo associativity and commutativity.
    let arith ← `(tactic| simp only [*, Nat.add_succ, Nat.add_zero,
      Nat.mul_zero, Nat.mul_one, Nat.mul_succ, Nat.pow_zero, Nat.pow_succ] <;> ac_rfl)
    if let some p ← byTactic? t arith then return some p
    unless m.induction do return none
    if let some p ← induction? t arith then return some p
    -- Keep numeral factors opaque when a product rewrite was too eager.
    if symbols.contains ``HPow.hPow then
      let exp ← `(tactic| simp only [*, Nat.add_succ, Nat.add_zero, Nat.mul_one,
        Nat.pow_zero, Nat.pow_succ] <;> ac_rfl)
      if let some p ← induction? t exp then return some p
  return none

/-- Open just the witnesses introduced by this implication. In particular,
do not split unrelated data (or recursively destruct a list or a number).
Cases preserve dependencies between a witness and its evidence. -/
private def openWitnesses (g : MVarId) (xs : Array Expr) (leaf : Syntax) :
    Nat → TacticM Bool
  | 0 => do return (← evalTacticAt leaf g).isEmpty
  | n+1 => g.withContext do
    for x in xs do
      unless x.isFVar do continue
      let .const name _ := (← whnf (← inferType x)).getAppFn | continue
      unless [``Exists, ``Nonempty, ``And, ``Or, ``Subtype, ``Prod, ``PProd,
          ``Sum, ``PSum, ``Sigma, ``PSigma, ``ULift, ``PLift].contains name do continue
      for b in ← g.cases x.fvarId! do
        let rest := (xs.erase x).map b.subst.apply
        unless ← openWitnesses b.mvarId (rest ++ b.fields) leaf n do return false
      return true
    let goals ← if (← g.getType).isAppOf ``And then g.constructor else pure [g]
    for sub in goals do
      unless (← evalTacticAt leaf sub).isEmpty do return false
    return true

private def witnesses? (c : Config) (t : Expr) : TacticM (Option Expr) :=
  attempt do
    let root ← mkFreshExprSyntheticOpaqueMVar t
    let depth := c.limits.solveByElim_depth
    let hyps ← t.getUsedConstants.foldlM (init := #[]) fun acc name => do
      unless [``Or, ``Sum, ``PSum].contains name do return acc
      let args ← (← getConstInfoInduct name).ctors.toArray.mapM fun ctor =>
        `(Parser.Tactic.SolveByElim.arg| $(mkCIdent ctor):ident)
      return acc ++ args
    -- The solver counts the final empty goal list as one step.
    let leaf ← `(tactic| solve_by_elim (maxDepth := $(numeral (depth+1)):num) +constructor [$hyps,*])
    let goals ← if t.isAppOf ``Iff then root.mvarId!.constructor else pure [root.mvarId!]
    for goal in goals do
      let (xs, g) ← goal.intros
      unless ← openWitnesses g (xs.map mkFVar) leaf depth do return none
    return some root

/-- Parent fields of a proposition-valued class can be instance implicit.
Keep unsynthesized parents as obligations, never as assumptions. -/
private def proveFields (goal : MVarId) (leaf : Syntax) : Nat → TacticM Bool
  | 0 => pure false
  | depth + 1 => goal.withContext do
    let t ← instantiateMVars (← goal.getType)
    let .const name levels := t.getAppFn | return false
    unless isStructure (← getEnv) name && (← isProp t) do return false
    let info ← getConstInfoInduct name
    let [ctor] := info.ctors | return false
    let base := mkAppN (mkConst ctor levels) t.getAppArgs
    let (fields, _, _) ← forallMetaTelescope (← inferType base)
    for field in fields do
      let id := field.mvarId!
      let type ← instantiateMVars (← id.getType)
      unless ← isProp type do return false
      if let some localLaw ← (← getLCtx).findDeclM? fun d => do
          if d.isImplementationDetail || !d.type.isForall then return none
          return if ← isDefEq d.type type then some d.toExpr else none
        then
        id.assign localLaw
        continue
      let (_, g) ← id.intros
      let p ← g.withContext do byTactic? (← g.getType).headBeta leaf
      if let some p := p then g.assign p
      else unless ← proveFields g leaf depth do return false
    goal.assign (mkAppN base fields)
    return true

private def runRule (c : Config) (t : Expr) (args : Array (TSyntax ``Parser.Tactic.simpLemma))
    (name : String) : TacticM (Option Expr) := do
  let m := c.methods
  let gen := numeral c.limits.grind_gen
  match name with
  | "assumption" => if m.assumption then return ← byTactic? t (← `(tactic| assumption))
  | "rfl" => if m.rfl then return ← byTactic? t (← `(tactic| rfl))
  | "reflection" => if m.reflection then return ← attempt (reflectWith c.limits t)
  | "simp" => if m.simp then return ← byTactic? t (← `(tactic| simp [*, $args,*]))
  | "ext" =>
    if m.simp && m.funext then
      let mut tailTac ← `(tactic| fail)
      if m.grind then tailTac ← `(tactic| grind (gen := $gen:num))
      if m.reflection then tailTac ← `(tactic| first | eye_prop | $tailTac:tactic)
      return ← byTactic? t (← `(tactic| simp [*, funext_iff, $args,*] <;> $tailTac:tactic))
  | "acRfl" => if m.acRfl then return ← byTactic? t (← `(tactic| ac_rfl))
  | "elim" =>
    if m.solveByElim then
      if m.split && m.constructor && (t.isForall || t.isAppOf ``Iff) then
        let symbols := t.getUsedConstants
        if [``Nonempty, ``Exists, ``ULift, ``PLift].any symbols.contains then
          if let some p ← witnesses? c t then return some p
      let depth := numeral (c.limits.solveByElim_depth + 1)
      let tac ← if m.constructor then `(tactic| solve_by_elim (maxDepth := $depth:num))
        else `(tactic| solve_by_elim (maxDepth := $depth:num) -constructor)
      return ← byTactic? t tac
  | "induction" =>
    if m.induction && m.simp then return ← induction? t (← `(tactic| simp [*, $args,*]))
  | "omega" => if m.omega then return ← byTactic? t (← `(tactic| omega))
  | "choice" | "nat" => return ← specialized c name t
  | "grind" => if m.grind then return ← byTactic? t (← `(tactic| grind (gen := $gen:num)))
  | "finish" =>
    if m.split then
      let finish ← finishTactic c c.limits.grind_gen
      -- Definitions can hide binders. Introduce them after unfolding to
      -- expose local equalities to the leaf solver.
      if m.simp && !args.isEmpty then
        if let some p ← byTactic? t (← `(tactic|
            simp only [$args,*] <;> intros <;> $finish:tactic)) then return some p
      return ← byTactic? t finish
  | "cases" => if m.split then return ← induction? t (← finishTactic c c.limits.grind_gen) true
  | "splitInduction" =>
    if m.split && m.induction then return ← induction? t (← finishTactic c c.limits.grind_gen)
  | "parts" =>
    if m.split && m.constructor then
      if m.solveByElim && (← isProp t) then
        let depth := numeral c.limits.solveByElim_depth
        let finish ← finishTactic c c.limits.grind_finishGen
        let leaf ← `(tactic| first
          | solve_by_elim (maxDepth := $depth:num)
          | apply Subsingleton.elim
          | $finish:tactic)
        let result ← attempt do
          let g ← mkFreshExprSyntheticOpaqueMVar t
          unless ← proveFields g.mvarId! leaf c.limits.solveByElim_depth do return none
          return some g
        if result.isSome then return result
      let mut leaf ← `(tactic| fail)
      if m.grind then leaf ← `(tactic| grind (gen := $gen:num))
      if m.simpAll then leaf ← `(tactic| (try simp_all) <;> $leaf:tactic)
      return ← byTactic? t (← `(tactic| constructor <;> intros <;> $leaf:tactic))
  | _ => pure ()
  return none

private def propose (c : Config) (t : Expr) (defs : Array Ident) (cheap : Bool) : TacticM (Option Expr) := do
  let args ← defs.mapM fun i => `(Parser.Tactic.simpLemma| $i:ident)
  for name in (if cheap then c.order.order_cheap else c.order.order_basic) do
    let start ← IO.getNumHeartbeats
    let result ← runRule c t args name
    if c.run.stats_json then
      c.event "rule" [("method", toJson name), ("success", toJson result.isSome),
        ("heartbeats", toJson (((← IO.getNumHeartbeats) - start) / 1000))]
    if let some p := result then
      c.event "proposal" [("method", toJson name)]
      return some p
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
def tryWith (c : Config) (target : Expr) (facts : List Fact) (cheap := false) :
    TacticM (Option Expr) := do
  let defs ← if c.methods.unfold && c.methods.simp then definitions c target facts else pure #[]
  let some p ← underFacts facts #[] (fun xs => do
    let some p ← propose c target defs cheap | return none
    return some (p.replaceFVars xs (facts.toArray.map (·.proof)))) | return none
  let s ← captureScope #[target]
  if accepts s target p then return some p
  trace[Eye] "rejected proposal for {target}"
  return none

/-- Try required statements in any order. Keep a certificate only when
the statement has been proved in the original scope. -/
def saturateWith (c : Config) (statements : Array Expr) (init : List Fact) (cheap := false) :
    TacticM (List Fact) := do
  let mut facts := init
  for _ in [:statements.size] do
    let mut progress := false
    for t in statements do
      if facts.any (·.statement == t) then continue
      if let some p ← tryWith c t facts cheap then
        trace[Eye] "proved {t}"
        facts := facts ++ [⟨t, p⟩]
        progress := true
    if !progress || cheap then break
  return facts

/-- Automatic laws are optional. Input obligations are always retained. -/
def prepareWith (c : Config) (target : Expr) (claims : Array Expr) (supplied : List Fact) (discover : Bool) :
    TacticM (Expr → List Expr) := do
  let mut facts ← saturateWith c claims supplied
  let mut goal ← tryWith c target facts
  if discover && (goal.isNone || claims.any fun c => !facts.any (·.statement == c)) then
    let mut guesses := #[]
    for e in #[target] ++ claims do
      for law in ← conjecturesWith c.laws e do
        if guesses.size < c.laws.discovery_limit && !guesses.contains law then guesses := guesses.push law
    facts ← saturateWith c guesses facts c.laws.discovery_cheap
    facts ← saturateWith c claims facts
    if goal.isNone then goal ← tryWith c target facts
  return fun t =>
    if t == target && goal.isSome then goal.toList
    else ((facts.find? (·.statement == t)).map (·.proof)).toList

def tryProof (target : Expr) (facts : List Fact) (cheap := false) : TacticM (Option Expr) := do
  tryWith (← Config.read (← getOptions)) target facts cheap

def saturate (ts : Array Expr) (init : List Fact) (cheap := false) : TacticM (List Fact) := do
  saturateWith (← Config.read (← getOptions)) ts init cheap

def prepare (target : Expr) (claims : Array Expr) (supplied : List Fact) (discover : Bool) :
    TacticM (Expr → List Expr) := do
  prepareWith (← Config.read (← getOptions)) target claims supplied discover

end Portfolio
end Eye
