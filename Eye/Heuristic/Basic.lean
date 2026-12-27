module
public import Eye.Stats
public meta import Eye.Stats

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

def numeral (n : Nat) : TSyntax `num := ⟨Syntax.mkNumLit (toString n)⟩

/-- Build one shared set of leaf solvers for cases, induction and sketches. -/
def finishTactic (c : Config) (gen : Nat) : TacticM (TSyntax `tactic) := do
  let m := c.methods
  let mut ts : Array (TSyntax `tactic) := #[]
  for name in c.order.order_finish do
    match name with
    | "assumption" => if m.assumption then ts := ts.push (← `(tactic| assumption))
    | "rfl" => if m.rfl then ts := ts.push (← `(tactic| rfl))
    | "omega" => if m.omega then ts := ts.push (← `(tactic| omega))
    | "grind" => if m.grind then ts := ts.push (← `(tactic| grind (gen := $(numeral gen):num)))
    | _ => pure ()
  let mut tac ← `(tactic| fail)
  for t in ts.reverse do
    tac ← `(tactic| first | $t:tactic | $tac:tactic)
  if m.simpAll then return ← `(tactic| (try simp_all) <;> $tac:tactic)
  return tac

end Eye
