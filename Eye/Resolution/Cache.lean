module
public import Eye.Resolution.State
public meta import Eye.Resolution.State

public meta section
namespace Eye.Resolution
open Lean Meta Elab Tactic

/-- No comparison of open search states. Cache only closed leaf proofs, never
failure, witness assignments, or constraints on other goals. A hit is another
rule candidate, not a reason to discard alternatives. -/
abbrev ProofCache := Std.HashMap (Expr × Array FVarId) Expr

def cacheKey? (c : Config) (t : Expr) : MetaM (Option (Expr × Array FVarId)) := do
  unless c.methods.memo && c.cache.memo_success && !t.hasMVar && (← isProp t) do return none
  return some (t, (← getLCtx).getFVarIds)

def cachedProof? (cache : ProofCache) (key : Expr × Array FVarId) : TacticM (Option Expr) := do
  let some p := cache[key]? | return none
  return if accepts (← captureScope #[key.1]) key.1 p then some p else none

end Eye.Resolution
