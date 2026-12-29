module
public import Eye.Heuristic.Basic
public meta import Eye.Heuristic.Basic

public meta section
namespace Eye
open Lean Meta Elab Tactic

/-- A proposition is a required claim. A term inhabiting a proposition is a
supplied proof. No item in the first category becomes a free assumption. -/
def parseAdvice (cfg : Config) (ts : Array (TSyntax `term)) :
    TacticM (Array Expr × List Fact) := do
  let mut claims := #[]
  let mut supplied := []
  for stx in ts do
    -- Delay instance synthesis for bare theorems and proof constructors until
    -- matching has determined their type parameters. Preserve local resolution.
    let mut term := stx
    let globalName ← if stx.raw.isIdent then
      pure (← resolveLocalName stx.raw.getId).isNone
    else pure false
    if cfg.methods.specialize && globalName then
      if let some n ← observing? (resolveGlobalConstNoOverload stx.raw) then
        if ← isProp (← getConstInfo n).type then
          let id : Ident := ⟨stx.raw⟩
          term ← `(@$id:ident)
    -- An applied hint can leave instance parameters stuck until its result
    -- type is known. First preserve ordinary elaboration (and its generality);
    -- only retry against propositions already present in the goal context.
    let saved ← Tactic.saveState
    let elaborate (expected : Option Expr) := do
      let e ← elabTerm term expected
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars e
    let e ← try
      elaborate none
    catch ex =>
      if ex.isInterrupt || ex.isMaxHeartbeat || !cfg.methods.specialize then throw ex
      -- The original diagnostic can reference metavariables created during
      -- elaboration. Restore that context before propagating it on failure.
      let failed ← Tactic.saveState
      saved.restore
      let mut expected := #[← getMainTarget]
      for d in ← getLCtx do
        unless d.isImplementationDetail do
          if ← isProp d.type then expected := expected.push d.type
      let mut result := none
      for ty in expected do
        let attempt ← Tactic.saveState
        try
          let e ← elaborate (some ty)
          if !e.hasMVar && !e.hasSorry then
            result := some e
            break
          attempt.restore
        catch err =>
          if err.isInterrupt || err.isMaxHeartbeat then throw err
          attempt.restore
      match result with
      | some e => pure e
      | none =>
        failed.restore
        throw ex
    if term != stx then
      -- The explicit-argument wrapper is synthetic; auditors need information
      -- attached to the original hint's source range.
      runTermElab do Term.addTermInfo' stx e
    if cfg.advice.advice_universes && e.hasMVar && globalName then
      -- A bare polymorphic proof may have unsolved implicit arguments.
      -- Keep its binders and try the universes already in the goal.
      if let .const n us := e.consumeMData.getAppFn then
        let info ← getConstInfo n
        if ← isProp info.type then
          let sc ← captureScope #[← getMainTarget]
          let ls := Level.zero :: sc.levels.toList.map Level.param
          for l in ls do
            let v := mkConst n (List.replicate us.length l)
            supplied := ⟨← inferType v, v⟩ :: supplied
          continue
    if e.hasMVar || e.hasSorry then
      throwErrorAt stx "eye requires fully elaborated advice without placeholders"
    if ← isProp e then
      claims := claims.push e
    else
      let ty ← instantiateMVars (← inferType e)
      unless ← isProp ty do throwErrorAt stx "expected a proposition or a proof"
      supplied := ⟨ty, e⟩ :: supplied
  unless cfg.advice.advice_facts || supplied.isEmpty do throwError "eye.advice.facts disabled"
  unless cfg.advice.advice_claims || claims.isEmpty do throwError "eye.advice.claims disabled"
  return (claims, supplied.reverse)

end Eye
