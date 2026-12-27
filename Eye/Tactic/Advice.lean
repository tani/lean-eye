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
    -- Delay instance synthesis for a bare theorem until matching has
    -- determined its type parameters. Preserve ordinary local resolution.
    let mut term := stx
    if cfg.methods.specialize && stx.raw.isIdent &&
        ((← getLCtx).findFromUserName? stx.raw.getId).isNone then
      if let some n ← observing? (resolveGlobalConstNoOverload stx.raw) then
        let c ← getConstInfo n
        if c.isTheorem && (← forallTelescope c.type fun xs _ =>
            xs.anyM fun x => return (← x.fvarId!.getDecl).binderInfo.isInstImplicit) then
          let id : Ident := ⟨stx.raw⟩
          term ← `(@$id:ident)
    let e ← elabTerm term none
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if cfg.advice.advice_universes && e.hasMVar && stx.raw.isIdent then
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
