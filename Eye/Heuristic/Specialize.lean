module
public import Eye.Heuristic.Basic
public meta import Eye.Heuristic.Basic

public meta section
namespace Eye
open Lean Meta Elab Tactic

namespace Enhanced

def keys (e : Expr) : Array Expr :=
  if e.isAppOf ``Eq || e.isAppOf ``Iff then
    #[e, e.appFn!.appArg!, e.appArg!]
  else #[e]

def entries (n : Name) (c : AsyncConstantInfo) :
    MetaM (Array (LazyDiscrTree.InitEntry Name)) := do
  unless c.kind == .thm && !c.isUnsafe && !n.isInternal && !n.isMetaprogramming do return #[]
  forallTelescope c.toConstantVal.type fun _ body => do
    let mut a := #[]
    for k in keys body do
      if k.getAppFn.isConst then a := a.push (← LazyDiscrTree.InitEntry.fromExpr k n)
    return a

initialize index : IO.Ref (Option (LazyDiscrTree Name)) ←
  IO.mkRef none

def queries (l : LibrarySettings) (t : Expr) : MetaM (Array Expr) := do
  let mut qs := keys t
  for d in ← getLCtx do
    if l.library_hypotheses && !d.isImplementationDetail && (← isProp d.type) then qs := qs.push d.type
  for e in qs do
    for x in e.getAppArgs do
      if l.library_subterms && x.isApp && x.getAppFn.isConst && !qs.contains x then qs := qs.push x
  return qs.take l.library_queries

/-- Instantiate the binders determined by a match. Preserve undetermined
premises as binders, never as free hypotheses. -/
def specializeWith (l : LibrarySettings) (n : Name) (qs : Array Expr) : MetaM (Array Expr) := do
  if l.specialize_limit == 0 then return #[]
  let mut result := #[]
  for q in qs do
    if !q.isApp || q.hasLooseBVars then continue
    let candidate ← withoutModifyingState do
      let f ← mkConstWithFreshMVarLevels n
      let (xs, bis, body) ← forallMetaTelescope (← inferType f)
      for k in keys body do
        if k.getAppFn != q.getAppFn && k.getAppFn.constName? != q.getAppFn.constName? then continue
        unless ← isDefEq k q do continue
        let mut rest := #[]
        for x in xs, bi in bis do
          if ← x.mvarId!.isAssigned then continue
          if bi.isInstImplicit then
            let ty ← instantiateMVars (← inferType x)
            if let some inst ← synthInstance? ty then
              x.mvarId!.assign inst
              continue
          rest := rest.push x
        let e ← instantiateMVars (← mkLambdaFVars rest (← instantiateMVars (mkAppN f xs)))
        if !e.hasMVar && !e.hasLooseBVars then return some e
      return none
    if let some e := candidate then
      if !result.contains e then result := result.push e
      if result.size >= l.specialize_limit then break
  return result

def specialize (n : Name) (qs : Array Expr) : MetaM (Array Expr) := do
  specializeWith (← Config.read (← getOptions)).library n qs

end Enhanced
end Eye
