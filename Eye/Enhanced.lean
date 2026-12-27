module
public import Eye.Portfolio
public meta import Eye.Portfolio

public meta section

namespace Eye
open Lean Meta Elab Tactic

register_option eye.specialize : Bool := { defValue := true, descr := "Match lemma arguments against goal subterms" }
register_option eye.library : Bool := { defValue := true, descr := "Look up related theorems" }
register_option eye.generalize : Bool := { defValue := true, descr := "Generalize changing arguments before induction" }
register_option eye.skeleton : Bool := { defValue := true, descr := "Recursively construct proof terms" }
register_option eye.memo : Bool := { defValue := true, descr := "Reuse checked proposals within one search" }
register_option eye.stats : Bool := { defValue := false, descr := "Report search counters" }

namespace Enhanced

private def keys (e : Expr) : Array Expr :=
  if e.isAppOf ``Eq || e.isAppOf ``Iff then
    #[e, e.appFn!.appArg!, e.appArg!]
  else #[e]

private def entries (n : Name) (c : AsyncConstantInfo) :
    MetaM (Array (LazyDiscrTree.InitEntry Name)) := do
  unless c.kind == .thm && !c.isUnsafe && !n.isInternal && !n.isMetaprogramming do return #[]
  forallTelescope c.toConstantVal.type fun _ body => do
    let mut a := #[]
    for k in keys body do
      if k.getAppFn.isConst then a := a.push (← LazyDiscrTree.InitEntry.fromExpr k n)
    return a

initialize index : IO.Ref (Option (LazyDiscrTree Name)) ←
  IO.mkRef none

private def queries (t : Expr) : MetaM (Array Expr) := do
  let mut qs := keys t
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← isProp d.type) then qs := qs.push d.type
  for e in qs do
    for x in e.getAppArgs do
      if x.isApp && x.getAppFn.isConst && !qs.contains x then qs := qs.push x
  return qs.take 12

/-- Instantiate the binders determined by a match. Preserve undetermined
premises as binders, never as free hypotheses. -/
def specialize (n : Name) (qs : Array Expr) : MetaM (Array Expr) := do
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
      if result.size >= 3 then break
  return result

private def lookup (qs : Array Expr) : TacticM (Array Name) := do
  let mod ← LazyDiscrTree.createModuleTreeRef entries LibrarySearch.droppedKeys
  let mut scores : Std.HashMap Name Nat := {}
  let syms := qs.flatMap (·.getUsedConstants)
  for q in qs, i in [:6] do
    if !q.isApp || q.hasLooseBVars then continue
    let matches' ← LazyDiscrTree.findMatchesExt mod index entries LibrarySearch.droppedKeys 6500 none
      (fun score name => (score, name)) q
    for (score, n) in matches'.take 64 do
      if (← Term.getDeclName?) == some n then continue
      let some c := (← getEnv).find? n | continue
      let shared := (c.type.getUsedConstants.filter syms.contains).size
      let rank := 5 * score + 3 * shared + (if i == 0 then 8 else 0) + 8 - c.type.getForallArity
      scores := scores.insert n (max rank (scores.getD n 0))
  return (scores.toArray.qsort fun a b =>
    a.2 > b.2 || (a.2 == b.2 && Name.quickLt a.1 b.1)).map Prod.fst

/-- Detect parameters passed a changed value on the recursive call. -/
private def changing (body : Expr) (major : FVarId) : MetaM (Array FVarId) := do
  let excluded ← mkGeneralizationForbiddenSet #[mkFVar major]
  let out ← IO.mkRef #[]
  body.forEach fun app => do
    let .const n _ := app.getAppFn | return
    unless app.isApp && app.getAppArgs.contains (mkFVar major) do return
    let some eqns ← getEqnsFor? n | return
    for eqn in eqns do
      forallTelescope (← getConstInfo eqn).type fun _ ty => do
        let some (_, lhs, rhs) := ty.eq? | return
        rhs.forEach fun call => do
          unless call.isAppOf n do return
          for a in app.getAppArgs, b in lhs.getAppArgs, c in call.getAppArgs do
            if b == c || !a.isFVar || a.fvarId! == major then continue
            let id := a.fvarId!
            if excluded.contains id || (← out.get).contains id then continue
            let d ← id.getDecl
            if d.isImplementationDetail || d.binderInfo.isInstImplicit || (← isProp d.type) then continue
            out.modify (·.push id)
  return (← out.get).take 3

private abbrev Key := Expr × Array FVarId
private structure Cache where
  failedLeaves : Std.HashSet Key := {}
  proofs : Std.HashMap Key Expr := {}
  instances : Std.HashMap Name (Array Expr) := {}
  calls : Nat := 0
  hits : Nat := 0
  nodes : Nat := 0

private def attempt (act : TacticM Bool) : TacticM Bool := do
  let saved ← Tactic.saveState
  try
    if ← withoutRecover act then return true
  catch e =>
    if e.isInterrupt || e.isMaxHeartbeat then throw e
  saved.restore
  return false

private def finish (g : MVarId) : TacticM Bool := attempt do
  let tac ← `(tactic| (try simp_all) <;> first | rfl | assumption | omega | grind (gen := 3))
  return (← evalTacticAt tac g).isEmpty

private def generalize (g : MVarId) : TacticM Bool := attempt do
  let (_, g) ← g.intros
  g.withContext do
    let body ← g.getType
    for d in ← getLCtx do
      if !body.containsFVar d.fvarId || d.isImplementationDetail then continue
      let .const n _ := (← whnf d.type).getAppFn | continue
      let some (.inductInfo _) := (← getEnv).find? n | continue
      let xs ← changing body d.fvarId
      let mut sets := xs.map fun x => #[x]
      for i in [:xs.size] do
        for j in [i+1:xs.size] do
          sets := sets.push #[xs[i]!, xs[j]!]
      if xs.size > 2 then sets := sets.push xs
      for ids in sets do
        if ← attempt do
          let (_, root) ← g.revert ids
          let branches ← root.induction d.fvarId (mkRecName n) #[]
          for b in branches do
            let (_, sub) ← b.mvarId.intros
            unless ← finish sub do return false
          return true
        then return true
    return false

-- The cache is private to a single goal, its local facts and options.
private partial def construct (r : IO.Ref Cache) (g : MVarId) (depth limit : Nat)
    (path : List Expr := []) : TacticM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  if t.hasMVar || path.contains t || (← r.get).nodes >= limit then return false
  let key := (t, (← getLCtx).getFVarIds)
  r.modify fun s => {s with nodes := s.nodes + 1, calls := s.calls + 1}
  if eye.memo.get (← getOptions) then
    if let some p := (← r.get).proofs[key]? then
      if accepts (← captureScope #[t]) t p then
        r.modify fun s => {s with hits := s.hits + 1}
        g.assign p
        return true
  let save := fun (_ : Unit) => do
    let p ← instantiateMVars (mkMVar g)
    if eye.memo.get (← getOptions) && !p.hasMVar then
      r.modify fun s => {s with proofs := s.proofs.insert key p}
    return true
  if !path.isEmpty then
    if eye.memo.get (← getOptions) && (← r.get).failedLeaves.contains key then
      r.modify fun s => {s with hits := s.hits + 1}
    else
      if ← finish g then return ← save ()
      if eye.memo.get (← getOptions) then
        r.modify fun s => {s with failedLeaves := s.failedLeaves.insert key}
  if depth == 0 then return false
  let branch := fun (make : TacticM (List MVarId)) => attempt do
    let subgoals ← make
    for sub in subgoals do
      if ← sub.isAssigned then continue
      unless ← construct r sub (depth-1) limit (t :: path) do return false
    return true
  if path.isEmpty then
    for d in ← getLCtx do
      if d.isImplementationDetail || !(← isProp d.type) then continue
      if (← whnf d.type).isAppOf ``Exists then
        if ← branch (do return (← g.cases d.fvarId).toList.map (·.mvarId)) then return ← save ()
  if t.isForall then
    if ← branch (do return [(← g.intro1P).2]) then return ← save ()
  if t.isAppOf ``Exists then
    for d in ← getLCtx do
      if d.isImplementationDetail || !(← isDefEq d.type t.appFn!.appArg!) then continue
      if ← branch (do
        let h ← mkFreshExprSyntheticOpaqueMVar (mkApp t.appArg! d.toExpr)
        g.assign (mkAppN (mkConst ``Exists.intro t.getAppFn.constLevels!) (t.getAppArgs ++ #[d.toExpr,h]))
        return [h.mvarId!]) then return ← save ()
  if t.isAppOf ``Eq then
    for tac in #[← `(tactic| funext), ← `(tactic| congr 1)] do
      if ← branch (evalTacticAt tac g) then return ← save ()
  if ← branch (g.constructor) then return ← save ()
  return false

private def cached (r : IO.Ref Cache) (n : Name) (qs : Array Expr) : MetaM (Array Expr) := do
  r.modify fun s => {s with calls := s.calls + 1}
  unless eye.memo.get (← getOptions) do return ← specialize n qs
  if let some ps := (← r.get).instances[n]? then
    r.modify fun s => {s with hits := s.hits + 1}
    return ps
  let ps ← specialize n qs
  r.modify fun s => {s with instances := s.instances.insert n ps}
  return ps

private def prove (t : Expr) (r : IO.Ref Cache) : TacticM (Option Expr) := do
  let g ← mkFreshExprSyntheticOpaqueMVar t
  let opts ← getOptions
  if eye.generalize.get opts && (← generalize g.mvarId!) then return some (← instantiateMVars g)
  if eye.skeleton.get opts then
    for (d,k) in [(4,64),(6,128)] do
      if ← attempt (construct r g.mvarId! d k) then return some (← instantiateMVars g)
  return none

private def rewrite? (t : Expr) (names : Array Name) : TacticM (Option Expr) := do
  let g ← mkFreshExprSyntheticOpaqueMVar t
  let args ← names.mapM fun n => do
    let id := mkCIdent n
    `(Parser.Tactic.simpLemma| $id:ident)
  let tac ← `(tactic| simp (config := {maxSteps := 250}) [*, $args,*] <;> grind (gen := 4))
  if ← attempt (do return (← evalTacticAt tac g.mvarId!).isEmpty) then
    return some (← instantiateMVars g)
  return none

def search? (t : Expr) (facts : List Fact) (stats : IO.Ref (Nat × Nat)) : TacticM (Option Expr) := do
  let r ← IO.mkRef ({} : Cache)
  let opts ← getOptions
  let qs ← queries t
  try
    if eye.specialize.get opts then
      let mut more := []
      for f in facts do
        let .const n _ := f.proof | continue
        for p in ← cached r n qs do
          more := (⟨← inferType p,p⟩ : Fact) :: more
      if !more.isEmpty then
        if let some p ← Portfolio.tryProof t (more ++ facts) true then return some p
    if let some p ← prove t r then return some p
    if eye.library.get opts then
      let mut batch := facts
      let names ← lookup qs
      trace[Eye] "library candidates: {names.take 16}"
      for size in [1, 4, 16] do
        if names.isEmpty then break
        if let some p ← rewrite? t (names.take size) then return some p
        if names.size <= size then break
      for n in names.take 32, i in [:32] do
        if i >= 16 && (← getRemainingHeartbeats) < 20000000 then break
        let f ← mkConstWithFreshMVarLevels n
        let g ← mkFreshExprSyntheticOpaqueMVar t
        if ← attempt do
          let gs ← g.mvarId!.apply f
          for sub in gs do
            unless ← finish sub do return false
          return true
        then
          let p ← instantiateMVars g
          if !p.hasMVar && !p.hasSorry then return some p
        if eye.specialize.get opts then
          for p in ← cached r n qs do
            batch := ⟨← inferType p, p⟩ :: batch
        if (i+1)%8 == 0 || i+1 == names.size then
          if let some p ← Portfolio.tryProof t batch true then return some p
          batch := facts
    return none
  finally
    if eye.stats.get opts then
      let s ← r.get
      stats.set (s.hits, s.calls)

end Enhanced
end Eye
