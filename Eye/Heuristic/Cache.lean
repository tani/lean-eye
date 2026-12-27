module
public import Eye.Heuristic.Specialize
public meta import Eye.Heuristic.Specialize

public meta section
namespace Eye
open Lean Meta Elab Tactic

namespace Enhanced

abbrev Key := Expr × Array FVarId
structure Cache where
  failedLeaves : Std.HashSet Key := {}
  proofs : Std.HashMap Key Expr := {}
  instances : Std.HashMap Name (Array Expr) := {}
  calls : Nat := 0
  hits : Nat := 0
  nodes : Nat := 0

def cached (c : Config) (r : IO.Ref Cache) (n : Name) (qs : Array Expr) : MetaM (Array Expr) := do
  r.modify fun s => {s with calls := s.calls + 1}
  unless c.methods.memo && c.cache.memo_specialize do return ← specializeWith c.library n qs
  if let some ps := (← r.get).instances[n]? then
    r.modify fun s => {s with hits := s.hits + 1}
    return ps
  let ps ← specializeWith c.library n qs
  r.modify fun s => {s with instances := s.instances.insert n ps}
  return ps


end Enhanced
end Eye
