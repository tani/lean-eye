module
public import Eye.Tactic.Execution
public meta import Eye.Tactic.Execution

public meta section
namespace Eye
open Lean Meta Elab Tactic

syntax (name := eyeTac) "eye" (" (" "fuel" " := " num ")")?
  (" [" term,* "]")? : tactic
syntax (name := eyeDeep) "eye!" (" [" term,* "]")? : tactic
syntax (name := eyeEnumTac) "eye_enum" (" (" "fuel" " := " num ")")? : tactic
syntax (name := eyeEnumDeep) "eye_enum!" : tactic

elab_rules : tactic
  | `(tactic| eye $[(fuel := $n:num)]? $[[$ts,*]]?) =>
    execute (ts.map (·.getElems) |>.getD #[]) (n.map (·.getNat)) true false
  | `(tactic| eye! $[[$ts,*]]?) =>
    execute (ts.map (·.getElems) |>.getD #[]) none true true
  | `(tactic| eye_enum $[(fuel := $n:num)]?) =>
    execute #[] (n.map (·.getNat)) false false
  | `(tactic| eye_enum!) => execute #[] none false true

end Eye
