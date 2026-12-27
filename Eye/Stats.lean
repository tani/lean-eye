module
public import Eye.Config.Validation
public meta import Eye.Config.Validation
public meta section
namespace Eye
open Lean

def Config.event (c : Config) (kind : String) (fields : List (String × Json)) : CoreM Unit := do
  if let some ref := c.events then
    ref.modify (·.push (Json.mkObj (("event", toJson kind) :: fields)))

/-- Replay only the observed prefix, outside the decision procedure. -/
def Config.reportWindow (c : Config) (s : Scope) (jobs : List Job) (fuel : Nat) : CoreM Unit := do
  unless c.run.stats_json do return
  let d := c.enumeration
  let xs := localsOf s
  for j in jobs do
    let mut source := "exhausted"
    let mut locals := 0
    let mut terms := 0
    let mut hints := 0
    let mut hit : Option Nat := none
    for i in [:fuel] do
      if i < j.hints.length then
        hints := hints + 1
        if (checked s j.target j.hints[i]?).isSome then
          source := "hint"
          hit := some i
          break
      if d.period == 0 then
        if i + 1 >= j.hints.length then break
        continue
      let isLocal := i % d.period < d.localWeight
      if isLocal then locals := locals + 1 else terms := terms + 1
      if (checked s j.target (d.decode xs i)).isSome then
        source := if isLocal then "local" else "expr"
        hit := some i
        break
    c.event "window" [("fuel", toJson fuel), ("source", toJson source), ("index", toJson hit),
      ("locals", toJson locals), ("expressions", toJson terms), ("hints", toJson hints)]
    if hit.isNone then break
end Eye
