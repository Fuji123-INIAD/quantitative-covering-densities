import Regression
import Lean

open Lean

-- Inspection client only. No declarations are imported by the library from here.
run_cmd do
  let env ← getEnv
  let mut project : NameSet := {}
  let mut constants : Array (Name × ConstantInfo) := #[]
  for m in env.header.moduleNames, md in env.header.moduleData do
    if (`CoveringTheory).isPrefixOf m || m == `Regression then
      for c in md.constants do
        project := project.insert c.name
        constants := constants.push (m, c)
  for (m, c) in constants do
    let v := c.value? true
    let deps := (c.type.getUsedConstants ++
      ((v.map Expr.getUsedConstants).getD #[])).filter fun n => project.contains n
    let fields := [m.toString, c.name.toString, if c.isTheorem then "theorem" else "other",
      if v.isSome then "body" else "type"] ++ deps.toList.map Name.toString
    IO.println (String.intercalate "\t" fields)
