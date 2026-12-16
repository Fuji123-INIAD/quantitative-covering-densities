import Lean
import Lean.Replay
open Lean

def owned (m : Name) : Bool := m == `Regression || (`CoveringTheory).isPrefixOf m

def category : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .ctorInfo _ => "ctor"
  | .inductInfo _ => "induct"
  | .recInfo _ => "rec"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let source ← importModules #[{ module := `Regression }] {} 0
  let mut baseImports : Array Import := #[]
  let mut entries : Std.HashMap Name ConstantInfo := {}
  let mut raw := 0
  for m in source.header.moduleNames, md in source.header.moduleData do
    if owned m then
      IO.println s!"MODULE\t{m}\t{md.constants.size}"
      for i in md.imports do
        if !owned i.module then baseImports := baseImports.push i
      for c in md.constants do
        raw := raw + 1
        let some chosen := source.find? c.name | throw (IO.userError s!"missing {c.name}")
        if entries.contains c.name then
          IO.println s!"DUP\t{m}\t{c.name}\t{chosen.type == c.type}\t{chosen.value? true == c.value? true}"
        entries := entries.insert c.name chosen
  let fresh ← importModules baseImports {} 0
  IO.println s!"BASE\t{fresh.header.moduleNames.size}"
  for m in fresh.header.moduleNames do
    if owned m then throw (IO.userError "base contamination")
  let mut stack := #[]
  for (n,c) in entries do
    if fresh.contains n then throw (IO.userError s!"base overlap {n}")
    let some idx := source.getModuleIdxFor? n | throw (IO.userError "no module")
    let refs := c.getUsedConstantsAsSet.toList
    let row := [source.header.moduleNames[idx.toNat]!.toString, n.toString, category c,
                toString (c.value? true).isSome, toString c.isUnsafe, toString c.isPartial]
    IO.println ("ROW\t" ++ String.intercalate "\t" (row ++ refs.map Name.toString))
    if !c.isUnsafe && !c.isPartial then stack := stack.push n
  let mut seen : NameSet := {}
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := source.find? n | throw (IO.userError s!"unknown {n}")
    if c.isUnsafe || c.isPartial || category c == "axiom" then
      IO.println s!"SPECIAL\t{n}\t{category c}\t{c.isUnsafe}\t{c.isPartial}"
      if c.isUnsafe || c.isPartial || ![`propext, `Classical.choice, `Quot.sound].contains n then
        throw (IO.userError s!"unapproved dependency {n}")
    for q in c.getUsedConstantsAsSet do
      if !seen.contains q then stack := stack.push q
  IO.println s!"CLOSURE\t{seen.size}\t{raw}\t{entries.size}"
  let finalEnv ← Environment.replay entries fresh
  let mut checked := 0
  for (n,c) in entries do
    if c.isUnsafe || c.isPartial then continue
    let some d := finalEnv.find? n | throw (IO.userError s!"not replayed {n}")
    unless c.type == d.type && c.value? true == d.value? true do
      throw (IO.userError s!"replay difference {n}")
    checked := checked + 1
  IO.println s!"REPLAY\t{checked}"
