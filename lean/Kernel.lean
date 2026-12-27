import Lean.Replay
import Lean.Util.CollectAxioms

/-! Supply only library imports to the starting environment. Replay the compiled
proofs, including the reductions of all generated certificates, in Lean's kernel.
The argument is the initially empty directory populated by verify_lean.py. -/

open Lean

private def failCheck {α : Type} (msg : String) : IO α :=
  throw (IO.userError msg)

private def localName (n : Name) : Bool := (`Steps).isPrefixOf n

private def sameProof (u v : ConstantInfo) : Bool :=
  match u, v with
  | .thmInfo a, .thmInfo b =>
    a.levelParams == b.levelParams && a.type.equal b.type && a.value.equal b.value
  | _, _ => false

-- The kernel reconstructs these structures. Lean.Replay compares all their
-- constructor and recursor records with its regenerated versions.
private def structureRoot (n : Name) : Bool :=
  #[`Steps.Curve.Frame, `Steps.Curve.Equipment, `Steps.Curve.Pin,
    `Steps.Curve.Broad, `Steps.Curve.Band, `Steps.Curve.Peak,
    `Steps.Curve.Wide, `Steps.Curve.Aperture].any (· == n)

def main (args : List String) : IO Unit := do
  let [dir] := args | failCheck "expected the build root"
  initSearchPath (← findSysroot)
  let root := System.FilePath.mk dir
  let mut records : Array (Name × System.FilePath) := #[(`Steps, root / "Steps.olean")]
  let files ← (root / "Steps").readDir
  for entry in files.qsort (fun a b => a.fileName < b.fileName) do
    if entry.path.extension == some "olean" then
      records := records.push (("Steps." ++ entry.fileName.dropRight 6).toName, entry.path)
  let mut project : Std.HashMap Name ConstantInfo := {}
  let mut upstream : Array Import := #[]
  let mut imported : NameSet := {}
  let mut merges := 0
  let mut proofs := 0
  for (moduleName, path) in records do
    let (contents, _) ← readModuleData path
    for dep in contents.imports do
      if localName dep.module then
        imported := imported.insert dep.module
      else if !(upstream.any (fun i => i.module == dep.module)) then
        unless (`Mathlib).isPrefixOf dep.module || (`Init).isPrefixOf dep.module do
          failCheck s!"unexpected external module {dep.module}"
        upstream := upstream.push dep
    for info in contents.constants do
      if info.isUnsafe || info.isPartial then failCheck s!"nonlogical declaration {info.name}"
      match info with
      | .defnInfo _ | .thmInfo _ => pure ()
      | .inductInfo _ =>
        unless structureRoot info.name do failCheck s!"unexpected type {info.name}"
      | .ctorInfo _ | .recInfo _ =>
        unless structureRoot info.name.getPrefix do failCheck s!"unexpected eliminator {info.name}"
      | _ => failCheck s!"unexpected declaration in {moduleName} at {info.name}"
      if let some other := project[info.name]? then
        unless sameProof other info do failCheck s!"conflicting declarations at {info.name}"
        merges := merges + 1
      else
        if let .thmInfo _ := info then proofs := proofs + 1
        project := project.insert info.name info
  for n in imported do
    unless records.any (fun r => r.1 == n) do failCheck s!"missing {n}"
  for (n, _) in records do
    unless n == `Steps || imported.contains n do failCheck s!"unreferenced {n}"
  let env ← importModules upstream {} (trustLevel := 0)
  if env.header.moduleNames.any localName then failCheck "project module in the base environment"
  for (n, _) in project do
    if env.contains n then failCheck s!"declaration already present {n}"
  let checked ← Lean.Environment.replay project env
  for (n, _) in project do
    unless checked.contains n do failCheck s!"unverified declaration {n}"
  let gather : Lean.CollectAxioms.M Unit := do
    for (n, _) in project do Lean.CollectAxioms.collect n
  let (_, report) := (gather.run checked).run {}
  let standard := #[`propext, `Classical.choice, `Quot.sound]
  unless report.axioms.size == standard.size && standard.all report.axioms.contains do
    failCheck s!"unexpected dependencies {report.axioms}"
  IO.println s!"Replayed {records.size} modules from a library-only environment."
  IO.println s!"Verified {project.size} distinct declarations, including {proofs} theorem declarations."
  IO.println s!"Identical repeated theorem entries merged: {merges}."
  IO.println "Collective foundations: propext, Classical.choice, Quot.sound."
