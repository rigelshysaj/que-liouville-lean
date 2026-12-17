import Lean
import Lean.Replay

/-!
# Replay the standalone module in a fresh Lean kernel environment

Pass the path of the compiled QUE.olean. The only allowed direct imports
are Init and mathlib. Local axioms, proof placeholders, missing targets,
and unexpected axioms in the dependency graph cause failure.
-/

open Lean

private def targets : List Name :=
  [`QUE.Main.half,
   `QUE.Main.phase,
   `QUE.Main.exists_limit,
   `QUE.Main.base,
   `QUE.Main.reversing,
   `QUE.Surface.Flip.weyl_limit_exists,
   `QUE.Surface.Flip.weyl_limit_half,
   `QUE.Surface.local_weyl_lower_bound,
   `QUE.Surface.semiclassical_dominates,
   `QUE.Surface.semiclassical_exists,
   `QUE.Surface.phase_threshold,
   `QUE.Surface.phase_liminf,
   `QUE.Surface.Flip.mass_threshold,
   `QUE.Surface.Flip.scalar_mass_lower_bound,
   `QUE.Verification.scalar_mass_lower_bound]

/-- Collect the axioms used by the targets from the replayed terms.
The visited set is shared so each declaration is examined at most once. -/
private def inspectDependencies (env : Kernel.Environment) : IO Unit := do
  let mut todo := targets
  let mut seen : NameSet := {}
  let mut axs : NameSet := {}
  while !todo.isEmpty do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throw (IO.userError s!"Missing dependency {n}")
    if let .axiomInfo _ := ci then
      unless [`propext, `Classical.choice, `Quot.sound].contains n do
        throw (IO.userError s!"Unexpected axiom {n}")
      axs := axs.insert n
    for d in ci.getUsedConstantsAsSet do
      unless seen.contains d do todo := d :: todo
  IO.println s!"Dependency graph has {seen.toList.length} constants"
  IO.println s!"Axioms of the targets together: {axs.toList}"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Pass the path to QUE.olean")
  Lean.initSearchPath (← Lean.findSysroot)
  let (md, region) ← Lean.readModuleData file
  for i in md.imports do
    unless i.module == `Init || (`Mathlib).isPrefixOf i.module do
      throw (IO.userError s!"Unexpected direct import {i.module}")
  IO.println s!"Reading {md.imports.size} permitted direct imports"
  let env ← Lean.importModules md.imports {} (trustLevel := 0)
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut thms := 0
  let mut skipped := 0
  for ci in md.constants do
    if let .axiomInfo _ := ci then
      throw (IO.userError s!"Local axiom {ci.name}")
    if ci.type.hasSorry || ci.value?.any (fun v => v.hasSorry) then
      throw (IO.userError s!"Proof placeholder in {ci.name}")
    if ci.isUnsafe || ci.isPartial then skipped := skipped + 1
    if let .thmInfo _ := ci then thms := thms + 1
    decls := decls.insert ci.name ci
  for goal in targets do
    if env.contains goal then throw (IO.userError s!"Target already imported {goal}")
    let some (.thmInfo _) := decls[goal]? | throw (IO.userError s!"Not a theorem {goal}")
  IO.println s!"Module declarations {decls.size}, theorems {thms}, unsafe or partial {skipped}"
  (← IO.getStdout).flush
  -- Replayed constants live in the kernel's extension of the imported map.
  let checked := (← Lean.Environment.replay decls env).toKernelEnv
  for goal in targets do
    let some (.thmInfo _) := checked.find? goal | throw (IO.userError s!"Missing {goal}")
    IO.println s!"Kernel accepted {goal}"
  inspectDependencies checked
  IO.println "Replay complete"
  let _ := region
