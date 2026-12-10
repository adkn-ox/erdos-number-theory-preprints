/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
SPDX-License-Identifier: Apache-2.0
Adapted from Lean 4's LeanChecker.lean by Kim Morrison and Sebastian Ullrich.
Use the compiled module’s public imports, and replay every declaration
from its most private data.
-/
import Lean.Replay
import Lean.CoreM
import Lean.Setup
import Lean.Util.Path

open Lean

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let target := `FormalConjectures.ErdosProblems.«122»
  let object ← findOLean target
  let files := #[object, OLeanLevel.server.adjustFileName object,
    OLeanLevel.private.adjustFileName object]
  let parts ← readModuleDataParts files
  let some (header, _) := parts[0]? | throw <| IO.userError "Missing exported data"
  let some (data, _) := parts[2]? | throw <| IO.userError "Missing private data"
  unless header.isModule do throw <| IO.userError "Expected a Lean module"
  unless data.constNames.contains `Erdos122.erdos_122 do
    throw <| IO.userError "The target theorem is missing from this module"
  let setup ← ModuleSetup.load ".lake/build/ir/FormalConjectures/ErdosProblems/122.setup.json"
  unless setup.name == target && setup.isModule do
    throw <| IO.userError "Unexpected Lake module setup"
  let env ← importModules header.imports {} (level := .exported) (arts := setup.importArts)
  let mut decls := {}
  for name in data.constNames, info in data.constants do
    decls := decls.insert name info
  let result ← env.replay decls
  result.freeRegions
  IO.println s!"Kernel replay passed for {target}, including Erdos122.erdos_122."
