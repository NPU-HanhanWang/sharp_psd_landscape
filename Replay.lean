import Lean.Replay
import Lean.CoreM

/-! Replay in dependency order using the kernel API used by LeanChecker.
The initial environment only contains external imports. Project modules
are read including their private parts, then added by replay one at a time.
No previously checked project environment is used to trust declarations. -/

open Lean

structure Plan where
  seen : NameSet := {}
  external : NameSet := {}
  modules : Array (Name × ModuleData) := #[]

private partial def schedule (mod : Name) (plan : Plan) : IO Plan := do
  if plan.seen.contains mod then return plan
  if !(`SharpPSD).isPrefixOf mod then
    return { plan with external := plan.external.insert mod }
  let path ← findOLean mod
  let server := OLeanLevel.server.adjustFileName path
  let priv := OLeanLevel.private.adjustFileName path
  let parts ← readModuleDataParts #[path, server, priv]
  let some (data, _) := parts.back? | throw <| IO.userError s!"Missing data for {mod}"
  let mut acc := { plan with seen := plan.seen.insert mod }
  for dep in data.imports do
    acc ← schedule dep.module acc
  return { acc with modules := acc.modules.push (mod, data) }

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let plan ← schedule `SharpPSD {}
  let imports : Array Import := plan.external.toArray.map (fun m => { module := m })
  let base ← importModules imports {}
  if base.allImportedModuleNames.any ((`SharpPSD).isPrefixOf ·) then
    throw <| IO.userError "Project module in base environment"
  let mut env := base.toKernelEnv
  let mut checked : NameSet := {}
  let mut count := 0
  let mut modules := 0
  for (mod, data) in plan.modules do
    let mut block := {}
    for name in data.constNames, ci in data.constants do
      if ci.isUnsafe || ci.isPartial || ci matches .axiomInfo _ then
        throw <| IO.userError s!"Ineligible project declaration {name}"
      -- The same auxiliary theorem can be generated in sibling modules.
      -- The kernel replay API checks duplicate signatures, just as LeanChecker does.
      if (base.find? name).isSome then throw <| IO.userError s!"Collision with dependency: {name}"
      checked := checked.insert name
      block := block.insert name ci
    if block.size != data.constants.size then throw <| IO.userError s!"Incomplete data in {mod}"
    env ← env.replay block
    for name in data.constNames do
      unless (env.find? name).isSome do throw <| IO.userError s!"Not replayed: {name}"
    IO.println s!"OK {mod} ({block.size} declarations)"
    modules := modules + 1
    count := count + block.size
  if count == 0 then throw <| IO.userError "Empty replay"
  IO.println s!"Kernel replay passed for {modules} modules including the root, {count} declaration entries, {checked.toArray.size} distinct names."
