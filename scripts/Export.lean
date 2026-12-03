import LeanExport.Basic

open Lean

def main (args : List String) : IO Unit := do
  if args.isEmpty then
    throw (IO.userError "Expected at least one Lake module to export")
  initSearchPath (← findSysroot)
  let modules := args.map String.toName
  let env ← importModules (modules.toArray.map fun name => { module := name }) {}
  let mut declarations := []
  for name in modules do
    let some index := env.getModuleIdx? name
      | throw (IO.userError s!"Module {name} was not loaded")
    let constants := env.constants.toList.filterMap fun (constant, _) =>
      if !constant.isInternal && env.getModuleIdxFor? constant == some index then
        some constant
      else none
    if constants.isEmpty then
      throw (IO.userError s!"Module {name} has no declarations")
    declarations := constants ++ declarations
  -- The exporter recursively includes the dependencies of every selected declaration.
  LeanExport.dumpEnv env (some declarations)
