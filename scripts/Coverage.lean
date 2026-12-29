import TsumugiTest

/-!
Run from the repository root with `lake env lean scripts/Coverage.lean`.
This runs outside the Lake cache. Adding a new file without importing it
must not silently bypass the module-wide checks in TsumugiTest.Policy.
-/

open Lean

run_cmd do
  let env ← getEnv
  let mut audited : NameSet := {}
  let some policy := env.getModuleIdx? `TsumugiTest.Policy
    | throwError "The final axiom policy was not built"
  unless env.header.moduleData[policy.toNat]!.imports.any (·.module == `TsumugiTest.Targets) do
    throwError "The policy must import the same targets as the version report"
  let mut pending := #[`TsumugiTest.Targets]
  while let some mod := pending.back? do
    pending := pending.pop
    if audited.contains mod then continue
    audited := audited.insert mod
    let some idx := env.getModuleIdx? mod
      | throwError "Expected {mod} in the test build"
    for dep in env.header.moduleData[idx.toNat]!.imports do
      if (`Tsumugi).isPrefixOf dep.module || (`TsumugiTactic).isPrefixOf dep.module then
        pending := pending.push dep.module
  let mut checked : Nat := 0
  for folder in ["Tsumugi", "TsumugiTactic", "TsumugiTest"] do
    let dir : System.FilePath := folder
    let files := (← dir.walkDir).push (dir.withExtension "lean")
    for path in files do
      unless path.extension == some "lean" do continue
      let mod := (path.withExtension "").components.foldl Name.str Name.anonymous
      if folder != "TsumugiTest" && !audited.contains mod then
        throwError "{path} is missing from TsumugiTest.Targets. Import it via its library entry point."
      if (env.getModuleIdx? mod).isNone then
        throwError "{path} is missing from the TsumugiTest build."
      checked := checked + 1
  logInfo m!"Coverage OK: {checked} source and test modules."
