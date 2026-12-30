import TsumugiTest.Targets
import TsumugiTest.Tactic

/-!
# Module-wide axiom policy

Keep this test outside Lean's `module` mode so that private declarations are
available. Check by **defining module**, including generated declarations and
names outside the `Tsumugi` namespace. Propagate actual axioms backwards
through the checked declarations. Compare Lean’s imported summary
separately. See `TsumugiTest.Axioms` for the exact budgets of selected results.
-/

open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let adapters := #[`Tsumugi.Logic.Classical, `Tsumugi.Game.Classical]
  -- Check the interactive policy against an independent bound. A change to
  -- the helper used by ts_guard must not silently weaken this final audit.
  let common := #[``propext, ``Quot.sound]
  unless TsumugiTactic.sharedAxioms == common do
    throwError "The tactic and library axiom policies disagree"
  let env ← getEnv
  if env.header.isModule then
    throwError "The axiom audit requires private imports. Remove the module header."
  -- Lean lists dependencies first. Track indirect imports even through modules
  -- outside the library and even when no declaration uses an adapter.
  let mut checks : Array (Name × Name × Array Name) := #[]
  let mut reachesAdapter : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let adapter := adapters.contains mod
    let tools := (`TsumugiTactic).isPrefixOf mod
    let shared := ((`Tsumugi).isPrefixOf mod && !adapter) || mod == `TsumugiTest.Tactic
    if adapter then reachesAdapter := reachesAdapter.insert mod
    for dep in data.imports do
      if reachesAdapter.contains dep.module then
        if shared || tools then
          throwError "{mod} imports an opt-in classical adapter via {dep.module}"
        reachesAdapter := reachesAdapter.insert mod
        break
    unless shared || adapter || tools do continue
    -- Lean's elaborator uses choice. Every generated mathematical declaration
    -- and every positive tactic client still has the original shared bound.
    let allowed := if adapter || tools then common.push ``Classical.choice else common
    for decl in data.constNames do
      checks := checks.push (mod, decl, allowed)
  let idx ← ofExcept (TsumugiTactic.Dependencies.index env (checks.map fun t => t.2.1))
  let mut sharedCount : Nat := 0
  let mut numericCount : Nat := 0
  for (mod, decl, allowed) in checks do
    let actual ← ofExcept (idx.get decl)
    for ax in actual do
      unless allowed.contains ax do
        throwError "{mod}: {decl} depends on {ax}. Allowed axioms: {allowed}"
    let reported ← collectAxioms decl
    unless actual == reported do
      throwError "{mod}: {decl} graph {actual}, Lean {reported}. Investigate before updating budgets."
    if allowed == common then sharedCount := sharedCount + 1
    -- Check even private mathematical definitions and adapter bodies. Tool
    -- implementations construct syntax and have their own negative fixtures.
    unless (`TsumugiTactic).isPrefixOf mod do
      Elab.Command.liftTermElabM do
        TsumugiTactic.Semantics.requireClean
          (← TsumugiTactic.Semantics.inspectDecl decl (deep := false))
      numericCount := numericCount + 1
  if sharedCount == 0 then throwError "No shared declarations checked"
  logInfo m!"Numeric policy: {numericCount} mathematical declarations checked."
  logInfo m!"Independent audit: {checks.size} declarations, {sharedCount} under the shared limit."
