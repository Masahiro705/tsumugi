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
  -- Report the direct dependencies entering the library at **every**
  -- offending boundary. A single imported lemma can otherwise obscure
  -- several unrelated changes behind thousands of transitive failures.
  let mut owned : NameSet := {}
  for (_, decl, _) in checks do owned := owned.insert decl
  let mut seen : NameMap NameSet := {}
  let mut failures : Array String := #[]
  let mut firstViolation : Option String := none
  for (mod, decl, allowed) in checks do
    for ax in (← ofExcept (idx.get decl)) do
      if allowed.contains ax then continue
      if firstViolation.isNone then
        firstViolation := some s!"{mod}: {decl} depends on {ax}. Allowed axioms: {allowed}"
      let some d := (env.setExporting false).checked.get.find? decl
        | throwError "Missing declaration {decl}"
      for dep in TsumugiTactic.Dependencies.refs d do
        let prior := seen.getD ax {}
        if owned.contains dep || prior.contains dep then continue
        if (← ofExcept (idx.get dep)).contains ax then
          seen := seen.insert ax (prior.insert dep)
          failures := failures.push s!"{decl} → {dep} → … → {ax}"
  if let some violation := firstViolation then
    throwError "{violation}\n{String.intercalate "\n" failures.toList}"
  let mut sharedCount : Nat := 0
  let mut numericCount : Nat := 0
  let externalPrinciples := #[``Tsumugi.EM, ``Tsumugi.WEM, ``Tsumugi.LPO]
  let mut logicalCount : Nat := 0
  for (mod, decl, allowed) in checks do
    let actual ← ofExcept (idx.get decl)
    let reported ← collectAxioms decl
    unless actual == reported do
      throwError "{mod}: {decl} graph {actual}, Lean {reported}. Investigate before updating budgets."
    if allowed == common then
      sharedCount := sharedCount + 1
      -- Check the whole signature before opening any binders. This
      -- includes anonymous spellings such as ∀ P : Prop, P ∨ ¬ P.
      let some d := env.checked.get.find? decl | throwError "Missing declaration {decl}"
      for principle in externalPrinciples do
        if Kernel.isDefEqGuarded env {} d.type (mkConst principle) then
          throwError "{mod}: {decl} supplies unconditional {principle}"
      logicalCount := logicalCount + 1
    -- Check even private mathematical definitions and adapter bodies. Tool
    -- implementations construct syntax and have their own negative fixtures.
    unless (`TsumugiTactic).isPrefixOf mod do
      Elab.Command.liftTermElabM do
        TsumugiTactic.Semantics.requireClean
          (← TsumugiTactic.Semantics.inspectDecl decl (deep := false))
      numericCount := numericCount + 1
  if sharedCount == 0 then throwError "No shared declarations checked"
  logInfo m!"Closed EM/WEM/LPO check: {logicalCount} shared signatures."
  logInfo m!"Numeric policy: {numericCount} mathematical declarations checked."
  logInfo m!"Independent audit: {checks.size} declarations, {sharedCount} under the shared limit."
