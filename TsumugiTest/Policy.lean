import Tsumugi
import Tsumugi.Game
import Tsumugi.SetTheory
import Tsumugi.Topology.Baire
import Tsumugi.Game.Classical
import Tsumugi.Logic.Classical
import Tsumugi.Order.AccRec
import Lean.Elab.Command
import Tsumugi.Tactic
import TsumugiTest.Tactic

/-!
# Module-wide axiom policy

Keep this test outside Lean's `module` mode so that private declarations are
available. Check by **defining module**, including generated declarations and
names outside the `Tsumugi` namespace. For each declaration, `collectAxioms`
also follows dependencies in its type and proof. The exact budgets of selected
results are tested separately in `TsumugiTest.Axioms`.
-/

open Lean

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
      let actual ← collectAxioms decl
      for ax in actual do
        unless allowed.contains ax do
          throwError "{mod}: {decl} depends on {ax}. Allowed axioms: {allowed}"
