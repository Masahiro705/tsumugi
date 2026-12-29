import TsumugiTest.Targets

/-!
Print a diffable report before enforcing version-specific expectations.
Run `lake build TsumugiTest.Targets` then `lake env lean scripts/AxiomReport.lean`.
The universe of declarations is determined by defining module, including
private and generated declarations. The last column is diagnostic only.
-/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut rows : Array (Name × Name) := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Tsumugi).isPrefixOf mod || (`TsumugiTactic).isPrefixOf mod then
      for name in data.constNames do rows := rows.push (mod, name)
  if rows.isEmpty then throwError "No library declarations found"
  -- Baselines for known changes in Lean's own implementations.
  for name in #[``WellFounded.fix, ``WellFounded.induction, ``Classical.em, ``funext] do
    rows := rows.push (`LeanBaseline, name)
  let idx ← ofExcept (TsumugiTactic.Dependencies.index env (rows.map Prod.snd))
  IO.println s!"# Lean {Lean.versionString}"
  IO.println "module\tdeclaration\tgraph\tcollectAxioms"
  for (mod, name) in rows.qsort (fun a b => Name.lt a.2 b.2) do
    let actual ← ofExcept (idx.get name)
    let reported ← collectAxioms name
    IO.println s!"{mod}\t{name}\t{actual}\t{reported}"
