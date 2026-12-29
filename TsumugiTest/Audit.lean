import TsumugiTest.AuditFixture
import TsumugiTest.Tactic
import Tsumugi.Game
import Tsumugi.SetTheory
import Tsumugi.Order.AccGraph

/-! The expected results hold whether or not Lean has fixed the imported
summary. Check both graph algorithms against a known dependency. -/
open Lean Tsumugi Tsumugi.Game Tsumugi.SetTheory TsumugiTest.AuditFixture

#tsumugi_check one [Classical.choice]
#tsumugi_check two [Classical.choice]

example : Child₁ := by
  fail_if_success ts_guard (exact Child₁.mk)
  exact Child₁.mk

example : Child₂ := by
  fail_if_success ts_guard! (exact Child₂.mk)
  exact Child₂.mk

run_cmd do
  let env ← getEnv
  let roots := #[``one, ``two, ``Parent, ``Child₁.mk, ``Child₂.link]
  let idx ← ofExcept (TsumugiTactic.Dependencies.index env roots)
  let reversed ← ofExcept (TsumugiTactic.Dependencies.index env roots.reverse)
  for n in roots do
    let actual ← ofExcept (idx.get n)
    unless actual == #[``Classical.choice] && actual == (← ofExcept (reversed.get n)) &&
        actual == (← TsumugiTactic.directAxioms n) do
      throwError "Lost dependency in cycle at {n}"
    if (← collectAxioms n) != actual then
      logInfo m!"Negative control {n}: recovered Classical.choice omitted by Lean."
  if (idx.get `NoSuchDeclaration).isOk ||
      (TsumugiTactic.Dependencies.reachable env #[`NoSuchDeclaration]).isOk then
    throwError "Missing declarations must fail the audit"

/-- error: TsumugiTest.AuditFixture.one depends on [Classical.choice] outside [propext, Quot.sound]. Run #tsumugi_audit TsumugiTest.AuditFixture.one -/
#guard_msgs (whitespace := lax) in
#tsumugi_check one

#tsumugi_inputs TsumugiTest.Tactic.borrow [EM]
#tsumugi_inputs TsumugiTest.Tactic.splitLocal [Decidable]
#tsumugi_inputs EM.decidable [EM, UniqueChoice]
#tsumugi_inputs Tsumugi.WellFounded.fix_eq [UniqueChoice]
#tsumugi_inputs Tsumugi.WellFounded.Graph.hasUnique_direct []
#tsumugi_inputs Game.determined_request_iff []
#tsumugi_inputs Game.chooseOfDeterminedStable [Determined]
#tsumugi_inputs Game.chooseOfDetermined [EM, Determined]
#tsumugi_inputs Game.adToCountableChoice [AD]
#tsumugi_inputs Worlds.powerGap [BaireCode, Worlds]
#tsumugi_inputs Worlds.ofLevelDefinition [BaireCode, ZFC, Constructible.LevelDefinition,
  Constructible.GraphReflection, InternalADIn]
#tsumugi_inputs Worlds.ofReflectionIn [BaireCode, ZFC, Constructible.Reflection, InternalADIn]
#tsumugi_inputs Worlds.ofReflection [BaireCode, EM, ZFC, Constructible.Reflection, InternalAD]

/-- error: Tsumugi.EM.decidable: expected named inputs [], found [Tsumugi.EM, Tsumugi.UniqueChoice] -/
#guard_msgs (whitespace := lax) in
#tsumugi_inputs EM.decidable []

-- Keep an actual call with a structured input so field projection is tested.
#tsumugi_audit Worlds.powerGap
