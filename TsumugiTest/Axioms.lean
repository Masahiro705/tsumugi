import TsumugiTest.Examples
import TsumugiTest.Applications
import Tsumugi.Game.Classical
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Axiom regression tests

Double backticks resolve the names at elaboration time. Check the entire set
for each declaration, including the absence of any additional dependencies.
An explicit argument such as `uc` belongs to the signature, not this set.
-/

open Lean Tsumugi

run_cmd do
  let check := fun (expected names : Array Name) => do
    for name in names do
      let actual ← collectAxioms name
      unless actual == expected.qsort Name.lt do
        throwError "{name}: expected {expected}, found {actual}"
  check #[] #[
    ``HasUnique, ``UniqueChoice, ``UniqueChoice.witness, ``UniqueChoice.choose,
    ``UniqueChoice.choose_spec, ``UniqueChoice.choose_eq, ``UniqueChoice.ofWitness,
    ``UniqueChoice.chooseFn, ``UniqueChoice.chooseFn_spec,
    ``Tsumugi.WellFounded.inductionProp, ``Tsumugi.WellFounded.Graph,
    ``Tsumugi.WellFounded.Graph.of_eq,
    ``AccRec.atAcc, ``AccRec.atAcc_intro, ``AccRec.fix, ``AccRec.fix_eq,
    ``TsumugiTest.inverse, ``TsumugiTest.left_inverse, ``TsumugiTest.right_inverse,
    ``TsumugiTest.lastStep]
  check #[``Quot.sound] #[
    ``Tsumugi.WellFounded.Graph.unique, ``Tsumugi.WellFounded.Graph.hasUnique,
    ``Tsumugi.WellFounded.fix, ``Tsumugi.WellFounded.fix_spec, ``Tsumugi.WellFounded.fix_eq,
    ``Tsumugi.WellFounded.fix_unique, ``Tsumugi.WellFounded.fix_independent,
    ``TsumugiTest.agrees_direct, ``TsumugiTest.last_eq]
  check #[``Classical.choice] #[``UniqueChoice.ofClassical]
  check #[``Classical.choice, ``Quot.sound] #[``TsumugiTest.agrees_standard]
  -- Logical hypotheses live in the type. These declarations should not
  -- gain even an extensionality dependency through an implementation detail.
  check #[] #[
    ``EM, ``AC, ``DC, ``CountableChoice, ``Selector, ``Run,
    ``EM.byContradiction, ``EM.decidable, ``EM.decidableEq, ``EM.boolChoice,
    ``Selector.toUniqueChoice, ``Selector.toAC, ``Selector.toRun, ``Run.toSelector,
    ``AC.nonemptySelector, ``nonemptySelector_iff_ac,
    ``AC.select, ``AC.sectionOfQuotient, ``ac_iff_splitSurjections,
    ``AC.toDC, ``DC.toCountableChoice, ``CountableChoice.select,
    ``UniqueChoice.ofSquash, ``Squash.lift_mk, ``EM.hasLeastNat, ``UniqueChoice.leastNat,
    ``Game.AD, ``Game.DetOn, ``Game.DetOn.mono, ``Game.adToEM, ``Game.twin,
    ``Game.detOnCylinders, ``Game.determined_constant_iff, ``Game.sectionOfAC,
    ``CountableChoiceOn, ``CountableChoiceOn.ofSurjection, ``CountableChoice.onType,
    ``CountableChoiceBaire, ``searchNat, ``Baire.InSequentialClosure.inClosure,
    ``Baire.closureBySequences, ``Baire.inClosure_iff,
    ``CountableChoice.toCountableChoiceBaire, ``TsumugiTest.doubleNegation,
    ``TsumugiTest.indicator_of_true, ``TsumugiTest.indicator_independent,
    ``TsumugiTest.request_unbounded, ``TsumugiTest.chooseRows]
  check #[``Quot.sound] #[
    ``UniqueChoice.ext, ``funextOfQuot, ``UniqueChoice.squash, ``Game.solveFinite, ``Game.detOnFinite_iff_em,
    ``Game.adToCountableChoice, ``Game.detOnRequests_iff, ``Game.detOnRequestsOfDC,
    ``Game.chooseOfDetermined, ``TsumugiTest.twoMoves]
  check #[``propext, ``Quot.sound] #[
    ``Baire.countableChoiceOfClosureAtZero, ``Baire.closureBySequences_iff,
    ``TsumugiTest.requests_iff_closure,
    ``predicateExt, ``AC.toEM, ``boolChoice_iff_em, ``Game.undetermined,
    ``Game.adForbidsSection, ``Game.incompatible, ``Game.outside,
    ``Game.detOnRequestsOfAC, ``Game.requestsBoundary]
  check #[``Classical.choice] #[``Selector.ofClassical, ``AC.ofClassical, ``DC.ofClassical]
  check #[``propext, ``Quot.sound, ``Classical.choice] #[
    ``EM.ofClassical, ``Game.notAD, ``Game.exists_undetermined]
