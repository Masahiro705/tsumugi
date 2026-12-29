import TsumugiTest.Examples
import TsumugiTest.Applications
import TsumugiTest.SetTheory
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
  -- Shared set theory has no classical adapter. In particular the
  -- outer choice principle in Worlds is part of the model hypotheses.
  check #[] #[
    ``SetTheory.Formula.Realize, ``SetTheory.Formula.absolute,
    ``SetTheory.Formula.realize_congr, ``SetTheory.Formula.realize_subtype,
    ``SetTheory.Formula.realize_over, ``SetTheory.ZF, ``SetTheory.ZFC,
    ``SetTheory.InnerModel, ``SetTheory.IsPower.trace, ``SetTheory.ZF.definableSubset,
    ``SetTheory.Constructible, ``SetTheory.Constructible.level_unique_iff,
    ``SetTheory.Constructible.level_succ, ``SetTheory.Constructible.level_limit,
    ``SetTheory.Constructible.ordinals, ``SetTheory.Constructible.bounded_separation,
    ``SetTheory.Constructible.innerModel, ``SetTheory.Constructible.Reflection.remainder,
    ``SetTheory.BaireCode, ``SetTheory.InternalAD, ``SetTheory.InternalAD.restrict_same,
    ``SetTheory.InternalAD.determined_of_definition, ``SetTheory.InternalAD.parameters_escape,
    ``SetTheory.LReal.allReals, ``SetTheory.Worlds, ``SetTheory.Worlds.model,
    ``SetTheory.Worlds.ofRemainder, ``SetTheory.Worlds.ofReflection,
    ``TsumugiTest.SetTheory.Sample.innerAD]
  check #[``propext] #[
    ``SetTheory.History.encode_decode, ``SetTheory.History.decode_encode,
    ``SetTheory.bit_merge, ``SetTheory.PartitionGame.undetermined,
    ``SetTheory.BaireCode.partition, ``SetTheory.LReal.partition_mem]
  check #[``propext, ``Quot.sound] #[
    ``SetTheory.Constructible.level_unique, ``SetTheory.internalAD_iff,
    ``SetTheory.BaireCode.undetermined_of_ac, ``SetTheory.BaireCode.not_ac_of_ad,
    ``SetTheory.LReal.not_ac, ``SetTheory.Worlds.detOn, ``SetTheory.Worlds.sharedPartition,
    ``SetTheory.Worlds.missingPayoff, ``SetTheory.Worlds.powerGap,
    ``SetTheory.Worlds.notAC, ``SetTheory.Worlds.notAD, ``SetTheory.Worlds.outerPowerOutside,
    ``TsumugiTest.SetTheory.Sample.fromSection, ``TsumugiTest.SetTheory.twoDomains]
  check #[``propext, ``Quot.sound, ``Classical.choice] #[``TsumugiTest.standardDomains]
