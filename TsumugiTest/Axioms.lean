import TsumugiTest.Order
import Tsumugi.Group
import Tsumugi.Analysis
import TsumugiTest.DirectionExamples
import TsumugiTest.Rebase
import TsumugiTest.FiniteRigid
import Tsumugi.RCLike
import TsumugiTest.Division
import TsumugiTest.PartialMap
import TsumugiTest.Examples
import TsumugiTest.Applications
import TsumugiTest.SetTheory
import Tsumugi.Game.Classical
import Lean.Elab.Command
import TsumugiTactic.Policy

/-!
# Axiom regression tests

Double backticks resolve the names at elaboration time. Check the entire set
for each declaration, including the absence of any additional dependencies.
An explicit argument such as `uc` belongs to the signature, not this set.
-/

open Lean Tsumugi Tsumugi.RCLike

set_option maxHeartbeats 0 in
run_cmd do
  let check := fun (expected names : Array Name) => do
    for name in names do
      let actual ← TsumugiTactic.directAxioms name
      unless actual == expected.qsort Name.lt do
        throwError "{name}: expected {expected}, found {actual}"
  -- Pointwise induction, path alternatives and finite tests need no axiom constants.
  check #[] #[
    ``Order.Preorder.IsInf.bounds, ``Order.Preorder.IsSup.bounds,
    ``Order.Preorder.Complete.leastFixed, ``Order.Preorder.Complete.greatestFixed,
    ``Order.Preorder.Complete.fixed, ``Order.Preorder.Infima.fixed,
    ``Order.Preorder.Infima.agree, ``Order.Preorder.nonempty_chooseInfima_iff_uniqueChoice,
    ``Order.Pred.lfp_iff, ``Order.Pred.gfp_iff,
    ``Order.Pred.lfp_induct_strong, ``Order.Pred.gfp_coinduct_strong,
    ``Order.Pred.lfp_iff_finiteStages_iff, ``Order.Pred.lfp_iff_finiteStages,
    ``Order.Pred.Finitary.omegaContinuous, ``Order.Pred.Limit.gap, ``Order.Pred.Limit.local_not_global,
    ``Order.Paths.hasPath_iff_step, ``Order.Paths.all_live_iff_hasPath_iff_dc,
    ``Order.Paths.nonempty_extract_iff_ac, ``Order.Paths.extractOfUniqueChoice,
    ``Order.Paths.DeterministicExtract.toUniqueChoice, ``Order.Paths.iterate, ``Order.Paths.iterate_spec,
    ``Order.Paths.eq_at, ``Order.Paths.live_graph_iff_hasPath, ``Order.Paths.stops_iff_lfp,
    ``Order.Paths.not_stops_iff_live_iff, ``Order.Paths.negative_cases_iff_wem,
    ``Order.Paths.all_live_of_not_stops_iff_em, ``Order.Paths.stops_or_live_iff_em,
    ``Order.Paths.stops_or_hasPath_iff, ``Order.Paths.graph_cases_iff_lpo,
    ``Order.Paths.finitary_allNext_iff, ``Order.Paths.graph_finitelyBranching_iff,
    ``Order.Paths.stops_iff_stoppedBy, ``Order.Paths.graph_live_of_not_stops,
    ``Order.Paths.graph_hasPath_iff, ``TsumugiTest.Order.no_fixed, ``TsumugiTest.Order.positive]
  check #[``Quot.sound] #[``Order.Paths.graph_iterate, ``Order.Paths.DeterministicExtract.ext]
  check #[``propext, ``Quot.sound] #[
    ``Order.Pred.lfp_eq, ``Order.Pred.gfp_eq, ``Order.Pred.antisymmetric,
    ``Order.Pred.OmegaContinuous.mono, ``TsumugiTest.Order.Fork.different]
  -- Generic calculus uses neither classical choice nor extensionality.
  check #[] #[
    ``HasDerivAt.comp, ``HasDerivWithinAt.unique, ``AdjoinI.cauchyRiemann,
    ``AdjoinI.not_hasDerivAt_conj, ``Horner.hasDerivAt, ``hasDerivWithinAt_iff_slopeLimit,
    ``hasDerivWithinAt_iff_factor, ``PartialMap.HasDerivAt.unique]
  -- Located cuts, their concrete analysis and the logical boundaries of completeness.
  check #[``propext, ``Quot.sound] #[
    ``RealCut.LocatedCut.commRing, ``RealCut.LocatedCut.mul_inv, ``RealCut.LocatedCut.sqrt_sq,
    ``RealCut.LocatedCut.Cauchy.tendsto, ``RealCut.LocatedCut.monotone_converges_iff,
    ``RealCut.LocatedCut.rationalMonotoneConvergence_iff_lpo, ``RealCut.LocatedCut.all_suprema_iff_em,
    ``RealCut.LocatedCut.monotoneConvergence_iff_lpo,
    ``Real.StrictMonoOn.intermediateValue, ``Real.intermediateValue,
    ``Complex.hasRiemannIntegral_iff, ``Complex.hasSeries_iff,
    ``Complex.riemannIntegrable_of_uniformContinuous, ``Complex.series_defined_iff,
    ``Complex.abs_add_le, ``Complex.conj_undefined, ``Real.hasSeries_invSucc_mul,
    ``Real.hasDerivAt_divide, ``Real.primitive_derivWithin, ``UniformContinuousOn.riemannIntegrable,
    ``UniformDerivativeOn.hasRiemannIntegral, ``Real.deriv_abs_undefined, ``Real.description]
  -- The definition, classification and generator criterion work over rings
  -- without any Lean axioms. Include positive and negative boundary cases.
  check #[] #[
    ``IsRCLike, ``ScalarMap.HasBasis, ``IsRCLike.classification, ``IsRCLike.reduce,
    ``ScalarMap.decompose_of_mem_span, ``ScalarMap.HasBasis.conjAt, ``IsRCLike.values, ``IsRCLike.re_exists,
    ``IsRCLike.iff_generators, ``IsRCLike.injective, ``IsReal.isRCLike, ``IsComplex.isRCLike,
    ``ScalarMap.direction_eq, ``ScalarMap.span_pair_of_products, ``ScalarMap.basis_pair_of_products,
    ``ScalarMap.length_le_one, ``ScalarMap.HasBasis.length_le_one, ``ScalarMap.one_eq_zero_of_independent,
    ``ScalarMap.hasBasis_nil_iff, ``ScalarMap.hasBasis_singleton_iff, ``ScalarMap.independent_pair_iff,
    ``ScalarMap.hasBasis_of_one_eq_zero, ``ScalarMap.overlap_iff,
    ``ScalarMap.product_of_spans, ``ScalarMap.imaginary_product,
    ``TsumugiTest.DirectionExamples.repeated_generator,
    ``TsumugiTest.DirectionExamples.independence_needed, ``TsumugiTest.DirectionExamples.spanning_needed,
    ``TsumugiTest.DirectionExamples.mixed_product_needed, ``TsumugiTest.DirectionExamples.four_not_classified,
    ``TsumugiTest.DirectionExamples.normalization_needed, ``TsumugiTest.DirectionExamples.zero_ring]
  -- Guard both the existing arithmetic and the new scalar layers.
  check #[] #[
    ``AdjoinI.instCommRing, ``AdjoinI.instField, ``AdjoinI.mul_conj, ``AdjoinI.normSq_mul,
    ``Conjugation.map_zero, ``Conjugation.map_one, ``Conjugation.map_neg, ``Cone.antisymm,
    ``Cone.antisymm_of_cancel, ``RCLike.independent_pair, ``RCLike.independent_singleton,
    ``HermitianForm.smul_left, ``HermitianForm.pythagoras, ``HermitianForm.pair_residual,
    ``HermitianForm.projectionWith_idempotent, ``HermitianForm.orthogonal_iff_pythagoras_smul,
    ``IsRe.unique, ``IsNormSq.mul, ``length_graph, ``Length.mul, ``nonnegSqInjective_of_cancel,
    ``IsRCLike.basis_cases, ``IsRCLike.isField_iff, ``IsComplex.isField_iff, ``IsRCLike.isField,
    ``Frame.traceSeparates_iff, ``IsRCLike.re_unique_zero_iff,
    ``IsRCLike.conj_unique, ``IsRCLike.normSq_unique, ``IsRCLike.re_unique,
    ``baseFrame, ``extensionFrame, ``isRCLike_iff_nonempty_frame,
    ``Frame.re_mul, ``Frame.im_mul, ``Frame.mul_conj, ``Frame.normSq_mul, ``Frame.normSq_eq_zero_iff,
    ``Frame.conj_independent, ``Frame.normSq_independent, ``Frame.re_independent, ``Frame.flip_im,
    ``Frame.le_iff, ``Frame.orthogonal_iff_two_tests, ``Frame.triangle_sq, ``Frame.toField,
    ``Frame.lift_realPart, ``Frame.realPart_lift, ``Frame.lift_flip, ``Frame.lift_independent]
  -- Explicit inverse coordinate data and the sharp real-part criterion.
  check #[] #[
    ``ScalarMap.eval_change, ``IsComplex.generator_inverse_of_repr, ``IsComplex.generator_inverse, ``IsComplex.generator_conj,
    ``eval_change_coords, ``square_coefficients, ``changeCoordinates,
    ``eval_changeCoordinates, ``changeCoordinates_eval, ``IsComplex.generator_iff,
    ``RealPartRigid, ``realPartRigid_of_cancelDouble, ``Frame.rebase, ``Frame.rebase_coords,
    ``Frame.re_agree_iff, ``Frame.re_independent_iff, ``Frame.re_independent_of_real,
    ``Frame.re_independent_of_rigid]
  -- Rigidity over finite and infinite commutative rings.
  check #[``propext] #[``ScalarMap.chineseRemainder, ``ScalarMap.chineseRemainder_unique]
  check #[] #[
    ``RealPartRigid.of_idempotent, ``RealPartRigid.ProductIso.iff_factors,
    ``RealPartRigid.Projector.split, ``RealPartRigid.Projector.kernels,
    ``RealPartRigid.descend, ``RealPartRigid.product_idempotent]
  check #[``propext] #[``RealPartRigid.residueRing, ``RealPartRigid.double_zero_cases]
  check #[``propext, ``Quot.sound] #[
    ``RealPartRigid.classification, ``RealPartRigid.iff_idempotent, ``RealPartRigid.odd_iff_cancel,
    ``RealPartRigid.idempotentPower, ``RealPartRigid.twoPrimary, ``RealPartRigid.canonical,
    ``RealPartRigid.frame_iff, ``RealPartRigid.localCRT, ``RealPartRigid.local_iff,
    ``RealPartRigid.localClassification, ``RealPartRigid.booleanCRT, ``RealPartRigid.booleanOrder,
    ``RealPartRigid.sizeClassification, ``RealPartRigid.residue_iff,
    ``RealPartRigid.Shift.unit_eq_one, ``RealPartRigid.Shift.rigid, ``RealPartRigid.Shift.infinite,
    ``RealPartRigid.Shift.obstruction, ``RealPartRigid.Shift.no_product]
  check #[``propext] #[
    ``TsumugiTest.Rebase.z4_real_part_changes, ``TsumugiTest.Rebase.z4_not_rigid,
    ``TsumugiTest.Rebase.z4_other_axis, ``TsumugiTest.Rebase.z4_trace_ambiguous,
    ``TsumugiTest.Rebase.z6_rigid, ``TsumugiTest.Rebase.z6_re_independent,
    ``TsumugiTest.Rebase.z6_not_cancelDouble, ``TsumugiTest.Rebase.z6_trace_ambiguous,
    ``TsumugiTest.Rebase.z15_rigid, ``TsumugiTest.Rebase.z15_other_sign,
    ``TsumugiTest.Rebase.z15_trace_unique,
    ``TsumugiTest.Rebase.z15_real_part_agrees]
  check #[``propext, ``Quot.sound] #[
    ``IsRCLike.dimension, ``HermitianForm.dot, ``gaussian_triangle, ``gaussian_one_add_i_no_length]
  check #[``propext] #[
    ``Division.natDivMod_spec, ``Division.emod_lt_abs, ``Division.intDivMod_spec,
    ``Division.natExactDiv_graph_iff, ``Division.intExactDiv_graph_iff,
    ``Division.natExactDiv?_eq_some_iff, ``Division.intExactDiv?_eq_some_iff,
    ``Division.natExactDiv?_eq_none_iff, ``Division.intExactDiv?_eq_none_iff]
  check #[] #[
    ``Division.natDivMod, ``Division.intDivMod,
    ``Division.natExactDiv, ``Division.intExactDiv, ``Division.natExactDiv?, ``Division.intExactDiv?,
    ``Division.natDivMod?, ``Division.intDivMod?,
    ``Division.natDivMod?_eq_none_iff, ``Division.intDivMod?_eq_none_iff,
    ``Division.natDivMod?_eq_some_iff, ``Division.intDivMod?_eq_some_iff,
    ``PartialMap, ``PartialMap.Graph, ``PartialMap.defined_iff, ``PartialMap.graph_comp,
    ``PartialMap.value?_eq_some_iff, ``PartialMap.value?_eq_none_iff,
    ``PartialMap.ofUnique, ``PartialMap.graph_ofUnique,
    ``HasUnique, ``UniqueChoice, ``UniqueChoice.witness, ``UniqueChoice.choose,
    ``UniqueChoice.choose_spec, ``UniqueChoice.choose_eq, ``UniqueChoice.ofWitness,
    ``UniqueChoice.chooseFn, ``UniqueChoice.chooseFn_spec,
    ``Tsumugi.WellFounded.inductionProp, ``Tsumugi.WellFounded.Graph,
    ``Tsumugi.WellFounded.Graph.of_eq, ``Tsumugi.WellFounded.Graph.accessible,
    ``Tsumugi.WellFounded.Graph.of_acc, ``Tsumugi.WellFounded.Graph.exists_iff_acc,
    ``AccRec.fix_spec,
    ``AccRec.atAcc, ``AccRec.atAcc_intro, ``AccRec.fix, ``AccRec.fix_eq,
    ``TsumugiTest.inverse, ``TsumugiTest.left_inverse, ``TsumugiTest.right_inverse,
    ``TsumugiTest.lastStep]
  check #[``Quot.sound] #[
    ``Tsumugi.WellFounded.Graph.unique, ``Tsumugi.WellFounded.Graph.hasUnique,
    ``Tsumugi.WellFounded.fix, ``Tsumugi.WellFounded.fix_spec, ``Tsumugi.WellFounded.fix_eq,
    ``Tsumugi.WellFounded.fix_unique, ``Tsumugi.WellFounded.fix_independent,
    ``Tsumugi.WellFounded.Graph.hasUnique_iff_acc, ``Tsumugi.WellFounded.Graph.hasUnique_direct,
    ``AccRec.fix_unique, ``Tsumugi.WellFounded.fix_eq_accRec, ``TsumugiTest.last_eq_direct,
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
    ``Game.hist_append, ``Game.responseHistory, ``Game.responseHistory_eq_hist,
    ``Game.response, ``Game.response_unique, ``TsumugiTest.response_agrees_causal,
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
    ``Game.determined_request_iff, ``Game.chooseOfDeterminedStable, ``Game.determinedOfAnswers,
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
    ``SetTheory.InternalADIn, ``SetTheory.internalADIn_iff_of_transitive,
    ``SetTheory.payoffsIn_iff_of_transitive, ``SetTheory.Replacement.separation_of_logic,
    ``SetTheory.Constructible.Represented.power_iff, ``SetTheory.Constructible.Reflection.innerModel,
    ``SetTheory.Worlds.ofReflectionIn, ``SetTheory.BaireCode.seed_bound,
    ``SetTheory.Constructible.LevelDefinition.represented, ``SetTheory.Constructible.LevelDefinition.bounded,
    ``SetTheory.LReal.innerModel_of_definition, ``SetTheory.Worlds.ofLevelDefinition,
    ``SetTheory.Worlds.adIn, ``SetTheory.Formula.Realize, ``SetTheory.Formula.absolute,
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
    ``TsumugiTest.SetTheory.Sample.innerAD,
    ``TsumugiTest.SetTheory.Nontransitive.M, ``TsumugiTest.SetTheory.Nontransitive.edge]
  check #[``propext] #[
    ``SetTheory.History.encode_decode, ``SetTheory.History.decode_encode,
    ``SetTheory.bit_merge, ``SetTheory.PartitionGame.undetermined,
    ``SetTheory.BaireCode.partition, ``SetTheory.LReal.partition_mem]
  check #[``propext, ``Quot.sound] #[
    ``SetTheory.internalADIn_iff, ``TsumugiTest.SetTheory.Nontransitive.fromSection,
    ``SetTheory.Worlds.sharedPartition_spec, ``SetTheory.Constructible.level_unique, ``SetTheory.internalAD_iff,
    ``SetTheory.BaireCode.undetermined_of_ac, ``SetTheory.BaireCode.not_ac_of_ad,
    ``SetTheory.LReal.not_ac, ``SetTheory.Worlds.detOn, ``SetTheory.Worlds.sharedPartition,
    ``SetTheory.Worlds.missingPayoff, ``SetTheory.Worlds.powerGap,
    ``SetTheory.Worlds.notAC, ``SetTheory.Worlds.notAD, ``SetTheory.Worlds.outerPowerOutside,
    ``TsumugiTest.SetTheory.Sample.fromSection, ``TsumugiTest.SetTheory.twoDomains]
  check #[``propext, ``Quot.sound, ``Classical.choice] #[``TsumugiTest.standardDomains]
  check #[] #[``Group.mul_inv, ``GroupHom.ker_normal]
  check #[``propext] #[``Prime.not_dvd_scaled_choose]
  check #[``propext, ``Quot.sound] #[
    ``Subgroup.normal_iff_mul_congr, ``GroupHom.firstIso, ``Subgroup.Normalizes.secondIso,
    ``Subgroup.thirdIso, ``Subgroup.correspondence, ``Action.orbit_stabilizer,
    ``Action.card_orbit_stabilizer, ``Subgroup.class_equation, ``Subgroup.exists_prime_power,
    ``Subgroup.sylow_exists, ``Subgroup.sylow_conjugate, ``Subgroup.sylow_count,
    ``Subgroup.isSylow_iff_maximal, ``Subgroup.all_normal_sizes_iff_em,
    ``Group.cauchy, ``Group.HasPeriod.cyclic_size, ``Group.pow_order, ``Group.order_spec,
    ``GroupHom.first_inverse_spec, ``Listing.sylow_spec, ``Listing.nodup_subgroups,
    ``Listing.mem_subgroups]
  check #[``Quot.sound] #[``Action.cayley, ``Action.cayleyInverse]
  check #[``propext, ``Quot.sound] #[
    ``Subgroup.thirdInverse, ``Subgroup.core_eq_iff, ``Action.faithful_iff_ker,
    ``Action.stabilizer_act, ``primeTest_iff, ``Listing.sylow, ``Listing.sylow_conjugate]
