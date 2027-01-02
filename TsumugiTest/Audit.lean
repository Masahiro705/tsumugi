import Tsumugi.Group
import Tsumugi.Analysis
import Tsumugi.RCLike
import TsumugiTest.AuditFixture
import TsumugiTest.Tactic
import Tsumugi.Game
import Tsumugi.SetTheory
import Tsumugi.Order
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

-- The proposition, the frame data and the extra logical inputs are distinct.
section
open Tsumugi.RCLike
#tsumugi_inputs IsRCLike.classification []
#tsumugi_inputs IsRCLike.iff_generators []
#tsumugi_inputs IsRCLike.reduce [IsRCLike]
#tsumugi_inputs IsReal.isRCLike [IsReal]
#tsumugi_inputs IsComplex.isRCLike [IsComplex]
#tsumugi_inputs ScalarMap.HasBasis.reduce [ScalarMap.HasBasis]
#tsumugi_inputs ScalarMap.overlap_iff []
#tsumugi_inputs IsRCLike.values [IsRCLike]
#tsumugi_inputs IsRCLike.re_exists [IsRCLike]
#tsumugi_inputs ScalarMap.HasBasis.conjAt [ScalarMap.HasBasis]
#tsumugi_inputs IsRCLike.conj_unique [IsRCLike]
#tsumugi_inputs IsRCLike.re_unique [IsRCLike, CancelDouble]
#tsumugi_inputs IsRCLike.isField [AnisotropicSumSquares, IsRCLike]
#tsumugi_inputs IsRCLike.isField_iff [IsRCLike]
#tsumugi_inputs IsRCLike.dimension [IsRCLike]
#tsumugi_inputs IsComplex.frame [IsComplex, UniqueChoice]
#tsumugi_inputs IsReal.frame [IsReal, UniqueChoice]
#tsumugi_inputs isRCLike_iff_nonempty_frame [UniqueChoice]
#tsumugi_inputs Frame.normSq_independent [Frame, Frame]
#tsumugi_inputs Frame.re_independent [Frame, Frame, CancelDouble]
#tsumugi_inputs ScalarMap.eval_change []
#tsumugi_inputs IsComplex.generator_inverse_of_repr [IsComplex]
#tsumugi_inputs IsComplex.generator_iff [IsComplex]
#tsumugi_inputs Frame.rebase [Frame, IsComplex]
#tsumugi_inputs Frame.re_agree_iff [Frame, Frame]
#tsumugi_inputs Frame.re_independent_iff [Frame, IsComplex]
#tsumugi_inputs Frame.re_independent_of_real [Frame, Frame, IsReal]
#tsumugi_inputs Frame.re_independent_of_rigid [Frame, Frame, RealPartRigid]
#tsumugi_inputs ScalarMap.chineseRemainder_unique []
#tsumugi_inputs RealPartRigid.classification [HasOrder]
#tsumugi_inputs RealPartRigid.frame_iff [Frame, IsComplex, HasOrder]
#tsumugi_inputs RealPartRigid.canonical [HasOrder, RealPartRigid]
#tsumugi_inputs RealPartRigid.localCRT [HasOrder]
#tsumugi_inputs RealPartRigid.localClassification [HasOrder]
#tsumugi_inputs RealPartRigid.iff_idempotent [HasOrder]
#tsumugi_inputs RealPartRigid.residue_iff []
#tsumugi_inputs RealPartRigid.Shift.rigid []
#tsumugi_inputs Frame.lift_flip [Frame]
#tsumugi_inputs Frame.toField [Frame]
#tsumugi_inputs HermitianForm.pythagoras []
#tsumugi_inputs HermitianForm.orthogonal_iff_pythagoras_smul [Conjugation.TraceSeparates]
#tsumugi_inputs length_graph [UniqueChoice, NonnegSqInjective]
#tsumugi_inputs nonnegSqInjective_of_cancel [StableZero]
end

#tsumugi_inputs RealCut.LocatedCut.field [EM]
#tsumugi_inputs RealCut.LocatedCut.monotoneConvergence_iff_lpo [CountableChoiceOn]
#tsumugi_inputs RealCut.LocatedCut.Cauchy.tendsto [Filter.NeBot]
#tsumugi_inputs derivWithin [UniqueDescription]
#tsumugi_inputs HasDerivWithinAt.unique [Separated, RegularApproach]
#tsumugi_inputs Real.primitive_derivWithin [UniformContinuousOn]
#tsumugi_inputs Real.description []
#tsumugi_inputs Real.intermediateValue [EM, ContinuousOn]
#tsumugi_inputs Real.intermediateValue_of_located [ContinuousOn, RealCut.LocatedCut.LocatedAbove]
#tsumugi_inputs Real.StrictMonoOn.intermediateValue [Real.StrictMonoOn, ContinuousOn]

#tsumugi_inputs GroupHom.firstIso []
#tsumugi_inputs GroupIso.inverse [UniqueDescription]
#tsumugi_inputs GroupHom.firstInverse [DecidableEq, Cover]
#tsumugi_inputs Subgroup.Normalizes.secondIso [Subgroup.Normalizes]
#tsumugi_inputs Subgroup.thirdIso [Subgroup.Normal, Subgroup.Normal]
#tsumugi_inputs Subgroup.correspondence [Subgroup.Normal]
#tsumugi_inputs Action.orbit_stabilizer []
#tsumugi_inputs Subgroup.all_normal_sizes_iff_em [HasOrder]
#tsumugi_inputs Group.order_spec [DecidableEq, HasOrder]
#tsumugi_inputs Group.cauchy [Prime, HasOrder]
#tsumugi_inputs Subgroup.sylow_exists [Prime, HasOrder]
#tsumugi_inputs Subgroup.sylow_conjugate [Subgroup.IsSylow, Subgroup.IsSylow]
#tsumugi_inputs Subgroup.sylow_count [Prime, HasOrder]
#tsumugi_inputs Listing.sylow_spec [DecidableEq, Listing, Prime]
#tsumugi_inputs Subgroup.thirdInverse [Subgroup.Normal, Subgroup.Normal]
#tsumugi_inputs Action.cayleyInverse []
#tsumugi_inputs Listing.sylow [DecidableEq, Listing, Prime]

section
open Tsumugi.Order Tsumugi.Order.Paths
#tsumugi_inputs Preorder.Complete.fixed
  [Preorder, Preorder.Complete, Preorder.Mono, Preorder.Antisymmetric]
#tsumugi_inputs Preorder.Infima.fixed
  [Preorder, Preorder.Infima, Preorder.Mono, Preorder.Antisymmetric]
#tsumugi_inputs Preorder.Complete.infima
  [Preorder, Preorder.Complete, Preorder.Antisymmetric, UniqueChoice]
#tsumugi_inputs Pred.lfp_iff [Pred.Mono]
#tsumugi_inputs Pred.gfp_iff [Pred.Mono]
#tsumugi_inputs Pred.lfp_iff_finiteStages_iff [Pred.Mono]
#tsumugi_inputs Pred.lfp_iff_finiteStages [Pred.Mono, Pred.OmegaContinuous]
#tsumugi_inputs Pred.Finitary.omegaContinuous [Pred.Finitary, Pred.Mono]
#tsumugi_inputs live_of_hasPath [HasPath]
#tsumugi_inputs hasPath_of_live [DC, Live]
#tsumugi_inputs live_graph_iff_hasPath []
#tsumugi_inputs extractOfUniqueChoice [UniqueChoice]
#tsumugi_inputs graph_live_of_not_stops []
#tsumugi_inputs graph_cases [DecidablePred, LPO]
#tsumugi_inputs stops_or_hasPath [EM, DC]
#tsumugi_inputs stops_or_hasPath_iff []
end
