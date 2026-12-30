import Tsumugi
import Tsumugi.SetTheory
import Tsumugi.Game
import Tsumugi.Analysis
import Tsumugi.Group
import Tsumugi.Linear
import Tsumugi.Tactic

/-! Check the constructive entry points without loading classical adapters. -/

namespace TsumugiTest.Foundations
open Tsumugi Tsumugi.SetTheory Tsumugi.Game

#tsumugi_check ZF.logic []
#tsumugi_check IZF []
#tsumugi_check CZF []
#tsumugi_check Collection.strong []
#tsumugi_check IZF.replacement []
#tsumugi_check CZF.replacement []
#tsumugi_check IZF.toZF []
#tsumugi_check setInduction_of_wellFounded []
#tsumugi_check foundation_iff_formulaEM []
#tsumugi_check foundation_iff_boundedFormulaEM []
#tsumugi_check em_of_external_separation []
#tsumugi_check em_of_truth_representation []
#tsumugi_check BaireCode.lpo_of_bounded [propext, Quot.sound]
#tsumugi_check Worlds.lpo [propext, Quot.sound]
#tsumugi_check AC.toEMAt [propext, Quot.sound]
#tsumugi_check RealCut.stableZero_iff_em [propext, Quot.sound]
#tsumugi_check RealCut.zeroCases_iff_em [propext, Quot.sound]
#tsumugi_check leastNat_iff_em []
#tsumugi_check detOnRequests_to_wem
#tsumugi_check detOnRequests_to_lpo
#tsumugi_check detOnFinite_to_em

example (P : Prop) : True := by
  fail_if_success have _ := (inferInstance : Decidable P)
  fail_if_success have _ := (inferInstance : DecidableEq Prop)
  fail_if_success have _ := (inferInstance : StableZero RealCut)
  fail_if_success have _ := (inferInstance : ZeroCases RealCut)
  fail_if_success have _ := (inferInstance : Nonempty Selector.{0})
  fail_if_success have _ := (inferInstance : Nonempty Run.{0})
  trivial

universe u
variable {U : Type u} {E F : MembershipRel U} {M N : Class U}

theorem mixed (_z : ZF E M) (_s : ExternalSeparation E M) : True := trivial
theorem represented (_z : ZF E M) (_s : TruthRepresentation E M) : True := trivial
theorem otherDomain (_z : ZF E M) (_s : ExternalSeparation E N) : True := trivial
theorem otherRelation (_z : ZF E M) (_s : TruthRepresentation F M) : True := trivial
theorem withReg (_z : IZF E M) (_r : Foundation E M) : True := trivial
theorem withBounded (_z : CZF E M) (_r : Foundation E M) : True := trivial
theorem least (_h : ∀ P : Nat → Prop, (∃ n, P n) → ∃ m, IsLeastNat P m) : True := trivial
theorem stable (_s : StableZero RealCut) : True := trivial
theorem generic {K : Type} [Zero K] (_s : StableZero K) : True := trivial
theorem arbitrary (P : Prop) [Decidable P] : True := trivial
theorem finite (_d : DetOn FiniteHorizon) : True := trivial
theorem requests (_d : DetOn Requests) : True := trivial
theorem otherGame (Γ : Payoff → Prop) (_d : DetOn Γ) : True := trivial
theorem localDecisions (_d : ∀ P : Prop, Decidable P) : True := trivial
theorem rawEM (_h : ∀ P : Prop, P ∨ ¬ P) : True := trivial
theorem allNormals {G : Type} [Group G] {n : Nat} (_g : HasOrder G n) {x : G} (_hx : x ≠ 1)
    (_list : ∀ H : Subgroup G, H.Normal → ∃ k, HasSize H.carrier k) : True := trivial

#tsumugi_inputs formulaEM_of_foundation [EmptySetExists, Pairing, Separation, Foundation]
#tsumugi_inputs IZF.replacement [IZF]
#tsumugi_inputs CZF.replacement [CZF]
#tsumugi_consequences IZF.replacement []
#tsumugi_consequences CZF.replacement []
#tsumugi_consequences setInduction_of_wellFounded []
#tsumugi_consequences ZF.logic [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences formulaEM_of_foundation [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences withReg [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences withBounded [BoundedFormulaEM]
#tsumugi_consequences mixed [EM, WEM, LPO, FormulaEM, BoundedFormulaEM]
#tsumugi_consequences represented [EM, WEM, LPO, FormulaEM, BoundedFormulaEM]
#tsumugi_consequences otherDomain [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences otherRelation [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences Worlds.powerGap [LPO, FormulaEM, BoundedFormulaEM]
#tsumugi_consequences Worlds.ofReflectionIn [LPO, FormulaEM, BoundedFormulaEM]
#tsumugi_consequences BaireCode.lpo_of_bounded [LPO, BoundedFormulaEM]
#tsumugi_consequences UniqueChoice.ext []
#tsumugi_consequences AC.toEMAt [EM, WEM, LPO]
#tsumugi_consequences Run.toEM [EM, WEM, LPO]
#tsumugi_consequences em_of_double_negation [EM, WEM, LPO]
#tsumugi_consequences em_of_decidableEqProp [EM, WEM, LPO]
#tsumugi_consequences least [EM, WEM, LPO]
#tsumugi_consequences stable [EM, WEM, LPO]
#tsumugi_consequences generic []
#tsumugi_consequences arbitrary []
#tsumugi_consequences localDecisions [EM, WEM, LPO]
#tsumugi_consequences rawEM [EM, WEM, LPO]
#tsumugi_consequences finite [EM, WEM, LPO]
#tsumugi_consequences requests [WEM, LPO]
#tsumugi_consequences otherGame []
#tsumugi_consequences allNormals [EM, WEM, LPO]
#tsumugi_consequences leastNat_iff_em []

end TsumugiTest.Foundations
