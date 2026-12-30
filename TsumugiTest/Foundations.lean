import Tsumugi.Audit

/-! Check the constructive entry points without loading classical adapters. -/

namespace TsumugiTest.Foundations
open Tsumugi Tsumugi.SetTheory Tsumugi.Game

run_cmd do
  if let .error msg := (TsumugiTactic.Consequences.requireAllRules (← Lean.getEnv)) then
    throwError msg

#tsumugi_check ZF.logic []
#tsumugi_check IZF []
#tsumugi_check CZF []
#tsumugi_check Collection.strong []
#tsumugi_check IZF.replacement []
#tsumugi_check CZF.replacement []
#tsumugi_check IZF.toZF []
#tsumugi_check IZF.toCZF []
#tsumugi_check IZF.formulaEM_of_bounded []
#tsumugi_check setInduction_of_wellFounded []
#tsumugi_check foundation_iff_formulaEM []
#tsumugi_check foundation_iff_boundedFormulaEM []
#tsumugi_check em_of_external_separation []
#tsumugi_check em_of_truth_representation []
#tsumugi_check BaireCode.lpo_of_bounded [propext]
#tsumugi_check Worlds.lpo [propext]
#tsumugi_check LReal.lpo
#tsumugi_check truthRepresentation_of_external_separation []
#tsumugi_check AC.toEMAt [propext, Quot.sound]
#tsumugi_check RealCut.stableZero_iff_em [propext, Quot.sound]
#tsumugi_check RealCut.zeroCases_iff_em [propext, Quot.sound]
#tsumugi_check leastNat_iff_em []
#tsumugi_check detOnRequests_to_wem
#tsumugi_check detOnRequests_to_lpo
#tsumugi_check detOnFinite_to_em

example (_P : Prop) : True := by
  fail_if_success have _ := (inferInstance : Decidable _P)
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
theorem noCodingBridge (_c : BaireCode E) (_z : ZF E M) : True := trivial
theorem unrepresented (_c : BaireCode E) (_z : ZF F (UniverseClass U)) : True := trivial
theorem otherDomain (_z : ZF E M) (_s : ExternalSeparation E N) : True := trivial
theorem otherRelation (_z : ZF E M) (_s : TruthRepresentation F M) : True := trivial
theorem withReg (_z : IZF E M) (_r : Foundation E M) : True := trivial
theorem withBounded (_z : CZF E M) (_r : Foundation E M) : True := trivial
theorem least (_h : ∀ P : Nat → Prop, (∃ n, P n) → ∃ m, IsLeastNat P m) : True := trivial
theorem stable (_s : StableZero RealCut) : True := trivial
theorem allLines (K : Type) [CommRing K] [IsField K]
    (_dim : ∀ S : Subspace K (Fin 1 → K), ∃ n, S.HasDimension n) : True := trivial
theorem allLocated (_h : ∀ x : RealCut, x.Located) : True := trivial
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
#tsumugi_consequences IZF.formulaEM_of_bounded [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences withReg [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences withBounded [BoundedFormulaEM]
#tsumugi_consequences mixed [EM, WEM, LPO, FormulaEM, BoundedFormulaEM]
#tsumugi_consequences represented [EM, WEM, LPO, FormulaEM, BoundedFormulaEM]
#tsumugi_consequences noCodingBridge [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences unrepresented [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences otherDomain [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences otherRelation [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences Worlds.powerGap [LPO, FormulaEM, BoundedFormulaEM]
#tsumugi_consequences Worlds.ofReflectionIn [LPO, FormulaEM, BoundedFormulaEM]
#tsumugi_consequences LReal.lpo [LPO, BoundedFormulaEM]
#tsumugi_consequences BaireCode.lpo_universe [LPO, BoundedFormulaEM]
#tsumugi_consequences BaireCode.lpo_of_bounded [LPO, BoundedFormulaEM]
#tsumugi_consequences UniqueChoice.ext []
#tsumugi_consequences AC.toEMAt [EM, WEM, LPO]
#tsumugi_consequences Run.toEM [EM, WEM, LPO]
#tsumugi_consequences em_of_double_negation [EM, WEM, LPO]
#tsumugi_consequences em_of_decidableEqProp [EM, WEM, LPO]
#tsumugi_consequences em_of_selector [EM, WEM, LPO]
#tsumugi_consequences em_of_nonempty_selector [EM, WEM, LPO]
#tsumugi_consequences em_of_nonempty_run [EM, WEM, LPO]
#tsumugi_consequences least [EM, WEM, LPO]
#tsumugi_consequences stable [EM, WEM, LPO]
#tsumugi_consequences allLines [EM, WEM, LPO]
#tsumugi_consequences allLocated [EM, WEM, LPO]
#tsumugi_consequences generic []
#tsumugi_consequences arbitrary []
#tsumugi_consequences localDecisions [EM, WEM, LPO]
#tsumugi_consequences rawEM [EM, WEM, LPO]
#tsumugi_consequences finite [EM, WEM, LPO]
#tsumugi_consequences requests [WEM, LPO]
#tsumugi_consequences otherGame []
#tsumugi_consequences allNormals [EM, WEM, LPO]
#tsumugi_consequences leastNat_iff_em []

-- A single scan missed the full principle even with induction.
theorem individual (_e : EmptySetExists E M) (_p : Pairing E M) (_s : Separation E M)
    (_i : SetInduction E M) (_b : BoundedFormulaEM E M) : True := trivial
theorem reordered (_b : BoundedFormulaEM E M) (_s : Separation E M) (_p : Pairing E M)
    (_e : EmptySetExists E M) : True := trivial
theorem nested (_h : (Pairing E M ∧ EmptySetExists E M) ∧
    (BoundedFormulaEM E M ∧ Separation E M)) : True := trivial
theorem restricted (_e : EmptySetExists E M) (_p : Pairing E M) (_s : BoundedSeparation E M)
    (_i : SetInduction E M) (_b : BoundedFormulaEM E M) : True := trivial
theorem differentClass (_e : EmptySetExists E M) (_p : Pairing E M) (_s : Separation E N)
    (_b : BoundedFormulaEM E M) : True := trivial
theorem differentRel (_e : EmptySetExists E M) (_p : Pairing E M) (_s : Separation E M)
    (_b : BoundedFormulaEM F M) : True := trivial
theorem manyModels (_z : ZF E N) (_z' : ZF E M) (_s : TruthRepresentation E M) : True := trivial
theorem extraSep (_z : CZF E M) (_s : Separation E M) (_b : BoundedFormulaEM E M) : True := trivial
theorem bundled (_h : True ∧ (True ∧ (∀ P : Prop, P ∨ ¬ P))) : True := trivial
theorem conditional (P : Prop) (_h : P → EM) : True := trivial
theorem disjunction (_h : EM ∨ True) : True := trivial
theorem legacy (_z : Compat.ZF E M) : True := trivial
theorem cut [DecidableEq RealCut] : True := trivial
theorem arbitraryEq (K : Type) [DecidableEq K] : True := trivial

#tsumugi_check formulaEM_of_mem []
#tsumugi_check mem_of_empty_pair []
#tsumugi_check RealCut.em_of_decidableEq [propext, Quot.sound]
#tsumugi_consequences formulaEM_of_mem [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences individual [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences reordered [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences nested [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences restricted [BoundedFormulaEM]
#tsumugi_consequences differentClass [BoundedFormulaEM]
#tsumugi_consequences differentRel [BoundedFormulaEM]
#tsumugi_consequences manyModels [EM, WEM, LPO, FormulaEM, BoundedFormulaEM]
#tsumugi_consequences extraSep [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences bundled [EM, WEM, LPO]
#tsumugi_consequences conditional []
#tsumugi_consequences disjunction []
#tsumugi_consequences legacy [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences cut [EM, WEM, LPO]
#tsumugi_consequences arbitraryEq []

-- Separation can encode the truth of an internal formula. Encoding
-- an arbitrary ambient proposition requires an additional bridge.
theorem external (_edge : ∃ x a, M x ∧ M a ∧ E x a)
    (_s : ExternalSeparation E M) (_b : BoundedFormulaEM E M) : True := trivial
theorem noEdge (_s : ExternalSeparation E M) (_b : BoundedFormulaEM E M) : True := trivial
theorem codes (c : BaireCode E) (_w : InnerModel E M) (_h : AllReals M c.real) : True := trivial
theorem wrongCodes (c : BaireCode E) (_w : InnerModel E N) (_h : AllReals M c.real) : True := trivial
abbrev Context (E : MembershipRel U) (M : Class U) := ZF E M ∧ ExternalSeparation E M
theorem aliasInput (_h : Context E M) : True := trivial
#tsumugi_check truthRepresentation_of_mem []
#tsumugi_check TruthRepresentation.mem []
#tsumugi_check ExternalSeparation.separation []
#tsumugi_inputs legacy [Compat.ZF]
#tsumugi_consequences external [EM, WEM, LPO, FormulaEM, BoundedFormulaEM]
#tsumugi_consequences noEdge [BoundedFormulaEM]
#tsumugi_consequences codes [LPO, FormulaEM, BoundedFormulaEM]
#tsumugi_consequences wrongCodes [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences aliasInput [EM, WEM, LPO, FormulaEM, BoundedFormulaEM]

abbrev CutDecisions := DecidableEq RealCut
theorem decisionAlias (_d : CutDecisions) : True := trivial
theorem explicitDecisions (_d : ∀ a b : RealCut, Decidable (a = b)) : True := trivial
theorem explicitProp (_d : ∀ a b : Prop, Decidable (a = b)) : True := trivial
#tsumugi_consequences decisionAlias [EM, WEM, LPO]
#tsumugi_consequences explicitDecisions [EM, WEM, LPO]
#tsumugi_consequences explicitProp [EM, WEM, LPO]

/- A three-object relation, with o ∈ s ∈ a and o ∈ a iff P.
Accessibility is unconditional. Minimality for a must decide P. -/
namespace Three

inductive Obj where
  | o
  | s
  | a

def edge (P : Prop) (x y : Obj) : Prop :=
  Obj.casesOn (motive := fun _ => Prop) y False
    (Obj.casesOn (motive := fun _ => Prop) x True False False)
    (Obj.casesOn (motive := fun _ => Prop) x P True False)

theorem accessible (P : Prop) : _root_.WellFounded (edge P) := by
  have ho : Acc (edge P) .o := .intro _ fun _ h => False.elim h
  have hs : Acc (edge P) .s := by
    refine .intro _ ?_
    intro y h
    cases y
    · exact ho
    · exact False.elim h
    · exact False.elim h
  constructor
  intro x
  cases x
  · exact ho
  · exact hs
  · refine .intro _ ?_
    intro y h
    cases y
    · exact ho
    · exact hs
    · exact False.elim h

theorem induction_schema (P : Prop) : SetInduction (edge P) (UniverseClass Obj) :=
  setInduction_of_wellFounded (accessible P)

theorem regularity (P : Prop) : Foundation (edge P) (UniverseClass Obj) ↔ P ∨ ¬ P := by
  constructor
  · intro reg
    obtain ⟨m, _, hm, minimal⟩ := reg .a trivial ⟨.s, trivial, trivial⟩
    cases m
    · exact .inl hm
    · exact .inr fun hp => minimal .o trivial hp trivial
    · exact False.elim hm
  · rintro dec x _ ⟨y, _, h⟩
    cases x
    · exact False.elim h
    · exact ⟨.o, trivial, trivial, fun _ _ _ k => k⟩
    · rcases dec with yes | no
      · exact ⟨.o, trivial, yes, fun _ _ _ k => k⟩
      · refine ⟨.s, trivial, trivial, ?_⟩
        intro z _ za zs
        cases z
        · exact no za
        · exact zs
        · exact zs

theorem em_of_upgrade
    (upgrade : ∀ E : MembershipRel Obj, _root_.WellFounded E →
      SetInduction E (UniverseClass Obj) → Foundation E (UniverseClass Obj)) : EM :=
  fun P => (regularity P).mp (upgrade _ (accessible P) (induction_schema P))

#tsumugi_check accessible []
#tsumugi_check induction_schema []
#tsumugi_check regularity []
#tsumugi_check em_of_upgrade []

end Three
end TsumugiTest.Foundations
