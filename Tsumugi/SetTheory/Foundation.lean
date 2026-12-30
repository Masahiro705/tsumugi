import Tsumugi.SetTheory.Principles
import Tsumugi.Order.WellFounded
import Tsumugi.Logic.Principles

/-!
# Accessibility, internal induction and minimal elements

Only the implication from external accessibility inspects an Acc proof.
The reverse direction of the regularity test uses induction for a single
negative atomic formula and a bounded classical case split.
-/

namespace Tsumugi.SetTheory

universe u
variable {U : Type u} {E : MembershipRel U} {M : Class U}

theorem setInduction_of_wellFounded (wf : _root_.WellFounded E) : SetInduction E M := by
  intro n φ ρ _ step x
  refine Tsumugi.WellFounded.inductionProp wf
    (motive := fun z => M z → φ.Realize E M (extend z ρ)) x ?_
  exact fun z ih hz => step z hz fun y hy h => ih y h hy

/-- Separation need only be available for the test on this one pair. -/
private theorem cases_of_pair (empty : EmptySetExists E M) (pair : Pairing E M)
    (reg : Foundation E M) (P : Prop)
    (sep : ∀ s, M s → ∀ a, M a →
      ∃ b, M b ∧ ∀ x, M x → (E x b ↔ E x a ∧ (x = s ∨ P))) : P ∨ ¬ P := by
  obtain ⟨o, ho, _⟩ := empty
  obtain ⟨s, hs, single⟩ := pair o ho o ho
  obtain ⟨a, ha, two⟩ := pair o ho s hs
  obtain ⟨b, hb, test⟩ := sep s hs a ha
  have sb : E s b := (test s hs).mpr ⟨(two s hs).mpr (.inr rfl), .inl rfl⟩
  obtain ⟨m, hm, mb, least⟩ := reg b hb ⟨s, hs, sb⟩
  rcases ((test m hm).mp mb).2 with eq | hp
  · right
    intro hp
    have ob : E o b := (test o ho).mpr ⟨(two o ho).mpr (.inl rfl), .inr hp⟩
    exact least o ho ob (eq.symm ▸ (single o ho).mpr (.inl rfl))
  · exact .inl hp

private def pairTest {n : Nat} (φ : Formula n) : Formula (n+2) :=
  .disj (.eq newest newest.succ) (φ.rename fun i => i.succ.succ)

private theorem cases_of_test {n : Nat} (φ : Formula n) (ρ : Fin n → U)
    (env : InClass M ρ) (empty : EmptySetExists E M) (pair : Pairing E M)
    (reg : Foundation E M)
    (sep : ∀ σ : Fin (n+1) → U, InClass M σ → ∀ a, M a →
      ∃ b, M b ∧ ∀ x, M x → (E x b ↔ E x a ∧ (pairTest φ).Realize E M (extend x σ))) :
    φ.Realize E M ρ ∨ ¬ φ.Realize E M ρ := by
  apply cases_of_pair empty pair reg
  intro s hs a ha
  obtain ⟨b, hb, spec⟩ := sep _ (env.extend hs) a ha
  refine ⟨b, hb, fun x hx => (spec x hx).trans ?_⟩
  exact and_congr Iff.rfl (or_congr Iff.rfl
    (φ.realize_rename E M (fun i => i.succ.succ) ρ (extend x (extend s ρ)) (fun _ => rfl)))

theorem formulaEM_of_foundation (empty : EmptySetExists E M) (pair : Pairing E M)
    (sep : Separation E M) (reg : Foundation E M) : FormulaEM E M :=
  fun φ ρ env => cases_of_test φ ρ env empty pair reg (sep (pairTest φ))

theorem boundedFormulaEM_of_foundation (empty : EmptySetExists E M) (pair : Pairing E M)
    (sep : BoundedSeparation E M) (reg : Foundation E M) : BoundedFormulaEM E M := by
  intro n φ h ρ env
  have test : (pairTest φ).Bounded :=
    ⟨trivial, (φ.bounded_rename (fun i => i.succ.succ)).mpr h⟩
  exact cases_of_test φ ρ env empty pair reg (sep (pairTest φ) test)

/-- A single internal membership suffices to test arbitrary formulas by
Separation. In particular neither induction nor regularity is needed. -/
theorem formulaEM_of_mem (edge : ∃ x a, M x ∧ M a ∧ E x a)
    (sep : Separation E M) (logic : BoundedFormulaEM E M) : FormulaEM E M := by
  obtain ⟨x, a, hx, ha, xa⟩ := edge
  intro n φ ρ env
  obtain ⟨b, hb, spec⟩ := sep (φ.rename Fin.succ) ρ env a ha
  have rename := φ.realize_rename E M Fin.succ ρ (extend x ρ) (fun _ => rfl)
  have e : E x b ↔ φ.Realize E M ρ := (spec x hx).trans
    ⟨fun h => rename.mp h.2, fun h => ⟨xa, rename.mpr h⟩⟩
  have domain : InClass M (fun _ : Fin 1 => b) := fun _ => hb
  exact (or_congr e (not_congr e)).mp
    (logic (.mem newest newest.succ : Formula 2) trivial _ (domain.extend hx))

theorem mem_of_empty_pair (empty : EmptySetExists E M) (pair : Pairing E M) :
    ∃ x a, M x ∧ M a ∧ E x a := by
  obtain ⟨o, ho, _⟩ := empty
  obtain ⟨a, ha, spec⟩ := pair o ho o ho
  exact ⟨o, a, ho, ha, (spec o ho).mpr (.inl rfl)⟩

/-- The failure of minimality would make nonmembership inductive. -/
theorem foundation_of_boundedFormulaEM (ind : SetInduction E M)
    (logic : BoundedFormulaEM E M) : Foundation E M := by
  rintro a ha ⟨x, hx, xa⟩
  let test : Formula 1 := .bex newest (.ball newest.succ (.neg (.mem newest newest.succ)))
  have h : test.Bounded := ⟨trivial, trivial⟩
  have env : InClass M (fun _ : Fin 1 => a) := fun _ => ha
  rcases logic test h _ env with yes | no
  · exact yes
  · have out : ∀ z, M z → ¬ E z a := by
      refine ind (.mem newest newest.succ : Formula 2).neg _ env ?_
      intro z hz ih za
      exact no ⟨z, hz, za, fun y hy ya yz => ih y hy yz ya⟩
    exact False.elim (out x hx xa)

theorem foundation_of_formulaEM (ind : SetInduction E M) (logic : FormulaEM E M) :
    Foundation E M :=
  foundation_of_boundedFormulaEM ind logic.bounded

theorem foundation_iff_formulaEM (empty : EmptySetExists E M) (pair : Pairing E M)
    (sep : Separation E M) (ind : SetInduction E M) : Foundation E M ↔ FormulaEM E M :=
  ⟨formulaEM_of_foundation empty pair sep, foundation_of_formulaEM ind⟩

theorem foundation_iff_boundedFormulaEM (empty : EmptySetExists E M) (pair : Pairing E M)
    (sep : BoundedSeparation E M) (ind : SetInduction E M) :
    Foundation E M ↔ BoundedFormulaEM E M :=
  ⟨boundedFormulaEM_of_foundation empty pair sep, foundation_of_boundedFormulaEM ind⟩

theorem em_of_external_separation (empty : EmptySetExists E M) (pair : Pairing E M)
    (sep : ExternalSeparation E M) (reg : Foundation E M) : EM :=
  fun P => cases_of_pair empty pair reg P fun s _ => sep (fun x => x = s ∨ P)

theorem ExternalSeparation.separation (sep : ExternalSeparation E M) : Separation E M :=
  fun φ ρ _ => sep (fun x => φ.Realize E M (extend x ρ))

/-- With external predicates the same test can represent even an
arbitrary ambient proposition by a single membership. -/
theorem truthRepresentation_of_mem (edge : ∃ x a, M x ∧ M a ∧ E x a)
    (sep : ExternalSeparation E M) : TruthRepresentation E M := by
  intro P
  obtain ⟨x, a, hx, ha, xa⟩ := edge
  obtain ⟨b, hb, test⟩ := sep (fun _ => P) a ha
  exact ⟨x, b, hx, hb, (test x hx).trans ⟨And.right, fun hp => ⟨xa, hp⟩⟩⟩

theorem TruthRepresentation.mem (rep : TruthRepresentation E M) :
    ∃ x a, M x ∧ M a ∧ E x a := by
  obtain ⟨x, a, hx, ha, test⟩ := rep True
  exact ⟨x, a, hx, ha, test.mpr trivial⟩

theorem truthRepresentation_of_external_separation (empty : EmptySetExists E M)
    (pair : Pairing E M) (sep : ExternalSeparation E M) : TruthRepresentation E M :=
  truthRepresentation_of_mem (mem_of_empty_pair empty pair) sep

theorem em_of_truth_representation (logic : BoundedFormulaEM E M)
    (rep : TruthRepresentation E M) : EM := by
  intro P
  obtain ⟨x, y, hx, hy, eq⟩ := rep P
  have env : InClass M (fun _ : Fin 1 => y) := fun _ => hy
  exact (or_congr eq (not_congr eq)).mp
    (logic (.mem newest newest.succ : Formula 2) trivial _ (env.extend hx))

end Tsumugi.SetTheory
