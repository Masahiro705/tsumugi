import Tsumugi.Algebra.RealCuts.Sup
import Tsumugi.Algebra.RealCuts.Located

/-!
# Dedekind cuts and the exact role of excluded middle

The union of a nonempty bounded family of lower cuts always exists.
Requiring that union to be located even for families consisting only
of located cuts is equivalent to excluded middle. Likewise, requiring
*every* lower cut to have an additive inverse is equivalent to excluded
middle. Located cuts alone support an additive group constructively.

This entry point develops order, least upper bounds and additive
arithmetic. It does not install a real field instance.
-/

namespace Tsumugi.RealCut

/-- Unions of inhabited bounded families of located cuts stay located. -/
def LocatedSup : Prop :=
  ∀ (S : RealCut → Prop) (hne : ∃ x, S x) (hb : ∃ u, UpperBound S u),
    (∀ x, S x → x.Located) → (sup S hne hb).Located

/-- Use the family {0} ∪ {1 | P}. A location test between 0 and 1/2
distinguishes whether the upper endpoint 1 was included. -/
theorem locatedSup_iff_em : LocatedSup ↔ EM := by
  constructor
  · intro hs P
    let S : RealCut → Prop := fun x => x = 0 ∨ (P ∧ x = 1)
    have hne : ∃ x, S x := ⟨0, .inl rfl⟩
    have hb : ∃ u, UpperBound S u := by
      refine ⟨1, ?_⟩
      rintro x (rfl | ⟨_,rfl⟩)
      · exact ofRat_le.mpr (by decide)
      · exact le_refl _
    have hl : ∀ x, S x → x.Located := by
      rintro x (rfl | ⟨_,rfl⟩)
      · exact located_ofRat 0
      · exact located_ofRat 1
    have test := hs S hne hb hl 0 (Rational.frac 1 2 (by decide)) (by decide)
    cases test with
    | inl low =>
      obtain ⟨x,hx,h⟩ := mem_sup.mp low
      cases hx with
      | inl e => exact False.elim (Rational.lt_irrefl 0 (e ▸ h : (0 : Rational) ∈ (0 : RealCut)))
      | inr p => exact .inl p.1
    | inr high =>
      right
      intro hp
      exact high (mem_sup.mpr ⟨1, .inr ⟨hp,rfl⟩, mem_ofRat.mpr (by decide)⟩)
  · exact fun em _ _ _ _ => located em _

theorem all_located_iff_em : (∀ x : RealCut, x.Located) ↔ EM :=
  ⟨fun h => locatedSup_iff_em.mp (fun _ _ _ _ => h _), located⟩

theorem all_invertible_iff_em : (∀ x : RealCut, ∃ y, x+y = 0) ↔ EM := by
  constructor
  · intro h
    apply all_located_iff_em.mp
    intro x
    obtain ⟨_,e⟩ := h x
    exact located_of_inverse e
  · exact fun em x => ⟨-x, (located em x).add_neg_eq⟩

/-- Translation takes a supremum to the supremum of the translated
family. Membership witnesses suffice even for an unlocated translation. -/
theorem isLUB_add (S : RealCut → Prop) (hne : ∃ x, S x) (hb : ∃ u, UpperBound S u)
    (z : RealCut) :
    IsLUB (fun y => ∃ x, S x ∧ x+z = y) (sup S hne hb + z) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩
    exact add_mono ((isLUB_sup S hne hb).1 x hx) (le_refl z)
  · rintro w hw _ ⟨a,b,⟨x,hx,ha⟩,hz,rfl⟩
    exact hw (x+z) ⟨x,hx,rfl⟩ ⟨a,b,ha,hz,rfl⟩

end Tsumugi.RealCut

namespace Tsumugi.RealCut

/-- An unrestricted lower cut can encode any proposition in its equality to zero.
The anchor below −1 keeps the cut inhabited for unknown P. -/
theorem exists_zero_iff (P : Prop) : ∃ x : RealCut, (x = 0 ↔ P) := by
  let S : RealCut → Prop := fun x => x = ofRat (-1) ∨ (P ∧ x = 0)
  have ne : ∃ x, S x := ⟨_, .inl rfl⟩
  have ub : UpperBound S 0 := by
    rintro x (rfl | ⟨_, rfl⟩)
    · exact ofRat_le.mpr (by decide)
    · exact le_refl _
  let x := sup S ne ⟨0, ub⟩
  have h : IsLUB S x := isLUB_sup S ne ⟨0, ub⟩
  refine ⟨x, ?_, fun hp => le_antisymm (h.2 _ ub) (h.1 0 (.inr ⟨hp, rfl⟩))⟩
  intro eq
  have a : (-1 : Rational) ∈ x := eq.symm ▸
    (show (-1 : Rational) ∈ (0 : RealCut) from mem_ofRat.mpr (by decide))
  obtain ⟨y, hy, k⟩ := mem_sup.mp a
  rcases hy with e | hp
  · exact False.elim (Rational.lt_irrefl (-1) (e ▸ k : (-1 : Rational) ∈ ofRat (-1)))
  · exact hp.1

theorem stableZero_iff_em : StableZero RealCut ↔ EM := by
  constructor
  · intro h
    apply em_of_double_negation
    intro P nn
    obtain ⟨x, eq⟩ := exists_zero_iff P
    exact eq.mp (h.eq_zero fun no => nn fun hp => no (eq.mpr hp))
  · exact fun em => ⟨fun {_} => em.byContradiction⟩

theorem zeroCases_iff_em : ZeroCases RealCut ↔ EM :=
  ⟨fun h P => by
    obtain ⟨x, eq⟩ := exists_zero_iff P
    exact (or_congr eq (not_congr eq)).mp (h.cases_zero x),
    fun em => ⟨fun x => em (x = 0)⟩⟩

/-- Deciding equality on unrestricted lower cuts decides every proposition. -/
theorem em_of_decidableEq (d : DecidableEq RealCut) : EM :=
  zeroCases_iff_em.mp ⟨fun x => @Decidable.em (x = 0) (d x 0)⟩

end Tsumugi.RealCut
