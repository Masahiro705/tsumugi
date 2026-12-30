import Tsumugi.Algebra.RealCuts

namespace TsumugiTest.RealCuts
open Tsumugi
open Tsumugi.RealCut

theorem excludes_endpoint (a : Rational) : a ∉ ofRat a := Rational.lt_irrefl a

theorem negative_excludes_endpoint (a : Rational) : -a ∉ -ofRat a := by
  rw [← ofRat_neg]
  exact excludes_endpoint _

example (a b : Rational) : ofRat a < ofRat b ↔ a < b := ofRat_lt
example (a b : Rational) : ofRat a + ofRat b = ofRat (a+b) := (ofRat_add a b).symm

example (x y : RealCut) (h : x < y) : ∃ r : Rational, x < ofRat r ∧ ofRat r < y :=
  exists_rat_between h

example (S : RealCut → Prop) (hne : ∃ x, S x) (hb : ∃ u, UpperBound S u) :
    HasUnique (IsLUB S) := hasUnique_lub S hne hb

example (x : RealCut) : ¬ supremum.Graph (fun _ => False) x :=
  fun h => no_empty_lub x (supremum_graph.mp h).2

example (x : RealCut) : ¬ supremum.Graph (fun _ => True) x :=
  fun h => no_universal_upper_bound x (supremum_graph.mp h).2.1

theorem union_open_rays (a : Rational) :
    IsLUB (fun x => ∃ b : Rational, b < a ∧ x = ofRat b) (ofRat a) :=
  isLUB_rationals (ofRat a)

example (x : RealCut) (hx : x.Located) : x + -x = 0 := hx.add_neg_eq

theorem located_cancel (x y : LocatedCut) : -x + (x + y) = y := neg_add_cancel_left x y

theorem cancel_with_em (em : EM) (x y : RealCut) : -x + (x + y) = y := by
  letI := RealCut.additiveGroup em
  exact neg_add_cancel_left x y

example : (∀ x : RealCut, ∃ y, x+y = 0) ↔ EM := all_invertible_iff_em
example : LocatedSup ↔ EM := locatedSup_iff_em

/-- Every open ray ending at a positive rational contains 0, but the
infimum of these cuts excludes 0. This catches a raw-intersection bug. -/
theorem inf_excludes_zero :
    let S : RealCut → Prop := fun x => ∃ a : Rational, 0 < a ∧ x = ofRat a
    (∀ x, S x → (0 : Rational) ∈ x) ∧ IsGLB S 0 ∧ (0 : Rational) ∉ (0 : RealCut) := by
  intro S
  have hne : ∃ x, S x := ⟨ofRat 1, 1, by decide, rfl⟩
  have hb : LowerBound S 0 := by
    rintro _ ⟨a,ha,rfl⟩
    exact ofRat_le.mpr (Rational.lt_iff.mp ha).1
  have eq : inf S hne ⟨0,hb⟩ = 0 := by
    apply le_antisymm _ ((isGLB_inf S hne ⟨0,hb⟩).2 0 hb)
    intro p hp
    obtain ⟨q,hq,h⟩ := mem_inf.mp hp
    have kn : ¬ 0 < q := fun e => Rational.lt_irrefl q (h (ofRat q) ⟨q,e,rfl⟩)
    exact Rational.lt_of_lt_of_le hq (Rational.le_of_not_lt kn)
  refine ⟨?_, eq ▸ isGLB_inf S hne ⟨0,hb⟩, excludes_endpoint 0⟩
  rintro _ ⟨_,ha,rfl⟩
  exact ha

end TsumugiTest.RealCuts
