import Tsumugi.Algebra.RealCuts.Sqrt
import Tsumugi.Data.UniqueDescription

/-! Definite descriptions by membership in a unique located cut. -/

namespace Tsumugi.Real
open RealCut.LocatedCut

export RealCut.LocatedCut (ofRat ofRat_zero ofRat_one ofRat_inj ofRat_add ofRat_neg ofRat_mul
  ofRat_le ofRat_lt Apart apart_iff_exists_inv reciprocal reciprocal_graph field isField_iff
  sup2 posPart le_refl le_trans le_antisymm lt_irrefl le_of_lt lt_trans le_of_not_lt
  zero_lt_one sq_nonneg sq_eq_zero_iff mul_pos mul_nonneg sqrt sqrt_sq sqrt_nonneg
  sqrt_zero sqrt_one sqrt_eq_iff sqrt_mono sqrt_mul squareRoot squareRoot_graph)

private def ray {P : Real → Prop} (h : HasUnique P) : RealCut where
  lower p := ∃ x : Real, P x ∧ p ∈ x.val
  inhabited := by
    obtain ⟨x,hx⟩ := h.exists_witness
    obtain ⟨p,hp⟩ := x.val.inhabited
    exact ⟨p,x,hx,hp⟩
  proper := by
    obtain ⟨x,hx⟩ := h.exists_witness
    obtain ⟨p,hp⟩ := x.val.proper
    exact ⟨p,fun ⟨_,hy,k⟩ => hp (h.unique hy hx ▸ k)⟩
  downward := fun lt ⟨x,hx,k⟩ => ⟨x,hx,x.val.downward lt k⟩
  rounded := by
    rintro p ⟨x,hx,k⟩
    obtain ⟨q,hq,l⟩ := x.val.rounded k
    exact ⟨q,⟨x,hx,hq⟩,l⟩

private theorem ray_eq {P : Real → Prop} (h : HasUnique P) {x : Real} (hx : P x) :
    ray h = x.val :=
  RealCut.ext fun _ => ⟨fun ⟨_,hy,k⟩ => h.unique hy hx ▸ k, fun k => ⟨x,hx,k⟩⟩

/-- Form the ray of the unique solution. The Prop witness is used only
in proofs of properties of this explicitly given predicate. -/
def description : UniqueDescription Real where
  witness := by
    intro P h
    have loc : (ray h).Located := by
      obtain ⟨x,hx⟩ := h.exists_witness
      rw [ray_eq h hx]
      exact x.2
    refine ⟨⟨ray h,loc⟩,?_⟩
    obtain ⟨x,hx⟩ := h.exists_witness
    exact Eq.mpr (congrArg P (ext (ray_eq h hx))) hx

end Tsumugi.Real
