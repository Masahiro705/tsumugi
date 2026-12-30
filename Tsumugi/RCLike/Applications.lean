import Tsumugi.RCLike.Orientation
import Tsumugi.RCLike.Hermitian

/-!
# Two tests for orthogonality

The pair of directions 1 and I suffices. Only cancellation of doubling
in the base is required. The quadratic form need not be anisotropic.
-/

namespace Tsumugi.RCLike.Frame

universe u v w
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] {s : ScalarMap R K}
  (F : Frame s)

theorem trace_zero_iff (two : CancelDouble R) (x : K) :
    x + F.star x = 0 ↔ F.re x = 0 := by
  have e : s (F.re x + F.re x) = x + F.star x := F.isRe x
  rw [← e]
  exact ⟨fun h => two (F.model.injective
    (h.trans (s.map_zero.symm.trans (congrArg s (add_zero _).symm)))),
    fun h => by rw [h, add_zero, s.map_zero]⟩

theorem two_tests (two : CancelDouble R) (x : K) :
    x = 0 ↔ x + F.star x = 0 ∧ F.I * x + F.star (F.I * x) = 0 := by
  constructor
  · rintro rfl
    rw [mul_zero, F.star.map_zero, add_zero]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,k⟩
    have e := (F.trace_zero_iff two _).mp k
    rw [mul_comm, F.re_mul_I] at e
    have hi : F.im x = 0 :=
      (neg_neg _).symm.trans ((congrArg Neg.neg e).trans neg_zero)
    exact F.ext (((F.trace_zero_iff two _).mp h).trans
      (congrArg AdjoinI.re F.coords_zero).symm)
      (hi.trans (congrArg AdjoinI.im F.coords_zero).symm)

theorem traceSeparates (two : CancelDouble R) : F.star.TraceSeparates := by
  intro x h
  exact (F.two_tests two x).mpr ⟨by have e := h 1; rwa [one_mul] at e, h F.I⟩

/-- The trace-separation condition cannot be weakened uniformly to allow
nonzero two-torsion. Testing a scalar with double zero proves necessity. -/
theorem traceSeparates_iff : F.star.TraceSeparates ↔ CancelDouble R := by
  refine ⟨fun sep => cancelDouble_iff.mpr ?_, F.traceSeparates⟩
  intro d hd
  apply F.model.injective
  rw [s.map_zero]
  apply sep
  intro a
  have fix : F.star (s d) = s d := F.conj_scalar _
  have he : s (F.re a + F.re a) = a + F.star a := F.isRe a
  rw [F.star.map_mul, fix, ← add_mul, ← he, ← s.map_mul, add_mul, ← mul_add,
    hd, mul_zero, s.map_zero]

theorem orthogonal_iff_two_tests {V : Type w} [AddCommMonoid V] [Module K V]
    (two : CancelDouble R) (B : HermitianForm F.star V) (x y : V) :
    B.pair x y = 0 ↔
    B.pair (x+y) (x+y) = B.pair x x + B.pair y y ∧
    B.pair (x + F.I • y) (x + F.I • y) = B.pair x x + B.pair (F.I • y) (F.I • y) := by
  have test (z : V) := B.pythagoras_iff_trace_zero x z
    (fun h => add_left_cancel (h.trans (add_zero _).symm))
  have ti := test (F.I • y)
  rw [(B.pair x).map_smul, smul_eq_mul] at ti
  exact (F.two_tests two _).trans
    ⟨fun h => ⟨(test y).mpr h.1, ti.mpr h.2⟩, fun h => ⟨(test y).mp h.1, ti.mp h.2⟩⟩

end Tsumugi.RCLike.Frame
