import Tsumugi.Algebra.Quadratic.Presentation
import Tsumugi.RCLike.Intrinsic

/-! Explicit equivalence for t = 0, n = 1. Keep the original type, its
definitional equalities, its field instance and all RCLike APIs unchanged. -/

namespace Tsumugi.Quadratic
open RCLike
universe u
variable {R : Type u} [CommRing R]

abbrev Imaginary (R : Type u) [Zero R] [One R] := Quadratic (0 : R) 1

def toAdjoinI : ScalarMap (Imaginary R) (AdjoinI R) where
  toFun x := ⟨x.const,x.coeff⟩
  map_add _ _ := rfl
  map_mul x y := by
    apply AdjoinI.ext
    · change (x*y).const = x.const*y.const + -(x.coeff*y.coeff)
      rw [const_mul, one_mul]
    · change (x*y).coeff = x.const*y.coeff + x.coeff*y.const
      rw [coeff_mul, zero_mul, add_zero]
  map_one := rfl

def fromAdjoinI : ScalarMap (AdjoinI R) (Imaginary R) where
  toFun z := ⟨z.re,z.im⟩
  map_add _ _ := rfl
  map_mul z w := congrArg (fun x : AdjoinI R => (⟨x.re,x.im⟩ : Imaginary R))
    (toAdjoinI.map_mul ⟨z.re,z.im⟩ ⟨w.re,w.im⟩).symm
  map_one := rfl

theorem from_to (x : Imaginary R) : fromAdjoinI (toAdjoinI x) = x := rfl
theorem to_from (z : AdjoinI R) : toAdjoinI (fromAdjoinI z) = z := rfl
theorem to_gen : toAdjoinI (gen : Imaginary R) = AdjoinI.i := rfl
theorem to_scalar (a : R) : toAdjoinI (scalar 0 1 a) = extension R a := rfl

theorem to_conj (x : Imaginary R) : toAdjoinI x.conj = (toAdjoinI x).conj :=
  AdjoinI.ext ((congrArg (x.const + ·) (mul_zero x.coeff)).trans (add_zero _)) rfl

theorem to_trace (x : Imaginary R) : x.trace = (toAdjoinI x).re + (toAdjoinI x).re := by
  rw [trace, mul_zero, add_zero]
  rfl

theorem to_normSq (x : Imaginary R) : x.norm = (toAdjoinI x).normSq := by
  rw [norm, zero_mul, add_zero, one_mul]
  rfl

theorem imaginary_isComplex : IsComplex (scalar (0 : R) 1) gen := by
  refine ⟨?_,ScalarMap.hasBasis_singleton_iff.mp (basis 0 1)⟩
  rw [gen_sq, (scalar (0 : R) 1).map_zero, zero_mul, zero_add, (scalar (0 : R) 1).map_one]

theorem imaginary_isRCLike : IsRCLike (scalar (0 : R) 1) := imaginary_isComplex.isRCLike

theorem noRoot_imaginary_iff : NoRoot (0 : R) 1 ↔ ∀ a : R, a*a ≠ -1 := by
  constructor
  · intro h a e
    apply h a
    rw [zero_mul, zero_add, e]
  · intro h a e
    apply h a
    rwa [zero_mul, zero_add] at e

theorem noRoot_imaginary [NontrivialSemiring R] [AnisotropicSumSquares R] : NoRoot (0 : R) 1 := by
  intro r hr
  have e := (root_iff r).mp hr
  rw [to_normSq] at e
  exact one_ne_zero (congrArg AdjoinI.im ((AdjoinI.normSq_eq_zero_iff _).mp e))

theorem to_reciprocal {K : Type u} [Field K] [AnisotropicSumSquares K]
    (x : Imaginary K) (hx : x ≠ 0) :
    toAdjoinI (reciprocal noRoot_imaginary x hx) =
      AdjoinI.reciprocal (toAdjoinI x) (fun e => hx (congrArg fromAdjoinI e)) := by
  have h : toAdjoinI x ≠ 0 := fun e => hx (congrArg fromAdjoinI e)
  apply mul_left_cancel₀ h
  rw [← toAdjoinI.map_mul, mul_reciprocal, toAdjoinI.map_one]
  exact (mul_inv_cancel _ h).symm

end Tsumugi.Quadratic
