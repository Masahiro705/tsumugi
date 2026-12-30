import Tsumugi.Algebra.Numbers.Order

/-!
# Adjoining a square root of −1

Pairs over a commutative ring model the quotient by X² + 1. This ring is
a field over a field K when a² + b² vanishes only at (0, 0). We prove the
condition for the rationals and hence obtain the Gaussian rationals ℚ(i).
No construction of all real or complex numbers is assumed.
-/

namespace Tsumugi

universe u

structure AdjoinI (K : Type u) where
  re : K
  im : K

/-- The quadratic form (a,b) ↦ a² + b² has no nontrivial zeros. -/
class AnisotropicSumSquares (K : Type u) [CommRing K] : Prop where
  eq_zero {a b : K} : a*a + b*b = 0 → a = 0 ∧ b = 0

namespace AdjoinI

variable {K : Type u}

theorem ext {z w : AdjoinI K} (hr : z.re = w.re) (hi : z.im = w.im) : z = w := by
  cases z
  cases w
  cases hr
  cases hi
  rfl

/-- Test coordinates independently, even when equal real parts are
represented by different fractions and equality is not definitional. -/
instance [DecidableEq K] : DecidableEq (AdjoinI K) := fun z w =>
  if hr : z.re = w.re then
    if hi : z.im = w.im then isTrue (ext hr hi)
    else isFalse (fun e => hi (congrArg im e))
  else isFalse (fun e => hr (congrArg re e))

section Ring
variable [CommRing K]

def ofScalar (a : K) : AdjoinI K := ⟨a, 0⟩
def i : AdjoinI K := ⟨0, 1⟩

instance : Zero (AdjoinI K) := ⟨ofScalar 0⟩
instance : One (AdjoinI K) := ⟨ofScalar 1⟩
instance : Neg (AdjoinI K) := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Add (AdjoinI K) := ⟨fun z w => ⟨z.re+w.re, z.im+w.im⟩⟩
instance : Mul (AdjoinI K) :=
  ⟨fun z w => ⟨z.re*w.re + -(z.im*w.im), z.re*w.im + z.im*w.re⟩⟩

theorem re_mul (z w : AdjoinI K) : (z*w).re = z.re*w.re + -(z.im*w.im) := rfl
theorem im_mul (z w : AdjoinI K) : (z*w).im = z.re*w.im + z.im*w.re := rfl
theorem re_add (z w : AdjoinI K) : (z+w).re = z.re+w.re := rfl
theorem im_add (z w : AdjoinI K) : (z+w).im = z.im+w.im := rfl

private theorem prod_assoc (z w t : AdjoinI K) : z*w*t = z*(w*t) := by
  apply ext
  · rw [re_mul, re_mul, im_mul, re_mul, re_mul, im_mul,
      add_mul, add_mul, neg_mul, neg_add, mul_add, mul_add, mul_neg, neg_add,
      mul_assoc, mul_assoc, mul_assoc, mul_assoc,
      add_add_add_comm, add_comm (-(z.im * (w.im * t.re)))]
  · rw [im_mul, re_mul, im_mul, im_mul, im_mul, re_mul,
      add_mul, add_mul, neg_mul, mul_add, mul_add, mul_neg,
      mul_assoc, mul_assoc, mul_assoc, mul_assoc,
      add_add_add_comm, add_comm (-(z.im * (w.im * t.im)))]

private theorem prod_comm (z w : AdjoinI K) : z*w = w*z := by
  apply ext
  · rw [re_mul, re_mul, mul_comm z.re, mul_comm z.im]
  · rw [im_mul, im_mul, mul_comm z.re, mul_comm z.im, add_comm]

private theorem prod_add (z w t : AdjoinI K) : z*(w+t) = z*w + z*t := by
  apply ext
  · rw [re_mul, re_add, im_add, re_add, re_mul, re_mul,
      mul_add, mul_add, neg_add, add_add_add_comm]
  · rw [im_mul, im_add, re_add, im_add, im_mul, im_mul,
      mul_add, mul_add, add_add_add_comm]

private theorem one_prod (z : AdjoinI K) : 1*z = z := by
  apply ext
  · change 1*z.re + -(0*z.im) = z.re
    rw [one_mul, zero_mul, neg_zero, add_zero]
  · change 1*z.im + 0*z.re = z.im
    rw [one_mul, zero_mul, add_zero]

private theorem zero_prod (z : AdjoinI K) : 0*z = 0 := by
  apply ext
  · change 0*z.re + -(0*z.im) = 0
    rw [zero_mul, zero_mul, neg_zero, add_zero]
  · change 0*z.im + 0*z.re = 0
    rw [zero_mul, zero_mul, add_zero]

instance instCommRing : CommRing (AdjoinI K) where
  add_assoc z w t := ext (add_assoc z.re w.re t.re) (add_assoc z.im w.im t.im)
  add_comm z w := ext (add_comm z.re w.re) (add_comm z.im w.im)
  zero_add z := ext (zero_add z.re) (zero_add z.im)
  neg_add_cancel z := ext (neg_add_cancel z.re) (neg_add_cancel z.im)
  mul_assoc := prod_assoc
  one_mul := one_prod
  mul_one z := (prod_comm z 1).trans (one_prod z)
  mul_add := prod_add
  add_mul z w t := by rw [prod_comm, prod_add, prod_comm t z, prod_comm t w]
  zero_mul := zero_prod
  mul_zero z := (prod_comm z 0).trans (zero_prod z)
  mul_comm := prod_comm

theorem i_mul_i : (i : AdjoinI K)*i = -1 := by
  apply ext
  · change 0*0 + -(1*1) = -(1 : K)
    rw [zero_mul, one_mul, zero_add]
  · change 0*1 + 1*0 = -(0 : K)
    rw [zero_mul, one_mul, zero_add, neg_zero]

theorem ofScalar_inj {a b : K} : ofScalar a = ofScalar b ↔ a = b :=
  ⟨congrArg re, congrArg ofScalar⟩

theorem ofScalar_add (a b : K) : ofScalar (a+b) = ofScalar a + ofScalar b :=
  ext rfl (zero_add 0).symm

theorem ofScalar_mul (a b : K) : ofScalar (a*b) = ofScalar a * ofScalar b := by
  apply ext
  · change a*b = a*b + -(0*0 : K)
    rw [zero_mul, neg_zero, add_zero]
  · change 0 = a*0 + 0*b
    rw [mul_zero, zero_mul, add_zero]

theorem decompose (z : AdjoinI K) : z = ofScalar z.re + ofScalar z.im * i := by
  apply ext
  · change z.re = z.re + (z.im*0 + -(0*1 : K))
    rw [mul_zero, zero_mul, neg_zero, add_zero, add_zero]
  · change z.im = 0 + (z.im*1 + (0*0 : K))
    rw [mul_one, zero_mul, add_zero, zero_add]

def conj (z : AdjoinI K) : AdjoinI K := ⟨z.re, -z.im⟩
def normSq (z : AdjoinI K) : K := z.re*z.re + z.im*z.im

theorem conj_conj (z : AdjoinI K) : z.conj.conj = z := ext rfl (neg_neg z.im)

theorem conj_mul (z w : AdjoinI K) : (z*w).conj = z.conj*w.conj := by
  apply ext
  · change z.re*w.re + -(z.im*w.im) = z.re*w.re + -(-z.im * -w.im)
    rw [neg_mul, mul_neg, neg_neg]
  · change -(z.re*w.im + z.im*w.re) = z.re * -w.im + -z.im * w.re
    rw [neg_add, mul_neg, neg_mul]

theorem mul_conj (z : AdjoinI K) : z*z.conj = ofScalar z.normSq := by
  apply ext
  · change z.re*z.re + -(z.im * -z.im) = z.re*z.re + z.im*z.im
    rw [mul_neg, neg_neg]
  · change z.re * -z.im + z.im*z.re = 0
    rw [mul_neg, mul_comm z.im z.re, neg_add_cancel]

theorem normSq_mul (z w : AdjoinI K) : (z*w).normSq = z.normSq*w.normSq := by
  apply ofScalar_inj.mp
  rw [ofScalar_mul, ← mul_conj, ← mul_conj, ← mul_conj, conj_mul, mul_mul_mul_comm]

theorem normSq_eq_zero_iff [AnisotropicSumSquares K] (z : AdjoinI K) :
    z.normSq = 0 ↔ z = 0 := by
  constructor
  · intro h
    have e := AnisotropicSumSquares.eq_zero h
    exact ext e.1 e.2
  · rintro rfl
    change (0 : K)*0 + 0*0 = 0
    rw [zero_mul, zero_add]

end Ring

section Field
variable [Field K] [AnisotropicSumSquares K]

def reciprocal (z : AdjoinI K) (h : z ≠ 0) : AdjoinI K :=
  z.conj * ofScalar (Field.inv z.normSq (fun e => h ((normSq_eq_zero_iff z).mp e)))

instance instField : Field (AdjoinI K) where
  zero_ne_one h := zero_ne_one (ofScalar_inj.mp h)
  inv := reciprocal
  mul_inv_cancel z h := by
    rw [reciprocal, ← mul_assoc, mul_conj, ← ofScalar_mul, mul_inv_cancel]
    rfl

end Field
end AdjoinI

namespace Rational

theorem sq_nonneg (a : Rational) : 0 ≤ a*a := by
  cases le_total 0 a with
  | inl h => exact mul_nonneg h h
  | inr h =>
    have hn := (add_le_add_left (-a)).mpr h
    rw [neg_add_cancel, add_zero] at hn
    have e := mul_nonneg hn hn
    rwa [neg_mul, mul_neg, neg_neg] at e

private theorem sq_zero_left {a b : Rational} (h : a*a + b*b = 0) : a = 0 := by
  have he := (add_le_add_left (a*a)).mpr (sq_nonneg b)
  rw [h, add_zero] at he
  have hz := le_antisymm he (sq_nonneg a)
  by_cases ha : a = 0
  · exact ha
  · exact False.elim (mul_ne_zero ha ha hz)

instance anisotropic : AnisotropicSumSquares Rational where
  eq_zero h := ⟨sq_zero_left h, sq_zero_left ((add_comm _ _).trans h)⟩

end Rational

/-- Gaussian rationals ℚ(i). -/
abbrev GaussianRational := AdjoinI Rational

end Tsumugi
