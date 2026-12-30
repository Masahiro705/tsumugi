import Tsumugi.RCLike.Scalar
import Tsumugi.Algebra.Numbers.AdjoinI

/-!
# The relative real or complex alternative in Prop

The base R is a parameter. For R = ℚ this describes ℚ and ℚ(i), without
asserting completeness. Unique representation is stated for each vector
separately. Even a simultaneous family of coordinate functions is not
required to use the following propositions.
-/

namespace Tsumugi.RCLike

universe u v
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K]

def ScalarMap.eval (s : ScalarMap R K) (i : K) (p : AdjoinI R) : K :=
  s p.re + s p.im * i

def IsReal (s : ScalarMap R K) : Prop :=
  ∀ x : K, HasUnique (fun a : R => s a = x)

def IsComplex (s : ScalarMap R K) (i : K) : Prop :=
  i*i = -1 ∧ ∀ x : K, HasUnique (fun p : AdjoinI R => s p.re + s p.im * i = x)

def IsRCLike (s : ScalarMap R K) : Prop := IsReal s ∨ ∃ i, IsComplex s i

namespace ScalarMap
variable (s : ScalarMap R K)

theorem eval_ofScalar (i : K) (a : R) : s.eval i (AdjoinI.ofScalar a) = s a := by
  change s a + s 0 * i = _
  rw [s.map_zero, zero_mul, add_zero]

theorem eval_i (i : K) : s.eval i AdjoinI.i = i := by
  change s 0 + s 1 * i = i
  rw [s.map_zero, s.map_one, one_mul, zero_add]

theorem eval_add (i : K) (p q : AdjoinI R) :
    s.eval i (p+q) = s.eval i p + s.eval i q := by
  rw [eval, AdjoinI.re_add, AdjoinI.im_add, s.map_add, s.map_add, add_mul,
    add_add_add_comm, eval, eval]

theorem eval_mul {i : K} (hi : i*i = -1) (p q : AdjoinI R) :
    s.eval i (p*q) = s.eval i p * s.eval i q := by
  unfold eval
  rw [AdjoinI.re_mul, AdjoinI.im_mul, s.map_add, s.map_add, s.map_neg,
    s.map_mul, s.map_mul, s.map_mul, s.map_mul, add_mul, add_mul, mul_add, mul_add,
    mul_mul_mul_comm (s p.im) i (s q.im) i, hi, mul_neg, mul_one,
    mul_assoc (s p.re) (s q.im), mul_assoc (s p.im) (s q.re),
    mul_assoc (s p.im) i, mul_comm i (s q.re), add_comm (s p.im * (s q.re * i)),
    add_add_add_comm]

end ScalarMap

variable {s : ScalarMap R K} {i : K}

theorem IsReal.injective (h : IsReal s) : Function.Injective s :=
  fun {_ _} e => (h _).unique e rfl

theorem IsComplex.eval_injective (h : IsComplex s i) : Function.Injective (s.eval i) :=
  fun {_ _} e => (h.2 _).unique e rfl

theorem IsComplex.injective (h : IsComplex s i) : Function.Injective s := by
  intro a b e
  apply AdjoinI.ofScalar_inj.mp
  apply h.eval_injective
  rw [s.eval_ofScalar, s.eval_ofScalar, e]

theorem IsRCLike.injective (h : IsRCLike s) : Function.Injective s := by
  rcases h with hr | ⟨_,hc⟩
  · exact hr.injective
  · exact hc.injective

end Tsumugi.RCLike
