import Tsumugi.Algebra.Basic

/-!
# Conjugation without coordinates

An involutive semiring automorphism. Multiplication is preserved in the
same order. On a commutative semiring this also gives the reversed order.
No scalar extension, order, inverse or chosen square root is involved.
-/

namespace Tsumugi

universe u

structure Conjugation (K : Type u) [Semiring K] where
  toFun : K → K
  map_add (x y : K) : toFun (x + y) = toFun x + toFun y
  map_mul (x y : K) : toFun (x * y) = toFun x * toFun y
  involutive (x : K) : toFun (toFun x) = x

namespace Conjugation

variable {K : Type u}

section
variable [Semiring K] (c : Conjugation K)

instance : CoeFun (Conjugation K) (fun _ => K → K) := ⟨toFun⟩

def identity (K : Type u) [Semiring K] : Conjugation K where
  toFun x := x
  map_add _ _ := rfl
  map_mul _ _ := rfl
  involutive _ := rfl

theorem injective {x y : K} (h : c x = c y) : x = y :=
  (c.involutive x).symm.trans ((congrArg c h).trans (c.involutive y))

theorem map_zero : c 0 = 0 := by
  have h := c.map_add 0 (c 0)
  rw [zero_add, c.involutive, add_zero] at h
  exact h.symm

theorem map_one : c 1 = 1 := by
  have h := c.map_mul 1 (c 1)
  rw [one_mul, c.involutive, mul_one] at h
  exact h.symm

theorem eq_zero_iff (x : K) : c x = 0 ↔ x = 0 :=
  ⟨fun h => c.injective (h.trans c.map_zero.symm), fun h => h ▸ c.map_zero⟩

theorem map_inv_of_mul_eq_one {x y : K} (h : x * y = 1) : c x * c y = 1 := by
  rw [← c.map_mul, h, c.map_one]

end

theorem map_neg [CommRing K] (c : Conjugation K) (x : K) : c (-x) = -c x := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← c.map_add, add_neg_cancel, c.map_zero]

theorem fixed_norm [CommSemiring K] (c : Conjugation K) (x : K) :
    c (x * c x) = x * c x := by
  rw [c.map_mul, c.involutive, mul_comm]

end Conjugation
end Tsumugi
