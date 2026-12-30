import Tsumugi.RCLike.Coordinates
import Tsumugi.RCLike.Field

/-!
# Computing inverses without choosing witnesses

A local inverse for the squared norm suffices, even when neither ring
is a field. A field operation on the base gives an optional upgrade of
the very same ring K. All operations retain their domain proofs.
-/

namespace Tsumugi.RCLike

universe u v
variable {R : Type u} {K : Type v}

section
variable [CommRing R] [CommRing K] {s : ScalarMap R K} (F : Frame s)

def Frame.inverseWith (x : K) (a : R) (_ha : F.normSq x * a = 1) : K :=
  F.conj x * s a

theorem Frame.mul_inverseWith (x : K) (a : R) (ha : F.normSq x * a = 1) :
    x * F.inverseWith x a ha = 1 := by
  rw [inverseWith, ← mul_assoc, F.mul_conj, ← s.map_mul, ha, s.map_one]

theorem Frame.normSq_ne_zero [IsField K] (x : K) (hx : x ≠ 0) : F.normSq x ≠ 0 := by
  intro h
  have hc : F.star x ≠ 0 := fun e => hx ((F.star.eq_zero_iff x).mp e)
  exact mul_ne_zero hx hc ((F.mul_conj x).trans ((congrArg s h).trans s.map_zero))

end

section
variable [Field R] [CommRing K] {s : ScalarMap R K} (F : Frame s)

/-- No global field instance or equality test is installed on K. -/
@[instance_reducible] def Frame.toField
    (noRoot : ∀ j, IsComplex s j → ∀ a : R, a*a ≠ -1) : Field K :=
  letI : IsField K := F.model.isField_iff.mpr noRoot
  { toCommRing := inferInstance
    zero_ne_one := zero_ne_one
    inv := fun x hx => F.inverseWith x (Field.inv _ (F.normSq_ne_zero x hx))
      (mul_inv_cancel _ _)
    mul_inv_cancel := fun x _ => F.mul_inverseWith x _ (mul_inv_cancel _ _) }

end
end Tsumugi.RCLike
