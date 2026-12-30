import Tsumugi.Algebra.Complex
import Tsumugi.Analysis.RealProduct
import Tsumugi.Analysis.AdjoinI
import Tsumugi.RCLike.Bounds

/-!
# Real absolute value and complex modulus

The length witnesses from RCLike are now available at every point.
The triangle bound specializes the existing frame calculation.
-/

namespace Tsumugi
open RealCut.LocatedCut

namespace Real

def abs (x : Real) : Real := sqrt (x*x) (sq_nonneg x)

theorem abs_nonneg (x : Real) : 0 ≤ abs x := sqrt_nonneg _ _
theorem abs_sq (x : Real) : abs x * abs x = x*x := sqrt_sq _ _
theorem abs_of_nonneg {x : Real} (h : 0 ≤ x) : abs x = x := sqrt_mul_self h

theorem abs_neg (x : Real) : abs (-x) = abs x :=
  sq_injective (abs_nonneg _) (abs_nonneg _) (by rw [abs_sq,abs_sq,neg_mul,mul_neg,neg_neg])

theorem le_abs (x : Real) : x ≤ abs x :=
  le_of_sq_le (abs_nonneg _) (by rw [abs_sq]; exact le_refl _)

theorem abs_le {x y : Real} : abs x ≤ y ↔ x ≤ y ∧ -x ≤ y := by
  constructor
  · intro h
    exact ⟨le_trans (le_abs x) h,le_trans (le_abs (-x)) (by rwa [abs_neg])⟩
  · rintro ⟨h,k⟩
    have hy : 0 ≤ y := le_of_not_lt fun b =>
      lt_irrefl _ (lt_of_le_of_lt (le_trans (neg_antitone h) k)
        (lt_trans b (by
          have v := (add_lt_add_left (-y)).mpr b
          rwa [neg_add_cancel,add_zero] at v)))
    apply le_of_sq_le hy
    rw [abs_sq]
    have a := (add_le_add_right (-x)).mpr h
    have b := (add_le_add_right x).mpr k
    rw [add_neg_cancel] at a
    rw [neg_add_cancel] at b
    have c := mul_nonneg a b
    rw [add_mul,mul_add,neg_mul,mul_add,mul_comm x y,neg_add,
      add_add_add_comm, add_assoc, neg_add_cancel_left] at c
    have r := add_mono c (le_refl (x*x))
    rwa [zero_add,add_assoc,neg_add_cancel,add_zero] at r

theorem abs_eq_sup2 (x : Real) : abs x = sup2 x (-x) :=
  le_antisymm (abs_le.mpr ⟨le_sup2_left _ _,le_sup2_right _ _⟩)
    (sup2_le (le_abs _) (by rw [← abs_neg x]; exact le_abs _))

theorem abs_mul (x y : Real) : abs (x*y) = abs x * abs y :=
  sq_injective (abs_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (by rw [abs_sq,mul_mul_mul_comm (abs x),abs_sq,abs_sq,mul_mul_mul_comm])

theorem abs_add_le (x y : Real) : abs (x+y) ≤ abs x + abs y := by
  apply abs_le.mpr
  exact ⟨add_mono (le_abs _) (le_abs _),
    by rw [neg_add]; exact add_mono (abs_le.mp (le_refl _)).2 (abs_le.mp (le_refl _)).2⟩

theorem close_iff_abs {x y : Real} {e : Rational} :
    Close e x y ↔ abs (x + -y) ≤ ofRat e := by
  rw [abs_le, neg_add, neg_neg, add_comm (-x)]
  have k (a b : Real) : a + -b ≤ ofRat e ↔ a ≤ b + ofRat e := by
    rw [← add_le_add_right b, add_assoc,neg_add_cancel,add_zero,add_comm (ofRat e)]
  rw [k,k]
  rfl

end Real

namespace Complex

def abs (z : Complex) : Real := Real.sqrt z.normSq (normSq_nonneg z)
theorem abs_nonneg (z : Complex) : 0 ≤ abs z := sqrt_nonneg _ _
theorem abs_sq (z : Complex) : abs z * abs z = z.normSq := sqrt_sq _ _

theorem isLength (z : Complex) : RCLike.IsLength AdjoinI.normSq z (abs z) :=
  ⟨abs_nonneg _,abs_sq _⟩

theorem abs_eq_zero_iff (z : Complex) : abs z = 0 ↔ z = 0 :=
  (isLength z).eq_zero_iff (AdjoinI.normSq_eq_zero_iff z) (sq_eq_zero_iff _).mp

theorem abs_mul (z w : Complex) : abs (z*w) = abs z * abs w :=
  (isLength _).unique ((isLength z).mul (isLength w) (AdjoinI.normSq_mul z w) mul_nonneg)
    sq_injective

theorem abs_add_le (z w : Complex) : abs (z+w) ≤ abs z + abs w := by
  have k := add_mono (abs_nonneg z) (abs_nonneg w)
  rw [zero_add] at k
  apply le_of_sq_le k
  rw [abs_sq]
  apply (RCLike.extensionFrame Real).triangle_sq (isLength z) (isLength w)
    (mul_nonneg (abs_nonneg z) (abs_nonneg w)) _ le_of_sq_le
    (fun c => (add_le_add_left c).mpr) (fun h => add_mono h h)
  intro a b
  have h := add_mono (le_refl (a*a)) (sq_nonneg b)
  rwa [add_zero] at h

theorem abs_ofReal (x : Real) : abs (ofReal x) = Real.abs x := by
  apply sq_injective (abs_nonneg _) (Real.abs_nonneg _)
  rw [abs_sq,Real.abs_sq]
  change x*x + (0 : Real)*0 = x*x
  rw [zero_mul,add_zero]

end Complex
end Tsumugi
