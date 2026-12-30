import Tsumugi.RCLike.Bounds

/-!
# Rational lengths on the Gaussian rational plane

Rational lengths multiply but need not exist for a sum. The squared
triangle bound still applies to that sum.
-/

namespace Tsumugi.RCLike

theorem rational_nonnegSqInjective : NonnegSqInjective Rational := by
  apply nonnegSqInjective_of_cancel
  · exact fun ha h => mul_left_cancel₀ ha (h.trans (mul_zero _).symm)
  · intro a ha hb
    have h := (Rational.add_le_add_left a).mpr hb
    rw [add_zero, add_neg_cancel] at h
    exact Rational.le_antisymm h ha

/-- The squared norm of a Gaussian rational is nonnegative even when there
is no rational length. -/
theorem gaussian_normSq_nonneg (x : GaussianRational) : 0 ≤ x.normSq := by
  have h := (Rational.add_le_add_left (x.re*x.re)).mpr (Rational.sq_nonneg x.im)
  rw [add_zero] at h
  exact Rational.le_trans (Rational.sq_nonneg x.re) h

def gaussianLengthMul {x y : GaussianRational}
    (a : Length AdjoinI.normSq x) (b : Length AdjoinI.normSq y) :
    Length AdjoinI.normSq (x*y) :=
  a.mul b (AdjoinI.normSq_mul x y) Rational.mul_nonneg

private theorem le_of_sq_le {a b : Rational} (hb : 0 ≤ b) (h : a*a ≤ b*b) : a ≤ b := by
  rcases Rational.le_total a b with hab | hba
  · exact hab
  have ha := Rational.le_trans hb hba
  have e := Rational.mul_le_mul_of_nonneg_left hba hb
  rw [mul_comm b a] at e
  have he := Rational.le_antisymm h (Rational.le_trans e
    (Rational.mul_le_mul_of_nonneg_left hba ha))
  exact (rational_nonnegSqInjective ha hb he) ▸ Rational.le_refl _

/-- The triangle bound for a sum only needs the two input lengths. The
squared conclusion still makes sense if the sum has no rational length. -/
theorem gaussian_triangle_sq {x y : GaussianRational} {r s : Rational}
    (hr : IsLength AdjoinI.normSq x r) (hs : IsLength AdjoinI.normSq y s) :
    (x+y).normSq ≤ (r+s)*(r+s) := by
  apply (extensionFrame Rational).triangle_sq hr hs (Rational.mul_nonneg hr.1 hs.1)
    (fun a b => ?_) le_of_sq_le
  · intro a b c e
    exact (Rational.add_le_add_left a).mpr e
  · intro a b h
    have e := (Rational.add_le_add_left a).mpr h
    rw [add_comm a b] at e
    exact Rational.le_trans e ((Rational.add_le_add_left b).mpr h)
  · have e := (Rational.add_le_add_left (a*a)).mpr (Rational.sq_nonneg b)
    rwa [add_zero] at e

/-- If the sum has a length in the base as well, we recover the usual bound. -/
theorem gaussian_triangle {x y : GaussianRational} {r s t : Rational}
    (hr : IsLength AdjoinI.normSq x r) (hs : IsLength AdjoinI.normSq y s)
    (ht : IsLength AdjoinI.normSq (x+y) t) : t ≤ r+s := by
  have h := (Rational.add_le_add_left r).mpr hs.1
  rw [add_zero] at h
  apply le_of_sq_le (Rational.le_trans hr.1 h)
  rw [ht.2]
  exact gaussian_triangle_sq hr hs

-- Descent (a,b) ↦ (b,a/2) with an explicit decreasing bound on b.
private theorem no_sqrt_two (n : Nat) :
    ∀ a b : Nat, b ≤ n → b ≠ 0 → a*a = 2*(b*b) → False := by
  induction n with
  | zero =>
    intro a b hle hb _
    exact hb (Nat.eq_zero_of_le_zero hle)
  | succ n ih =>
    intro a b hle hb h
    have hi : a*a % 2 = 2*(b*b) % 2 := congrArg (· % 2) h
    rw [Nat.mul_mod, Nat.mul_mod_right] at hi
    have ha : a = 2*(a/2) := by
      rcases Nat.mod_two_eq_zero_or_one a with he | ho
      · have hd := Nat.mod_add_div a 2
        rw [he, Nat.zero_add] at hd
        exact hd.symm
      · rw [ho] at hi
        contradiction
    let c := a/2
    have he : b*b = 2*(c*c) := by
      have hk : (2*c)*(2*c) = 2*(b*b) := (congrArg (fun t => t*t) ha).symm.trans h
      rw [Nat.mul_mul_mul_comm, Nat.mul_assoc] at hk
      exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hk).symm
    have hp := Nat.mul_pos (Nat.pos_of_ne_zero hb) (Nat.pos_of_ne_zero hb)
    have hc : c ≠ 0 := by
      intro hc
      rw [hc, Nat.zero_mul, Nat.mul_zero] at he
      exact Nat.ne_of_gt hp he
    have hlt : c < b := by
      apply Nat.lt_of_not_ge
      intro hge
      have hlt : c*c < b*b := by
        rw [he, Nat.two_mul]
        exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.pos_of_ne_zero hc) (Nat.pos_of_ne_zero hc))
      exact Nat.not_le_of_gt hlt (Nat.mul_le_mul hge hge)
    exact ih b c (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hle)) hc he

/-- The sum of 1 and i is a genuine boundary for rational-valued lengths.
Its squared norm is 2, which has no rational square root. -/
theorem gaussian_one_add_i_no_length :
    ¬ ∃ r, IsLength AdjoinI.normSq (1 + AdjoinI.i : GaussianRational) r := by
  rintro ⟨r, _, hr⟩
  have h : r*r = Rational.ofInt 2 := hr.trans (by decide)
  clear hr
  induction r using Rational.induction with | step a b hb
  rw [Rational.frac_mul, Rational.frac_eq_ofInt_iff, Int.mul_comm (b*b)] at h
  have e := congrArg Int.natAbs h
  simp only [Int.natAbs_mul] at e
  exact no_sqrt_two b.natAbs a.natAbs b.natAbs (Nat.le_refl _) (Int.natAbs_ne_zero.mpr hb) e

end Tsumugi.RCLike
