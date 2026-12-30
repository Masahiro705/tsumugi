import Tsumugi.Algebra.Numbers.Instances

/-!
# The order on rational numbers

The sign of a fraction is the sign of the product of its numerator and
denominator. Cross multiplication gives the usual comparison when both
denominators are positive. We establish these facts for the order used by
the executable comparison, with no normalization or sign conventions
required of callers.
-/

namespace Tsumugi.Rational

private theorem sq_pos {b : Int} (hb : b ≠ 0) : 0 < b*b :=
  (Int.lt_or_gt_of_ne hb).elim
    (fun hn => Int.mul_pos_of_neg_of_neg hn hn) (fun hp => Int.mul_pos hp hp)

private def nonnegative : Rational → Bool :=
  lift (fun a b _ => decide (0 ≤ a*b)) (by
    intro a b c d hb hd h
    apply decide_eq_decide.mpr
    have same : a*b*(d*d) = c*d*(b*b) := by
      calc
        _ = a*d*(b*d) := by simp only [Int.mul_left_comm, Int.mul_comm]
        _ = _ := by rw [h]; simp only [Int.mul_left_comm, Int.mul_comm]
    rw [← Int.mul_nonneg_iff_of_pos_right (a := a*b) (sq_pos hd),
      ← Int.mul_nonneg_iff_of_pos_right (a := c*d) (sq_pos hb), same])

instance : LE Rational := ⟨fun x y => nonnegative (y + -x) = true⟩
instance : LT Rational := ⟨fun x y => ¬ y ≤ x⟩
instance (x y : Rational) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (nonnegative (y + -x) = true))
instance (x y : Rational) : Decidable (x < y) :=
  inferInstanceAs (Decidable (¬ y ≤ x))

theorem frac_nonneg_iff (a b : Int) (hb : b ≠ 0) :
    0 ≤ frac a b hb ↔ 0 ≤ a*b := by
  change nonnegative (frac a b hb + -0) = true ↔ _
  rw [neg_zero, add_zero]
  exact decide_eq_true_iff

theorem frac_le_iff {a b c d : Int} (hb : 0 < b) (hd : 0 < d) :
    frac a b (Int.ne_of_gt hb) ≤ frac c d (Int.ne_of_gt hd) ↔ a*d ≤ c*b := by
  change nonnegative (frac c d _ + -frac a b _) = true ↔ _
  rw [neg_frac, frac_add]
  change decide (0 ≤ (c*b + -a*d)*(d*b)) = true ↔ _
  rw [decide_eq_true_iff, Int.mul_nonneg_iff_of_pos_right (Int.mul_pos hd hb),
    Int.neg_mul, ← Int.sub_eq_add_neg, Int.sub_nonneg]

theorem frac_lt_iff {a b c d : Int} (hb : 0 < b) (hd : 0 < d) :
    frac a b (Int.ne_of_gt hb) < frac c d (Int.ne_of_gt hd) ↔ a*d < c*b :=
  (not_congr (frac_le_iff hd hb)).trans Int.not_le

theorem ofInt_le {a b : Int} : ofInt a ≤ ofInt b ↔ a ≤ b := by
  unfold ofInt
  rw [frac_le_iff (by decide) (by decide), Int.mul_one, Int.mul_one]

theorem ofInt_lt {a b : Int} : ofInt a < ofInt b ↔ a < b :=
  (not_congr ofInt_le).trans Int.not_le

theorem ofNat_le {a b : Nat} : ofNat a ≤ ofNat b ↔ a ≤ b :=
  ofInt_le.trans Int.ofNat_le

theorem ofNat_lt {a b : Nat} : ofNat a < ofNat b ↔ a < b :=
  ofInt_lt.trans Int.ofNat_lt

/-- Clear signs by multiplying both terms by the denominator. -/
@[elab_as_elim]
theorem inductionPos {P : Rational → Prop} (x : Rational)
    (step : ∀ a b (hb : 0 < b), P (frac a b (Int.ne_of_gt hb))) : P x := by
  induction x using induction with | step a b hb
  have e : frac a b hb = frac (a*b) (b*b) (Int.ne_of_gt (sq_pos hb)) :=
    frac_eq_iff.mpr (Int.mul_assoc a b b).symm
  rw [e]
  exact step _ _ (sq_pos hb)

theorem le_refl (x : Rational) : x ≤ x := by
  induction x using inductionPos with | step a b hb
  exact (frac_le_iff hb hb).mpr (Int.le_refl _)

theorem le_total (x y : Rational) : x ≤ y ∨ y ≤ x := by
  induction x using inductionPos with | step a b hb
  induction y using inductionPos with | step c d hd
  rw [frac_le_iff hb hd, frac_le_iff hd hb]
  exact Int.le_total _ _

theorem le_antisymm {x y : Rational} : x ≤ y → y ≤ x → x = y := by
  induction x using inductionPos with | step a b hb
  induction y using inductionPos with | step c d hd
  rw [frac_le_iff hb hd, frac_le_iff hd hb, frac_eq_iff]
  exact Int.le_antisymm

theorem le_trans {x y z : Rational} : x ≤ y → y ≤ z → x ≤ z := by
  induction x using inductionPos with | step a b hb
  induction y using inductionPos with | step c d hd
  induction z using inductionPos with | step e f hf
  rw [frac_le_iff hb hd, frac_le_iff hd hf, frac_le_iff hb hf]
  intro h k
  apply Int.le_of_mul_le_mul_right _ hd
  rw [Int.mul_right_comm, Int.mul_right_comm e]
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hf))
  rw [Int.mul_right_comm]
  exact Int.mul_le_mul_of_nonneg_right k (Int.le_of_lt hb)

theorem lt_iff {x y : Rational} : x < y ↔ x ≤ y ∧ x ≠ y := by
  constructor
  · intro h
    exact ⟨(le_total x y).resolve_right h, fun e => h (e ▸ le_refl x)⟩
  · exact fun ⟨h, ne⟩ k => ne (le_antisymm h k)

theorem add_le_add_left {x y : Rational} (z : Rational) : z+x ≤ z+y ↔ x ≤ y := by
  change nonnegative (z+y + -(z+x)) = true ↔ nonnegative (y + -x) = true
  rw [neg_add, add_add_add_comm, add_neg_cancel, zero_add]

theorem mul_nonneg {x y : Rational} : 0 ≤ x → 0 ≤ y → 0 ≤ x*y := by
  induction x using induction with | step a b hb
  induction y using induction with | step c d hd
  rw [frac_nonneg_iff, frac_nonneg_iff, frac_mul, frac_nonneg_iff]
  intro h k
  rw [show a*c*(b*d) = a*b*(c*d) by simp only [Int.mul_left_comm, Int.mul_comm]]
  exact Int.mul_nonneg h k

theorem mul_le_mul_of_nonneg_left {x y z : Rational} (h : x ≤ y) (hz : 0 ≤ z) :
    z*x ≤ z*y := by
  have hs : 0 ≤ y + -x := by
    change nonnegative (y + -x + -0) = true
    rw [neg_zero, add_zero]
    exact h
  have k := mul_nonneg hz hs
  rw [mul_add, mul_neg] at k
  change nonnegative (z*y + -(z*x) + -0) = true at k
  rw [neg_zero, add_zero] at k
  exact k

theorem add_lt_add_left {x y : Rational} (z : Rational) : z+x < z+y ↔ x < y :=
  not_congr (add_le_add_left z)

theorem mul_lt_mul_of_pos_left {x y z : Rational} (h : x < y) (hz : 0 < z) :
    z*x < z*y :=
  lt_iff.mpr ⟨mul_le_mul_of_nonneg_left (lt_iff.mp h).1 (lt_iff.mp hz).1,
    fun e => (lt_iff.mp h).2 (mul_left_cancel₀ (Ne.symm (lt_iff.mp hz).2) e)⟩

/-- The midpoint is executable, including at zero or at negative inputs. -/
def midpoint (x y : Rational) : Rational := frac 1 2 (by decide) * (x+y)

theorem midpoint_between {x y : Rational} (h : x < y) :
    x < midpoint x y ∧ midpoint x y < y := by
  let half := frac 1 2 (by decide)
  have hp : 0 < half := by decide
  have double (t : Rational) : half * (t+t) = t := by
    rw [mul_add, ← add_mul, show half + half = 1 by decide, one_mul]
  have h₁ := mul_lt_mul_of_pos_left ((add_lt_add_left x).mpr h) hp
  have h₂ := mul_lt_mul_of_pos_left ((add_lt_add_left y).mpr h) hp
  rw [double] at h₁
  rw [double, add_comm y x] at h₂
  exact ⟨h₁, h₂⟩

theorem exists_between {x y : Rational} (h : x < y) : ∃ z, x < z ∧ z < y :=
  ⟨midpoint x y, midpoint_between h⟩

private theorem raw_floor_iff (a b : Int) (hb : b ≠ 0) (n : Int) :
    n ≤ a*b / (b*b) ↔ ofInt n ≤ frac a b hb := by
  have e : frac a b hb = frac (a*b) (b*b) (Int.ne_of_gt (sq_pos hb)) :=
    frac_eq_iff.mpr (Int.mul_assoc a b b).symm
  unfold ofInt
  rw [e, Int.le_ediv_iff_mul_le (sq_pos hb), frac_le_iff (by decide) (sq_pos hb), Int.mul_one]

/-- Divide with the positive denominator b². The Euclidean quotient for a
negative divisor would instead round toward positive infinity. -/
def floor : Rational → Int :=
  lift (fun a b _ => a*b / (b*b)) (by
    intro a b c d hb hd h
    have eq := (frac_eq_iff (hb := hb) (hd := hd)).mpr h
    apply Int.le_antisymm
    · rw [raw_floor_iff c d hd, ← eq, ← raw_floor_iff]
      exact Int.le_refl _
    · rw [raw_floor_iff a b hb, eq, ← raw_floor_iff]
      exact Int.le_refl _)

theorem le_floor_iff {n : Int} {x : Rational} : n ≤ floor x ↔ ofInt n ≤ x := by
  induction x using induction with | step a b hb
  exact raw_floor_iff a b hb n

theorem floor_spec (x : Rational) (n : Int) :
    floor x = n ↔ ofInt n ≤ x ∧ x < ofInt (n+1) := by
  have e : x < ofInt (n+1) ↔ floor x ≤ n :=
    (not_congr le_floor_iff.symm).trans (Int.not_le.trans Int.lt_add_one_iff)
  rw [← le_floor_iff, e]
  exact ⟨fun h => ⟨Int.le_of_eq h.symm, Int.le_of_eq h⟩,
    fun ⟨h,k⟩ => Int.le_antisymm k h⟩

theorem exists_int_gt (x : Rational) : ∃ n, x < ofInt n :=
  ⟨floor x + 1, ((floor_spec x _).mp rfl).2⟩

end Tsumugi.Rational
