import Tsumugi.Algebra.Basic
import Tsumugi.Algebra.Numbers.Euclidean
import Tsumugi.Algebra.Numbers.Fractions

/-!
# The scalar tower ℕ → ℤ → ℚ

The maps are explicit: `Int.ofNat`, `Rational.ofInt`, and their composite
`Rational.ofNat`. No new coercion or general numeral interpretation is
installed. The operations on naturals and integers agree definitionally
with Lean's existing operations.
-/

namespace Tsumugi

instance natCommSemiring : CommSemiring Nat where
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  zero_add := Nat.zero_add
  mul_assoc := Nat.mul_assoc
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  mul_add := Nat.mul_add
  add_mul := Nat.add_mul
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  mul_comm := Nat.mul_comm

instance intCommRing : CommRing Int where
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add_cancel := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_one := Int.mul_one
  mul_add := Int.mul_add
  add_mul := Int.add_mul
  zero_mul := Int.zero_mul
  mul_zero := Int.mul_zero
  mul_comm := Int.mul_comm

instance natNontrivial : NontrivialSemiring Nat := ⟨Nat.zero_ne_one⟩
instance intNontrivial : NontrivialSemiring Int := ⟨Int.zero_ne_one⟩

instance rationalField : Field Rational where
  add_assoc := Rational.add_assoc
  add_comm := Rational.add_comm
  zero_add := Rational.zero_add
  neg_add_cancel := Rational.neg_add_cancel
  mul_assoc := Rational.mul_assoc
  one_mul := Rational.one_mul
  mul_one := Rational.mul_one
  mul_add := Rational.mul_add
  add_mul := Rational.add_mul
  zero_mul := Rational.zero_mul
  mul_zero := Rational.mul_zero
  mul_comm := Rational.mul_comm
  zero_ne_one := Rational.zero_ne_one
  inv a h := (a.reciprocal h).val
  mul_inv_cancel a h := (a.reciprocal h).property

/-- Passing to the integers preserves exactly the natural differences
that are defined. The right hand side cannot hold if `a < b`. -/
theorem natDifference?_cast_iff (a b c : Nat) :
    natDifference? a b = some c ↔ (a : Int) - (b : Int) = (c : Int) := by
  rw [natDifference?_eq_some_iff, Int.sub_eq_iff_eq_add, ← Int.natCast_add, Int.ofNat_inj]
  exact eq_comm

namespace Rational

theorem ofInt_ne_zero {a : Int} : ofInt a ≠ 0 ↔ a ≠ 0 :=
  not_congr frac_eq_zero_iff

/-- An integer quotient exists with value q exactly when division in ℚ
returns that same integer. This also covers a zero denominator. -/
theorem intExactDiv?_iff (a b q : Int) :
    Division.intExactDiv? a b = some q ↔ fieldDiv? (ofInt a) (ofInt b) = some (ofInt q) := by
  rw [Division.intExactDiv?_eq_some_iff, fieldDiv?_eq_some_iff, ofInt_ne_zero,
    ← ofInt_mul, ofInt_inj]

theorem natExactDiv?_iff (a b q : Nat) :
    Division.natExactDiv? a b = some q ↔ fieldDiv? (ofNat a) (ofNat b) = some (ofNat q) := by
  have h : ofNat b ≠ 0 ↔ b ≠ 0 := not_congr (ofNat_inj (a := b) (b := 0))
  rw [Division.natExactDiv?_eq_some_iff, fieldDiv?_eq_some_iff, h, Nat.pos_iff_ne_zero,
    ← ofNat_mul, ofNat_inj]

theorem frac_mul_den (a b : Int) (hb : b ≠ 0) :
    frac a b hb * ofInt b = ofInt a := by
  unfold ofInt
  rw [frac_mul, frac_eq_iff]
  simp only [Int.mul_one]

theorem quotient_ofInt (a b : Int) (hb : b ≠ 0) :
    quotient (ofInt a) (ofInt b) (ofInt_ne_zero.mpr hb) = frac a b hb :=
  (quotient_eq_iff ..).mpr ((mul_comm _ _).trans (frac_mul_den a b hb))

theorem fieldDiv?_ofInt (a b : Int) (hb : b ≠ 0) :
    fieldDiv? (ofInt a) (ofInt b) = some (frac a b hb) :=
  (fieldDiv?_eq_some_iff ..).mpr
    ⟨ofInt_ne_zero.mpr hb, (mul_comm _ _).trans (frac_mul_den a b hb)⟩

theorem frac_eq_ofInt_iff {a b n : Int} {hb : b ≠ 0} :
    frac a b hb = ofInt n ↔ a = b*n := by
  unfold ofInt
  rw [frac_eq_iff, Int.mul_one, Int.mul_comm b]

/-- A fraction is an integer exactly when its denominator divides its numerator. -/
theorem exists_ofInt_iff_dvd (a b : Int) (hb : b ≠ 0) :
    (∃ n, frac a b hb = ofInt n) ↔ b ∣ a :=
  ⟨fun ⟨n,h⟩ => ⟨n, frac_eq_ofInt_iff.mp h⟩, fun ⟨n,h⟩ => ⟨n, frac_eq_ofInt_iff.mpr h⟩⟩

end Rational
end Tsumugi
