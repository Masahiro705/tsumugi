import Tsumugi.Algebra.Numbers

namespace TsumugiTest.Numbers
open Tsumugi
open Tsumugi.Rational (frac ofInt ofNat)

example : natDifference? 2 3 = none := rfl
example : natDifference? 2 2 = some 0 := rfl
example : natDifference? 5 2 = some 3 := rfl
example (a b c : Nat) : natDifference? a b = some c ↔ (a : Int) - (b : Int) = c :=
  natDifference?_cast_iff a b c

example (a b q r : Int) (he : b*q + r = a) (hr : 0 ≤ r) (hlt : r < (b.natAbs : Int)) :
    Division.intDivMod? a b = some (q,r) :=
  (Division.intDivMod?_eq_some_iff ..).mpr ((Division.intDivMod_graph ..).mpr ⟨he,hr,hlt⟩)

example : frac 1 2 (by decide) = frac (-3) (-6) (by decide) := by decide
example : frac 1 (-2) (by decide) < 0 := by decide
example : frac (-1) (-2) (by decide) < frac 2 3 (by decide) := by decide
example : frac 1 3 (by decide) + frac 1 6 (by decide) = frac 1 2 (by decide) := by decide
example : frac (-2) 3 (by decide) * frac 9 4 (by decide) = frac 3 (-2) (by decide) := by decide
example : fieldDiv? (ofNat 3) 0 = none := by decide
example : fieldDiv? (0 : Rational) 0 = none := by decide
example : fieldDiv? 0 (ofNat 3) = some 0 := by decide
example : fieldDiv? (ofNat 4) (ofInt (-6)) = some (frac (-2) 3 (by decide)) := by decide
example : fieldDiv? (ofInt (-2)) (frac 3 4 (by decide)) = some (frac (-8) 3 (by decide)) :=
  by decide

example (a b c d : Int) (hb : b ≠ 0) (hd : d ≠ 0) :
    frac a b hb = frac c d hd ↔ a*d = c*b := Rational.frac_eq_iff

example (a b : Nat) : ofNat (a+b) = ofInt a + ofInt b := Rational.ofNat_add a b
example (a b : Nat) : ofNat (a*b) = ofInt a * ofInt b := Rational.ofNat_mul a b
example (a b : Nat) : ofNat a ≤ ofNat b ↔ a ≤ b := Rational.ofNat_le
example (a b : Int) : ofInt a = ofInt b ↔ a = b := Rational.ofInt_inj

example (a b : Int) (hb : b ≠ 0) :
    (∃ n, frac a b hb = ofInt n) ↔ b ∣ a := Rational.exists_ofInt_iff_dvd a b hb

example : (frac 7 (-3) (by decide)).floor = -3 := by decide
example : (frac (-8) (-4) (by decide)).floor = 2 := by decide
example : Rational.midpoint (ofInt (-3)) (ofInt 4) = frac 1 2 (by decide) := by decide
example (x y : Rational) (h : x < y) :
    x < Rational.midpoint x y ∧ Rational.midpoint x y < y :=
  Rational.midpoint_between h

example : (AdjoinI.i : GaussianRational) * AdjoinI.i = -1 := AdjoinI.i_mul_i
example : (⟨ofInt 3, ofInt (-4)⟩ : GaussianRational).normSq = ofNat 25 := by decide
example : fieldDiv? (1 : GaussianRational) 0 = none := by decide
example : fieldDiv? (1 : GaussianRational) AdjoinI.i = some (-AdjoinI.i) := by decide
example : fieldDiv? (1 : GaussianRational) (1 + AdjoinI.i) =
    some ⟨frac 1 2 (by decide), frac (-1) 2 (by decide)⟩ := by decide
example (z w : GaussianRational) : (z*w).normSq = z.normSq*w.normSq :=
  AdjoinI.normSq_mul z w

end TsumugiTest.Numbers
