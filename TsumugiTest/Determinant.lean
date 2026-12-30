import Tsumugi.Linear.Determinant
import TsumugiTest.Inverse

/-! Commutative rings, undecidable scalar equality, and concrete inverses. -/

namespace TsumugiTest.Determinant
open Tsumugi Tsumugi.Matrix TsumugiTest.Matrix

universe u

/-- No field or nonzero assumption for multiplicativity. -/
example {R : Type u} [CommRing R] {n : Nat} (A B : Matrix R n n) :
    det (mul A B) = det A * det B := det_mul A B

example {R : Type u} [CommRing R] {n : Nat} (A : Matrix R n n) :
    det A.transpose = det A := det_transpose A

/-- No decision procedure on K was supplied. -/
example {K : Type u} [Field K] {n : Nat} (A : Matrix K n n) (h : det A ≠ 0)
    (b : Fin n → K) : HasUnique (fun x => act A x = b) :=
  (inverseByDet_spec A h).hasUnique_solution b

example {K : Type u} [Field K] {n : Nat} (A B : Matrix K n n) :
    inverseByDet.Graph A B ↔ mul A B = identity K n ∧ mul B A = identity K n :=
  inverseByDet_graph A B

theorem order_zero : det (mul (zero Int 0 0) (zero Int 0 0)) = 1 := rfl

theorem integer_invertible : ∃ B, IsInverse sample3 B :=
  (invertible_iff_det_unit sample3).mpr ⟨1, by decide⟩

theorem concrete_adjugate :
    Matrix.map Rational.ofInt (adjugate sample3) = sample3Inverse := by decide

theorem sample3_nonsingular : det (Matrix.map Rational.ofInt sample3) ≠ 0 := by decide

theorem same_inverse :
    inverse? (Matrix.map Rational.ofInt sample3) =
      some (inverseByDet.eval (Matrix.map Rational.ofInt sample3) sample3_nonsingular) :=
  inverseByDet_agrees _ sample3_nonsingular

theorem full_rank : (Matrix.map Rational.ofInt sample3).rank = 3 :=
  (det_ne_zero_iff_full_rank _).mp (by decide)

theorem singular_rejected : inverse? singular = none :=
  (inverse?_none_iff_det singular).mpr (by decide)

theorem eigenvalue_identity : IsEigenvalue (identity Rational 3) 1 :=
  (eigenvalue_iff_det _ _).mpr (by decide)

example : ¬ IsEigenvalue (identity Rational 0) 1 :=
  fun h => one_ne_zero ((eigenvalue_iff_det _ _).mp h)

example {R : Type u} [CommRing R] {n : Nat} (A : Matrix R n n)
    (j : Fin n) (x : Fin n → R) :
    det (replaceColumn A j (act A x)) = det A * x j := cramer_identity A j x

example {K : Type u} [Field K] {n : Nat} (A : Matrix K n n) (h : det A ≠ 0)
    (j : Fin n) (b : Fin n → K) :
    act (inverseByDet.eval A h) b j = Field.inv (det A) h * det (replaceColumn A j b) :=
  cramer A b h j

end TsumugiTest.Determinant
