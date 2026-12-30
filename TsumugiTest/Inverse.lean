import Tsumugi.Linear.Inverse
import TsumugiTest.Matrix

namespace TsumugiTest.Matrix
open Tsumugi Tsumugi.Matrix

/-- A projection has a right inverse but cannot have a left inverse. -/
def projection : Matrix Rational 1 2 := of fun _ j => unitVector Rational (n := 2) 0 j

theorem projection_right : (rightInverse? projection).isSome = true := by decide

theorem projection_no_left : leftInverse? projection = none := by decide

theorem inclusion_left : (leftInverse? projection.transpose).isSome = true := by decide

theorem inclusion_no_right : rightInverse? projection.transpose = none := by decide

theorem no_left_inverse : ¬ ∃ B, mul B projection = identity Rational 2 :=
  (leftInverse?_eq_none_iff projection).mp projection_no_left

theorem empty_inverse : inverse? (zero Rational 0 0) = some (identity Rational 0) :=
  (inverse?_eq_some_iff _ _).mpr
    ⟨ext fun i => Fin.elim0 i, ext fun i => Fin.elim0 i⟩

theorem singular_no_inverse : inverse? singular = none :=
  (inverse?_eq_inverse2? singular).trans singular_rejected

theorem regular_solution : inverse? regular = inverse2? regular :=
  inverse?_eq_inverse2? _

/-- A matrix and its inverse over the rationals, with no default inverse. -/
theorem inverse_both_sides :
    IsInverse regular (two (Rational.frac 3 5 (by decide)) (Rational.frac (-1) 5 (by decide))
      (Rational.frac (-1) 5 (by decide)) (Rational.frac 2 5 (by decide))) :=
  by constructor <;> decide

/-- Run the solver itself, including a nontriangular order-three system. -/
def sample3Inverse : Matrix Rational 3 3 := of fun i j =>
  Rational.ofInt (if i = 0 then (if j = 0 then -24 else if j = 1 then 18 else 5)
    else if i = 1 then (if j = 0 then 20 else if j = 1 then -15 else -4)
    else (if j = 0 then -5 else if j = 1 then 4 else 1))

theorem sample3_inverse : inverse? (Matrix.map Rational.ofInt sample3) = some sample3Inverse :=
  by decide

example : inverse? singular = none := by decide

example : inverse? regular = inverse2? regular := by decide

example : inverse? (zero Rational 0 0) = some (identity Rational 0) := by decide

theorem projection_full_row_rank : projection.rank = 1 := by decide

theorem inclusion_full_column_rank : projection.transpose.rank = 1 :=
  (rank_transpose projection).trans projection_full_row_rank

theorem inclusion_injective : Function.Injective (act projection.transpose) :=
  (injective_iff_rank_eq_cols _).mpr inclusion_full_column_rank

theorem projection_surjective : Function.Surjective (act projection) :=
  (surjective_iff_rank_eq_rows _).mpr projection_full_row_rank

theorem sample3_unique (b : Fin 3 → Rational) :
    HasUnique (fun x => act (Matrix.map Rational.ofInt sample3) x = b) :=
  (unique_solution_iff_invertible _).mpr
    ⟨sample3Inverse, (inverse?_eq_some_iff _ _).mp sample3_inverse⟩ b

theorem zero_eigenvalue : IsEigenvalue singular 0 :=
  (eigenvalue_iff_det_two singular 0).mpr (by decide)

theorem zero_not_eigenvalue : ¬ IsEigenvalue regular 0 :=
  fun h => (show det (shift regular 0) ≠ 0 by decide) ((eigenvalue_iff_det_two regular 0).mp h)

theorem empty_has_no_eigenvalues (a : Rational) : ¬ IsEigenvalue (zero Rational 0 0) a :=
  fun ⟨_, h, _⟩ => h (funext fun i => Fin.elim0 i)

end TsumugiTest.Matrix
