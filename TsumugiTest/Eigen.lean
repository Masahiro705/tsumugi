import Tsumugi.Linear.Eigen
import Tsumugi.Algebra.Numbers

/-! A quarter turn over two different fields. -/

namespace TsumugiTest.Eigen
open Tsumugi
open Tsumugi.Matrix (two)

def rotation : Matrix Rational 2 2 := two 0 (-1) 1 0

theorem no_rational_eigenvalue (a : Rational) : ¬ rotation.IsEigenvalue a := by
  intro h
  have e := (rotation.eigenvalue_iff_det_two a).mp h
  rw [Matrix.det_two] at e
  change (0 + -a * 1) * (0 + -a * 1) + -((-1 + -a * 0) * (1 + -a * 0)) = 0 at e
  rw [mul_one, zero_add, mul_zero, add_zero, add_zero, mul_one,
      neg_neg, neg_mul, mul_neg, neg_neg] at e
  have he : a * a + 1 * 1 = 0 := by rw [mul_one]; exact e
  exact one_ne_zero (AnisotropicSumSquares.eq_zero he).2

def extended : Matrix GaussianRational 2 2 := Matrix.map AdjoinI.ofScalar rotation

def i : GaussianRational := AdjoinI.i

theorem positive_i : extended.IsEigenvalue i :=
  (extended.eigenvalue_iff_det_two i).mpr (by decide)

theorem negative_i : extended.IsEigenvalue (-i) :=
  (extended.eigenvalue_iff_det_two (-i)).mpr (by decide)

def eigenvectors : Matrix GaussianRational 2 2 := two 1 1 (-i) i

def spectrum : Fin 2 → GaussianRational := fun j => if j = 0 then i else -i

theorem diagonalized : ∃ Q, eigenvectors.IsInverse Q ∧
    (Q.mul extended).mul eigenvectors = Matrix.diagonal spectrum := by
  apply extended.diagonalize_distinct
  · have h := (extended.eigen_columns_iff eigenvectors spectrum).mpr (by decide)
    intro j
    refine ⟨fun e => ?_, h j⟩
    have he : eigenvectors 0 j = 0 := congrFun e 0
    have ne : ∀ k, eigenvectors 0 k ≠ 0 := by decide
    exact ne j he
  · have h : ∀ j k, spectrum j = spectrum k → j = k := by decide
    exact fun {_ _} => h _ _

example : (rotation.eigenvector? 1).isNone := by decide
example : (extended.eigenvector? i).isSome := by decide
example : (extended.eigenbasis i).val.length = 1 := by decide

end TsumugiTest.Eigen
