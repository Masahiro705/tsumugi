import Tsumugi.Linear.Orthogonal

/-!
The exact two-dimensional example starts with (1,1) and (1,0).
It retains (1/2,-1/2), which is orthogonal to the first vector.
-/

namespace TsumugiTest.Orthogonal
open Tsumugi Tsumugi.SymmetricForm

def diagonal : Fin 2 → Rational := fun _ => 1
def first : Fin 2 → Rational := Matrix.unitVector Rational 0
def half : Rational := Rational.frac 1 2 (by decide)
def coords (v : Fin 2 → Rational) : Rational × Rational := (v 0, v 1)

example : coords ((dot Rational 2).projection diagonal (by decide) first) =
    (half, half) := by decide

example : (dot Rational 2).gramSchmidt (rational_dot_anisotropic 2) [] = [] := rfl

example : ((dot Rational 2).gramSchmidt (rational_dot_anisotropic 2)
    [0, diagonal, diagonal, first]).map coords = [(1, 1), (half, -half)] := by decide

example : coords ((dot Rational 2).projectSpan (rational_dot_anisotropic 2)
    [0, diagonal, diagonal] first) = (half, half) := by decide

example : coords ((dot Rational 2).projectSpan (rational_dot_anisotropic 2)
    [] first) = (0, 0) := by decide

example : squaredDistance first (fun _ => half) = half := by decide

/-- No nonzero self-pairing hypothesis can be inferred from symmetry alone.
Over ℚ(i), the vector (1,i) is nonzero and pairs with itself to give zero. -/
def isotropic : Fin 2 → GaussianRational := fun i => if i = 0 then 1 else AdjoinI.i

theorem gaussian_dot_isotropic : ¬ (dot GaussianRational 2).Anisotropic := by
  intro h
  have hz : (dot GaussianRational 2).pair isotropic isotropic = 0 := by decide
  exact one_ne_zero (K := GaussianRational) (congrFun (h isotropic hz) 0)

example (n : Nat) (xs : List (Fin n → Rational)) :
    (Subspace.span Rational xs).IsBasis
      ((dot Rational n).gramSchmidt (rational_dot_anisotropic n) xs) :=
  (dot Rational n).gramSchmidt_basis _ xs

example (n : Nat) (xs : List (Fin n → Rational)) (x : Fin n → Rational) :
    let p := (dot Rational n).projectSpan (rational_dot_anisotropic n) xs x
    ∀ y ∈ Subspace.span Rational xs, squaredDistance x p ≤ squaredDistance x y :=
  fun y hy => (rational_best_approximation xs x y hy).1

example (n : Nat) (x y : Fin n → Rational) :
    fsum (fun i => x i * y i) * fsum (fun i => x i * y i) ≤
      fsum (fun i => x i * x i) * fsum (fun i => y i * y i) :=
  rational_cauchy_schwarz x y

example (n : Nat) (xs : List (Fin n → Rational)) :
    ((dot Rational n).projectSpan (rational_dot_anisotropic n) xs).ker =
      (dot Rational n).perp (Subspace.span Rational xs) :=
  (dot Rational n).projectSpan_ker _ xs

end TsumugiTest.Orthogonal
