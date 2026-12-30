import Tsumugi.Linear.Matrix
import Tsumugi.Algebra.Numbers

/-! Shapes, order of arguments, and the boundary between zero and undefined. -/

namespace TsumugiTest.Matrix

open Tsumugi Tsumugi.Matrix

/-- A function can be supplied before the matrix is known. -/
def increment : Matrix Nat 1 2 → Matrix Nat 1 2 := Matrix.map Nat.succ

example : increment (Matrix.of fun _ j => j.val) 0 1 = 2 := rfl

example (A : Matrix Int 2 0) (B : Matrix Int 0 3) : mul A B = zero Int 2 3 :=
  mul_empty A B

example : det (zero Int 0 0) = 1 := rfl

example : det (zero Int 1 1) = 0 := det_zero 0

example (A : Matrix Nat 2 3) (B : Matrix Nat 3 2) :
    trace (mul A B) = trace (mul B A) := trace_mul_comm A B

example (A : Matrix Int 2 3) (B : Matrix Int 3 4) :
    toLinearMap (mul A B) = (toLinearMap A).comp (toLinearMap B) :=
  toLinearMap_mul A B

example (f : LinearMap Int (Fin 0 → Int) (Fin 3 → Int)) :
    toLinearMap (ofLinearMap f) = f := toLinearMap_ofLinearMap f

example : det (two (2 : Int) 3 5 7) = -1 := by decide

/-- All three cofactors contribute. -/
def sample3 : Matrix Int 3 3 := of fun i j =>
  if i = 0 then (if j = 0 then 1 else if j = 1 then 2 else 3)
  else if i = 1 then (if j = 0 then 0 else if j = 1 then 1 else 4)
  else (if j = 0 then 5 else if j = 1 then 6 else 0)

theorem sample3_det : det sample3 = 1 := by decide

def regular : Matrix Rational 2 2 := two (Rational.ofInt 2) 1 1 (Rational.ofInt 3)
def singular : Matrix Rational 2 2 := two 1 1 1 1

theorem regular_det : det regular = Rational.ofInt 5 := by decide

theorem singular_rejected : inverse2? singular = none :=
  (inverse2?_eq_none_iff singular).mpr (by decide)

theorem regular_inverse_entry :
    (inverse2? regular).map (fun B => B 0 1) = some (Rational.frac (-1) 5 (by decide)) :=
  by decide

theorem unique_solution (y : Fin 2 → Rational) :
    HasUnique (fun x => act regular x = y) :=
  (inverse2_spec regular (by decide)).hasUnique_solution y

theorem valid_zero :
    (inverse2? (identity Rational 2)).map (fun B => B 0 1) = some 0 := by decide

end TsumugiTest.Matrix
