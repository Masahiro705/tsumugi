import Tsumugi.Linear.Rank
import Tsumugi.Linear.Matrix.Determinant
import Tsumugi.Algebra.Numbers

/-! Consistent, inconsistent, dependent, empty and rectangular systems. -/
namespace TsumugiTest.Solve
open Tsumugi
open Tsumugi.Matrix (two of)
open Tsumugi.Rational (ofInt frac)

def A : Matrix Rational 2 2 := two (ofInt 2) 1 1 (-1)
def b : Fin 2 → Rational := fun i => if i = 0 then 1 else 0

theorem thirds : (A.solve? b).map (fun x => (x 0, x 1)) =
    some (frac 1 3 (by decide), frac 1 3 (by decide)) := by decide

def repeated : Matrix Rational 2 2 := two 1 1 1 1

theorem contradictory : repeated.solve? b = none := by
  have h : (repeated.solve? b).isSome = false := by decide
  exact Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp h)

theorem no_solution : ¬ ∃ x, repeated.act x = b :=
  (repeated.solve?_eq_none_iff b).mp contradictory

theorem consistent : (repeated.solve? (fun _ => 1)).isSome := by decide

def wide : Matrix Rational 2 3 :=
  of fun i j => if j.val = i.val ∨ j.val = 2 then 1 else 0

example : wide.rank = 2 := by decide
example : wide.nullity = 1 := by decide
example : repeated.rank = 1 := by decide
example : repeated.nullity = 1 := by decide
example : (Matrix.zero Rational 0 3).rank = 0 := by decide
example : (Matrix.zero Rational 2 0).rank = 0 := by decide
example : (Matrix.zero Rational 2 0).solve? b = none := by
  apply Option.isNone_iff_eq_none.mp
  decide
example : ((Matrix.zero Rational 0 3).solve? 0).isSome := by decide
example : ((Matrix.zero Rational 1 0).solve? 0).isSome := by decide

example {K : Type} [Field K] [DecidableEq K] {m n : Nat} (M : Matrix K m n) :
    M.rank + M.nullity = n := M.rank_nullity

end TsumugiTest.Solve
