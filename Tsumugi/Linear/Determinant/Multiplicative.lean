import Tsumugi.Linear.Determinant.Expansion

/-!
# The determinant is the normalized alternating form

Expand the first argument in the standard basis. A shear eliminates its
coordinate from every remaining vector. The resulting form lives in one
dimension less. Moving the chosen basis vector to the front accounts
for the cofactor sign.
-/

namespace Tsumugi
universe u
variable {R : Type u} {n : Nat} [CommRing R]
open Matrix Matrix.Expansion Tuple

namespace Alternating

/-- Every alternating form on n vectors in Rⁿ is determined by its value
on the standard basis. No normalization, cancellation or division is assumed. -/
theorem volume_formula {f : (Fin n → Fin n → R) → R} (h : Alternating f)
    (rows : Fin n → Fin n → R) : f rows = volume rows * f (unitVector R) := by
  induction n with
  | zero =>
    have e : rows = unitVector R := funext fun i => Fin.elim0 i
    change f rows = 1 * f (unitVector R)
    rw [one_mul, e]
  | succ n ih =>
    let x := rows 0
    let t := fun i : Fin n => rows i.succ
    have slice (j : Fin (n+1)) :
        f (cons (unitVector R j) t) =
          sign j.val * (volume (fun i => project j (t i)) * f (unitVector R)) := by
      let g (u : Fin n → Fin n → R) := f (cons (unitVector R j)
        (fun i => insertZero j (u i)))
      have hg : Alternating g := (h.rest (unitVector R j)).precomp (insertZero j)
      have e : g (unitVector R) = sign j.val * f (unitVector R) := by
        unfold g
        simp only [insert_unit]
        exact h.rotate (unitVector R) j
      have hs := h.shear (unitVector R j) (fun z => insertZero j (project j z))
        (fun z => -z j) (insert_project j) t
      calc
        _ = g (fun i => project j (t i)) := hs.symm
        _ = _ := by rw [ih hg, e, mul_left_comm]
    calc
      f rows = f (cons x t) := congrArg f (eta rows).symm
      _ = fsum (fun j => f (cons (x j • unitVector R j) t)) := by
        rw [← h.map_sum, standard_expansion]
      _ = volume (cons x t) * f (unitVector R) := by
        rw [expand, fsum_mul]
        apply congrArg fsum
        funext j
        rw [h.smul, slice]
        simp only [Tsumugi.mul_assoc]
      _ = _ := by rw [show cons x t = rows from eta rows]

theorem normalized_eq_det {f : (Fin n → Fin n → R) → R} (h : Alternating f)
    (h₁ : f (unitVector R) = 1) (A : Matrix R n n) : f A.entry = det A := by
  rw [h.volume_formula, h₁, mul_one]
  rfl

end Alternating

namespace Matrix

/-- Right multiplication acts by the same linear map on each row. -/
theorem mul_rows (A B : Matrix R n n) :
    mul A B = of (fun i => B.transpose.toLinearMap (A i)) := by
  apply ext
  intro i j
  exact congrArg fsum (funext fun k => mul_comm (A i k) (B k j))

/-- Multiplicativity over arbitrary commutative rings in all dimensions. -/
theorem det_mul (A B : Matrix R n n) : det (mul A B) = det A * det B := by
  let g := fun rows : Fin n → Fin n → R =>
    volume (fun i => B.transpose.toLinearMap (rows i))
  have h : Alternating g := (det_alternating R n).precomp B.transpose.toLinearMap
  have hg (C : Matrix R n n) : g C.entry = det (mul C B) :=
    congrArg det (mul_rows C B).symm
  have e : g (unitVector R) = det B := (hg (identity R n)).trans (congrArg det (identity_mul B))
  rw [← hg, h.volume_formula, e]
  rfl

end Matrix
end Tsumugi
