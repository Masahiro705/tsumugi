import Tsumugi.Linear.Determinant.Adjugate
import Tsumugi.Linear.Inverse

/-!
# Determinants, invertibility and eigenvalues

The elementary statements in Determinant.Adjugate use only properties of
the scalar ring. Here the adjugate formula returns an actual inverse on
its nonzero domain and is compared to elimination when equality is decidable.
-/

namespace Tsumugi.Matrix
universe u
variable {K : Type u} {n : Nat} [Field K]

/-- Adjugate inversion needs a proof for this one input. In particular,
it works over fields without a general decision on scalar equality. -/
def inverseByDet : PartialMap (Matrix K n n) (Matrix K n n) where
  Defined A := det A ≠ 0
  eval A h := scale (Field.inv (det A) h) (adjugate A)

theorem inverseByDet_spec (A : Matrix K n n) (h : det A ≠ 0) :
    IsInverse A (inverseByDet.eval A h) :=
  inverse_of_det_unit A _ (inv_mul_cancel (det A) h)

theorem inverseByDet_graph (A B : Matrix K n n) :
    inverseByDet.Graph A B ↔ IsInverse A B := by
  constructor
  · rintro ⟨h, rfl⟩
    exact inverseByDet_spec A h
  · intro h
    have he := det_ne_zero_of_right_inverse h.1
    exact ⟨he, (inverseByDet_spec A he).unique h⟩

theorem inverseByDet_agrees_two (A : Matrix K 2 2) (h : det A ≠ 0) :
    inverseByDet.eval A h = inverse2.eval A h :=
  (inverseByDet_spec A h).unique (inverse2_spec A h)

/-- Cramer's rule with its nonzero denominator visible. -/
theorem cramer (A : Matrix K n n) (b : Fin n → K) (h : det A ≠ 0) (j : Fin n) :
    act (inverseByDet.eval A h) b j = Field.inv (det A) h * det (replaceColumn A j b) := by
  change act (scale (Field.inv (det A) h) (adjugate A)) b j = _
  rw [act_scale, det_replaceColumn]
  rfl

variable [DecidableEq K]

theorem inverseByDet_agrees (A : Matrix K n n) (h : det A ≠ 0) :
    inverse? A = some (inverseByDet.eval A h) :=
  (inverse?_eq_some_iff A _).mpr (inverseByDet_spec A h)

theorem inverse?_none_iff_det (A : Matrix K n n) : inverse? A = none ↔ det A = 0 := by
  rw [inverse?_eq_none_iff, ← det_ne_zero_iff]
  exact Decidable.not_not

theorem det_ne_zero_iff_full_rank (A : Matrix K n n) : det A ≠ 0 ↔ A.rank = n :=
  (det_ne_zero_iff A).trans
    ((injective_iff_invertible A).symm.trans (injective_iff_rank_eq_cols A))

end Tsumugi.Matrix
