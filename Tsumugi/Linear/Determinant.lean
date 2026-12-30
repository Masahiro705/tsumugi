import Tsumugi.Linear.Determinant.Adjugate
import Tsumugi.Linear.Inverse

/-!
# Determinants, invertibility and eigenvalues

A nonzero null vector gives a projection P with a zero row and A P = A.
Multiplicativity then gives det(A) = 0. Conversely, taking determinants
of a certified inverse rules out a zero determinant without any zero test.
-/

namespace Tsumugi.Matrix
universe u
variable {K : Type u} {n : Nat} [Field K]

theorem det_ne_zero_of_right_inverse {A B : Matrix K n n}
    (h : mul A B = identity K n) : det A ≠ 0 := by
  intro e
  have p := det_mul A B
  rw [h, det_identity, e, Tsumugi.zero_mul] at p
  exact zero_ne_one p.symm

/-- Supplying one nonzero coordinate suffices. P subtracts a multiple of
the null vector so that the i-th output coordinate is always zero. -/
theorem det_zero_of_null_coordinate (A : Matrix K n n) (x : Fin n → K)
    (hx : act A x = 0) (i : Fin n) (hi : x i ≠ 0) : det A = 0 := by
  let c := fun j => Field.inv (x i) hi * identity K n i j
  let P : Matrix K n n := of fun k j => identity K n k j + -(x k * c j)
  have hp : P i = 0 := by
    funext j
    change identity K n i j + -(x i * (Field.inv (x i) hi * identity K n i j)) = 0
    rw [← Tsumugi.mul_assoc, mul_inv_cancel, one_mul, add_neg_cancel]
  have he : mul A P = A := by
    apply ext
    intro k j
    change fsum (fun l => A k l * (identity K n l j + -(x l * c j))) = A k j
    have hz : fsum (fun l => A k l * x l) = 0 := congrFun hx k
    have hid : fsum (fun l => A k l * identity K n l j) = A k j :=
      congrArg (fun B : Matrix K n n => B k j) (mul_identity A)
    simp only [Tsumugi.mul_add, mul_neg, ← Tsumugi.mul_assoc, fsum_add, hid]
    rw [← fsum_hom Neg.neg neg_zero neg_add, ← fsum_mul, hz, Tsumugi.zero_mul, neg_zero,
      add_zero]
  have d := det_mul A P
  rwa [he, det_zero_row P i hp, Tsumugi.mul_zero] at d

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

theorem det_ne_zero_iff (A : Matrix K n n) : det A ≠ 0 ↔ ∃ B, IsInverse A B :=
  ⟨fun h => ⟨_, inverseByDet_spec A h⟩, fun ⟨_, h⟩ => det_ne_zero_of_right_inverse h.1⟩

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

theorem det_zero_of_null_vector (A : Matrix K n n) (x : Fin n → K)
    (hn : x ≠ 0) (hx : act A x = 0) : det A = 0 := by
  have he : ¬ ∀ i, x i = 0 := fun h => hn (funext h)
  obtain ⟨i, hi⟩ := Decidable.not_forall.mp he
  exact det_zero_of_null_coordinate A x hx i hi

theorem inverse?_none_iff_det (A : Matrix K n n) : inverse? A = none ↔ det A = 0 := by
  rw [inverse?_eq_none_iff, ← det_ne_zero_iff]
  exact Decidable.not_not

theorem det_ne_zero_iff_full_rank (A : Matrix K n n) : det A ≠ 0 ↔ A.rank = n :=
  (det_ne_zero_iff A).trans
    ((injective_iff_invertible A).symm.trans (injective_iff_rank_eq_cols A))

theorem det_ne_zero_iff_unique_solution (A : Matrix K n n) :
    det A ≠ 0 ↔ ∀ y, HasUnique (fun x => act A x = y) :=
  (det_ne_zero_iff A).trans (unique_solution_iff_invertible A).symm

theorem eigenvalue_iff_det (A : Matrix K n n) (a : K) :
    IsEigenvalue A a ↔ det (shift A a) = 0 :=
  (eigenvalue_iff A a).trans (inverse?_none_iff_det _)

end Tsumugi.Matrix
