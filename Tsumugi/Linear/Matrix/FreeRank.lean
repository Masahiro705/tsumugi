import Tsumugi.Linear.Basis.Standard
import Tsumugi.Linear.Matrix.DirectFinite
import Tsumugi.Linear.StrongRankCondition

/-!
# Matrices with finite free image

The two dimension bounds need no basis of the image. When a basis
exists, factor through its coordinate space. The two transposed
inequalities only compare ranks that have already been witnessed.
-/
namespace Tsumugi.Matrix
universe u
variable {K : Type u} {m n : Nat}

theorem linearCombination_columns [CommSemiring K] (A : Matrix K m n) :
    linearCombination K (fun j i => A i j) = A.toLinearMap := by
  apply LinearMap.ext
  intro x
  funext i
  change fsum (fun j => x j • (fun i => A i j)) i = fsum (fun j => A i j * x j)
  rw [fsum_apply]
  exact congrArg fsum (funext fun j => mul_comm (x j) (A i j))

theorem columns_independent_iff [CommSemiring K] (A : Matrix K m n) :
    LinearIndependent K (List.ofFn fun j i => A i j) ↔ Function.Injective A.act := by
  rw [linearIndependent_ofFn_iff, linearCombination_columns]
  rfl

theorem cols_le_rows_of_injective [CommSemiring K] [NontrivialSemiring K]
    {A : Matrix K m n} (h : Function.Injective A.act) : n ≤ m :=
  A.toLinearMap.le_of_fin_injective h

theorem transpose_injective_of_surjective [CommSemiring K]
    {A : Matrix K m n} (h : Function.Surjective A.act) : Function.Injective A.transpose.act := by
  obtain ⟨B, hB⟩ := (surjective_iff_right_inverse A).mp h
  have he := congrArg transpose hB
  rw [transpose_mul, transpose_identity] at he
  exact injective_of_left_inverse he

theorem rows_le_cols_of_surjective [CommSemiring K] [NontrivialSemiring K]
    {A : Matrix K m n} (h : Function.Surjective A.act) : m ≤ n :=
  cols_le_rows_of_injective (transpose_injective_of_surjective h)

section ImageRank
variable [CommSemiring K] {r s p : Nat}

/-- Rank as a relation certifying a finite free image.
The value is unique if the semiring is nontrivial. -/
abbrev HasRank (A : Matrix K m n) (r : Nat) := A.toLinearMap.range.HasDimension r

/-- Factor using a basis of the image, with no selection of infinitely
many coordinates. Both factors come with the required map properties. -/
theorem HasRank.factor {A : Matrix K m n} (h : A.HasRank r) :
    ∃ (B : Matrix K m r) (C : Matrix K r n),
      mul B C = A ∧ Function.Injective B.act ∧ Function.Surjective C.act := by
  obtain ⟨xs, hx, rfl⟩ := h
  let B := ofLinearMap (linearCombination K xs.get)
  have hb : (A.toLinearMap.range).IsBasis (List.ofFn xs.get) := by
    rw [Coordinates.ofFn_get]
    exact hx
  have he : B.toLinearMap.range = A.toLinearMap.range := by
    unfold B
    rw [toLinearMap_ofLinearMap]
    exact (Subspace.isBasis_ofFn_iff.mp hb).2
  have hi : Function.Injective B.toLinearMap := by
    unfold B
    rw [toLinearMap_ofLinearMap]
    exact (Subspace.isBasis_ofFn_iff.mp hb).1
  obtain ⟨C, hc⟩ := mul_eq_of_columns B A (by
    intro j
    change (fun i => A i j) ∈ B.toLinearMap.range
    rw [he]
    exact ⟨unitVector K j, act_unitVector A j⟩)
  refine ⟨B, C, hc, hi, ?_⟩
  intro y
  have hy : B.act y ∈ A.toLinearMap.range := by
    rw [← he]
    exact ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := hy
  refine ⟨x, hi ?_⟩
  change B.act (C.act x) = B.act y
  rw [← act_mul, hc]
  exact hx

theorem hasRank_rows_of_surjective {A : Matrix K m n} (h : Function.Surjective A.act) :
    A.HasRank m := by
  unfold HasRank
  rw [A.toLinearMap.surjective_iff_range_eq_top.mp h]
  exact Subspace.hasDimension_fin K m

theorem injective_iff_hasRank_cols (A : Matrix K m n) :
    Function.Injective A.act ↔ A.HasRank n := by
  constructor
  · intro h
    let b := fun j i => A i j
    refine ⟨List.ofFn b, ?_, List.length_ofFn⟩
    apply Subspace.isBasis_ofFn_iff.mpr
    rw [show linearCombination K b = A.toLinearMap from linearCombination_columns A]
    exact ⟨h, rfl⟩
  · intro h
    obtain ⟨B, C, e, hi, hs⟩ := HasRank.factor h
    intro x y he
    rw [← e, act_mul, act_mul] at he
    exact injective_of_surjective hs (hi he)

variable [NontrivialSemiring K]

theorem HasRank.le_inner {A : Matrix K m n} (h : A.HasRank r)
    (B : Matrix K m p) (C : Matrix K p n) (e : mul B C = A) : r ≤ p := by
  obtain ⟨xs, hx, rfl⟩ := h
  have hl : A.toLinearMap.range ≤ B.toLinearMap.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨C.act x, by change B.act (C.act x) = A.act x; rw [← act_mul, e]⟩
  rw [← linearCombination_columns B, ← Subspace.span_eq_range] at hl
  have hle := hx.length_le hl
  rwa [List.length_ofFn] at hle

theorem HasRank.le_rows {A : Matrix K m n} (h : A.HasRank r) : r ≤ m :=
  h.le_inner (identity K m) A (identity_mul A)

theorem HasRank.le_cols {A : Matrix K m n} (h : A.HasRank r) : r ≤ n :=
  h.le_inner A (identity K n) (mul_identity A)

theorem HasRank.transpose_le {A : Matrix K m n} (h : A.HasRank r) (ht : A.transpose.HasRank s) :
    s ≤ r := by
  obtain ⟨B, C, e, _, _⟩ := h.factor
  exact ht.le_inner C.transpose B.transpose
    ((transpose_mul B C).symm.trans (congrArg transpose e))

/-- If the row and column modules both have bases, the two lengths agree.
This statement allows zero divisors and needs no scalar equality tests. -/
theorem HasRank.transpose_eq {A : Matrix K m n} (h : A.HasRank r) (ht : A.transpose.HasRank s) :
    s = r :=
  Nat.le_antisymm (h.transpose_le ht) (ht.transpose_le h)

theorem HasRank.mul_le_left {A : Matrix K m n} {B : Matrix K n p} (h : A.HasRank r)
    (hm : (mul A B).HasRank s) : s ≤ r := by
  obtain ⟨C, D, e, _, _⟩ := h.factor
  exact hm.le_inner C (mul D B) ((mul_assoc C D B).symm.trans (congrArg (fun M => mul M B) e))

theorem HasRank.mul_le_right {A : Matrix K m n} {B : Matrix K n p} (h : B.HasRank r)
    (hm : (mul A B).HasRank s) : s ≤ r := by
  obtain ⟨C, D, e, _, _⟩ := h.factor
  exact hm.le_inner (mul A C) D ((mul_assoc A C D).trans (congrArg (mul A) e))

end ImageRank
end Tsumugi.Matrix
