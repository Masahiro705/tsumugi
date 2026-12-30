import Tsumugi.Linear
import TsumugiTactic.Audit

/-! Keep laws, operations and decisions independent at elaboration time. -/

open Tsumugi Tsumugi.Subspace

#tsumugi_check IsField.uniqueInverse []
#tsumugi_check IsField.toField []
#tsumugi_check Field.inv_agrees []
#tsumugi_inputs IsField.toField [UniqueChoice]
#tsumugi_inputs LinearMap.eigenvalue_unique [StableZero]
#tsumugi_inputs LinearMap.independent_eigenvectors [StableZero]
#tsumugi_inputs Matrix.eigenvalue_iff_det [ZeroCases]
#tsumugi_inputs Matrix.det_zero_of_null_vector [StableZero]
#tsumugi_inputs Matrix.injective_iff_left_inverse [ZeroCases]
#tsumugi_inputs Matrix.injective_iff_surjective []
#tsumugi_inputs Matrix.det_criterion_one_iff_isField []
#tsumugi_check Matrix.det_criterion_one_iff_isField [propext, Quot.sound]
#tsumugi_check Subspace.dimension_unique_iff_nontrivial [propext, Quot.sound]
#tsumugi_inputs LinearMap.injective_iff_surjective_of_dimension_eq []
#tsumugi_check LinearMap.injective_iff_surjective_of_dimension_eq [propext, Quot.sound]
#tsumugi_check LinearMap.eigenvalue_unique_iff_stableZero [Quot.sound]
#tsumugi_check Matrix.ranks_iff_zero_cases [propext, Quot.sound]
#tsumugi_check Matrix.descriptions_iff_zero_cases [propext, Quot.sound]
#tsumugi_check Subspace.rank_nullity_line_iff_em [propext, Quot.sound]

namespace TsumugiTest.FieldLayers

universe u

example (K : Type u) [CommRing K] [IsField K] (uc : UniqueChoice.{u}) (a : K) (h : a ≠ 0) :
    a * @Field.inv K (IsField.toField K uc) a h = 1 := by
  fail_if_success
    have _ : Field K := inferInstance
  letI := IsField.toField K uc
  exact mul_inv_cancel a h

example (K : Type u) [Field K] (a : K) (h : a ≠ 0) : a * Field.inv a h = 1 := by
  fail_if_success
    have _ : DecidableEq K := inferInstance
  fail_if_success
    have _ : ZeroCases K := inferInstance
  exact mul_inv_cancel a h

example (K : Type u) [CommRing K] [IsField K] [ZeroCases K]
    {m n : Nat} (A : Matrix K m n) :
    ∃ r k, A.toLinearMap.range.HasDimension r ∧ A.toLinearMap.ker.HasDimension k ∧ r + k = n := by
  fail_if_success
    have _ : DecidableEq K := inferInstance
  exact A.exists_rank_nullity ZeroCases.cases_zero

example (K : Type u) [CommRing K] [IsField K] {n : Nat} (A : Matrix K n n) :
    A.det ≠ 0 ↔ ∃ B, Matrix.IsInverse A B :=
  A.det_ne_zero_iff

example (K : Type u) [CommRing K] [IsField K] [StableZero K] {n : Nat}
    (A : Matrix K n n) (x : Fin n → K) (hn : x ≠ 0) (hx : A.act x = 0) :
    A.det = 0 := by
  fail_if_success
    have _ : ZeroCases K := inferInstance
  exact A.det_zero_of_null_vector x hn hx

/-- Full column rank over the integers does not give a right inverse. -/
def twice : Matrix Int 1 1 := Matrix.of fun _ _ => 2

theorem twice_boundary : twice.HasRank 1 ∧ ¬ Function.Surjective twice.act := by
  have hd : twice.det = 2 := twice.det_one
  constructor
  · apply twice.injective_iff_hasRank_cols.mp
    apply twice.injective_iff_det_regular.mpr
    intro z hz
    rw [hd] at hz
    omega
  · intro hs
    obtain ⟨d, he⟩ := twice.invertible_iff_det_unit.mp (twice.surjective_iff_invertible.mp hs)
    rw [hd] at he
    omega

end TsumugiTest.FieldLayers
