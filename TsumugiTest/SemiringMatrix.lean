import Tsumugi.Algebra.Numbers.Instances
import Tsumugi.Linear.Eigen
import TsumugiTactic.Audit

/-! Matrix laws over a bare commutative semiring and boundaries over ℕ. -/
open Tsumugi

#tsumugi_check Matrix.Radical.of_fsum [propext]
#tsumugi_check Matrix.separates_of_mul_eq_scale_identity [propext, Quot.sound]
#tsumugi_check Matrix.mul_eq_identity_comm [propext, Quot.sound]
#tsumugi_check Matrix.injective_iff_hasRank_cols [propext, Quot.sound]
#tsumugi_check Matrix.HasRank.transpose_eq [propext, Quot.sound]
#tsumugi_check LinearMap.independent_eigenvectors_of_separation [propext, Quot.sound]
#tsumugi_inputs Matrix.mul_eq_identity_comm []
#tsumugi_inputs Matrix.surjective_iff_invertible []
#tsumugi_inputs Matrix.injective_iff_hasRank_cols []
#tsumugi_inputs Matrix.zero_cases_of_line_ranks []
#tsumugi_inputs LinearMap.independent_eigenvectors_of_separation []

namespace TsumugiTest.SemiringMatrix

open Matrix

section
universe u
variable {R : Type u} [CommSemiring R] {m n r s : Nat}

example (A B : Matrix R n n) (h : mul A B = identity R n) : IsInverse A B := by
  fail_if_success
    have _ : CommRing R := inferInstance
  fail_if_success
    have _ : NontrivialSemiring R := inferInstance
  fail_if_success
    have _ : ZeroCases R := inferInstance
  exact ⟨h, mul_eq_identity_comm h⟩

example (A : Matrix R m n) : A.HasRank n ↔ LinearIndependent R (List.ofFn fun j i => A i j) :=
  A.injective_iff_hasRank_cols.symm.trans A.columns_independent_iff.symm

example (A : Matrix R m n) (h : Function.Surjective A.act) :
    A.HasRank m ∧ A.transpose.HasRank m :=
  ⟨hasRank_rows_of_surjective h,
    A.transpose.injective_iff_hasRank_cols.mp (transpose_injective_of_surjective h)⟩

example [NontrivialSemiring R] (A : Matrix R m n)
    (h : A.HasRank r) (ht : A.transpose.HasRank s) : r ≤ m ∧ r ≤ n ∧ s = r :=
  ⟨h.le_rows, h.le_cols, h.transpose_eq ht⟩

example {V : Type u} [AddCommGroup V] [Module R V] (f : LinearMap R V V) (a : R) :
    f.eigenspace a = (f.shift a).ker := f.eigenspace_eq_ker_shift a

example (A : Matrix R n n) (a : R) (x : Fin n → R) :
    x ∈ A.eigenspace a ↔ A.act x = a • x := Iff.rfl

end

/-- The image consists of the numbers 2x + 3y. Its transpose has a
free image of rank one, yet the original image has no finite basis. -/
def coins : Matrix Nat 1 2 := of fun _ j => if j = 0 then 2 else 3

theorem transpose_free : coins.transpose.HasRank 1 := by
  apply coins.transpose.injective_iff_hasRank_cols.mp
  intro x y e
  have h : 2 * x 0 + 0 = 2 * y 0 + 0 := congrFun e 0
  funext i
  rw [show i = 0 by omega]
  omega

theorem image_not_free : ¬ ∃ r, coins.HasRank r := by
  rintro ⟨r, hr⟩
  have hle := hr.le_rows
  have cases : r = 0 ∨ r = 1 := by omega
  rcases cases with rfl | rfl
  · obtain ⟨B, C, e, _, _⟩ := hr.factor
    have bad : (0 : Nat) = 2 := congrArg (fun M : Matrix Nat 1 2 => M 0 0) e
    contradiction
  · obtain ⟨B, C, e, _, onto⟩ := hr.factor
    have divides (j : Fin 2) : B 0 0 ∣ coins 0 j := by
      refine ⟨C 0 j, ?_⟩
      rw [← e]
      exact Nat.add_zero _
    have unit : B 0 0 = 1 := Nat.eq_one_of_dvd_one
      (Nat.dvd_sub (show B 0 0 ∣ 3 from divides 1) (show B 0 0 ∣ 2 from divides 0))
    obtain ⟨x, hx⟩ := onto (fun _ => 1)
    have he : coins.act x 0 = 1 := by
      rw [← e, act_mul, hx]
      change B 0 0 * 1 + 0 = 1
      rw [unit]
    change 2 * x 0 + (3 * x 1 + 0) = 1 at he
    omega

/-- For two different natural eigenvalues the cross-product test
can be used without constructing negative coefficients. -/
example (f : LinearMap Nat (Fin 2 → Nat) (Fin 2 → Nat))
    (h : ∀ i : Fin 2, f (unitVector Nat i) = i.val • unitVector Nat i) :
    LinearIndependent Nat (List.ofFn (unitVector Nat (n := 2))) := by
  refine f.independent_eigenvectors_of_separation ?_ ?_ h
  · intro i c d z e
    have he : c * unitVector Nat i i + z i = d * unitVector Nat i i + z i := congrFun e i
    simp only [unitVector, ↓reduceIte, Nat.mul_one] at he
    exact Nat.add_right_cancel he
  · simp only [Fin.forall_fin_two]
    exact ⟨⟨fun ne => False.elim (ne rfl), fun _ c d e => by
      change 0 * c + 1 * d = 0 * d + 1 * c at e
      omega⟩, ⟨fun _ c d e => by
      change 1 * c + 0 * d = 1 * d + 0 * c at e
      omega, fun ne => False.elim (ne rfl)⟩⟩

end TsumugiTest.SemiringMatrix
