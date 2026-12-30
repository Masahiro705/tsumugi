import Tsumugi.Linear.Basis
import Tsumugi.Algebra.Numbers

/-! Boundary cases, the usual coordinate convention, and rank-nullity. -/

namespace TsumugiTest.Basis

open Tsumugi Tsumugi.Subspace

universe u v

example : (top Rational (Fin 0 → Rational)).IsBasis [] :=
  standard_basis Rational 0

example (uc : UniqueChoice.{0}) :
    (dimension uc).Graph (top Rational (Fin 0 → Rational)) 0 :=
  (dimension_graph uc).mpr (hasDimension_fin Rational 0)

example : ¬ (top Rational (Fin 2 → Rational)).HasDimension 0 :=
  fun h => Nat.succ_ne_zero 1 ((hasDimension_fin Rational 2).unique h)

example (K : Type u) [Semiring K] [NontrivialSemiring K] {V : Type v} [AddCommMonoid V] [Module K V] (x : V) :
    ¬ LinearIndependent K [x, x] := by
  intro h
  have hw := Subspace.IndependentMod.independentOver h
  exact one_ne_zero (hw.2.1 1
    ((one_smul (R := K) x).symm ▸ (bot K V).mem_adjoin x))

example (K : Type u) [Semiring K] {n : Nat} (x : Fin n → K) (uc : UniqueChoice.{u}) :
    ((standard_basis K n).coordinates uc).Graph x x :=
  ((standard_basis K n).coordinates_graph uc x x).mpr (Matrix.standard_expansion x)

example (K : Type u) [CommRing K] [IsField K] {n : Nat} (A : Matrix K n n) :
    Function.Injective A.toLinearMap ↔ Function.Surjective A.toLinearMap :=
  A.toLinearMap.injective_iff_surjective_of_dimension_eq
    (hasDimension_fin K n) (hasDimension_fin K n)

/-- Discarding the first coordinate has rank n, even for n = 0. -/
def dropFirst (K : Type u) [Semiring K] (n : Nat) :
    LinearMap K (Fin (n+1) → K) (Fin n → K) where
  toFun x i := x i.succ
  map_add _ _ := rfl
  map_smul _ _ := rfl

theorem dropFirst_rank (K : Type u) [Semiring K] (n : Nat) :
    (dropFirst K n).range.HasDimension n := by
  have h : Function.Surjective (dropFirst K n) :=
    fun y => ⟨Fin.cases (motive := fun _ => K) 0 y, rfl⟩
  rw [(dropFirst K n).surjective_iff_range_eq_top.mp h]
  exact hasDimension_fin K n

theorem dropFirst_nullity (K : Type u) [Semiring K] (n : Nat) :
    (dropFirst K n).ker.HasDimension 1 := by
  let e : Fin (n+1) → K := Fin.cases (motive := fun _ => K) 1 (fun _ => 0)
  refine ⟨[e], ⟨?_, ?_⟩, rfl⟩
  · intro p q s t hs ht he i
    rw [show s = 0 from hs, show t = 0 from ht, add_zero, add_zero,
      listCombination, listCombination, listCombination, listCombination, add_zero, add_zero] at he
    have hi : i = Coordinates.first := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt))
    rw [hi]
    exact (mul_one _).symm.trans ((congrFun he 0).trans (mul_one _))
  · apply Subspace.ext
    intro x
    constructor
    · apply span_le
      intro y hy
      have h : y = e := List.mem_singleton.mp hy
      rw [h]
      exact (dropFirst K n).mem_ker e |>.mpr rfl
    · intro hx
      refine ⟨x 0, 0, rfl, ?_⟩
      rw [add_zero]
      funext i
      induction i using Fin.cases with
      | zero => exact (mul_one (x 0)).symm
      | succ i =>
        exact (congrFun ((dropFirst K n).mem_ker x |>.mp hx) i).trans (mul_zero (x 0)).symm

theorem dropFirst_sum (K : Type u) [CommRing K] [NontrivialSemiring K] (n : Nat) : n + 1 = 1 + n :=
  (dropFirst K n).rank_nullity (hasDimension_fin K (n + 1))
    (dropFirst_nullity K n) (dropFirst_rank K n)

end TsumugiTest.Basis
