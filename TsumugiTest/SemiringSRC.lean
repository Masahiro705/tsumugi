import Tsumugi.Linear.Basis
import Tsumugi.Linear.Matrix.FreeRank
import Tsumugi.Algebra.Numbers.Instances
import TsumugiTactic.Audit

/-! Logical budgets, dependency guards, and boundaries of the semiring results. -/
open Tsumugi
#tsumugi_check BalancedElimination.collapse []
#tsumugi_check BalancedElimination.one_eq_zero_of_wide []
#tsumugi_check BalancedElimination.strongRankCondition []
#tsumugi_check BalancedElimination.le_of_separates_multiples []
#tsumugi_check LinearMap.le_of_fin_injective [Quot.sound]
#tsumugi_check Matrix.cols_le_rows_of_injective [propext, Quot.sound]
#tsumugi_check Subspace.IndependentMod.le_of_scaled_presentations []
#tsumugi_check Subspace.IndependentMod.length_le []
#tsumugi_check Subspace.IndependentMod.length_le_scaled []
#tsumugi_check BalancedElimination.preservesOn_iff []
#tsumugi_check linearIndependent_iff_independentOver []
#tsumugi_check LinearIndependent.length_le_of_difference_span []
#tsumugi_check Subspace.IsBasis.length_eq []
#tsumugi_inputs BalancedElimination.strongRankCondition []
#tsumugi_inputs LinearMap.le_of_fin_injective []
#tsumugi_inputs Matrix.cols_le_rows_of_injective []
#tsumugi_inputs Subspace.IndependentMod.length_le []
#tsumugi_inputs Subspace.IndependentMod.length_le_scaled []
#tsumugi_inputs Subspace.IsBasis.length_eq []

#tsumugi_check LinearMap.rank_nullity_of_kNormal [propext, Quot.sound]
#tsumugi_inputs LinearMap.rank_nullity_of_kNormal []
#tsumugi_inputs LinearMap.dimension_le_of_injective []
#tsumugi_check Subspace.dimension_unique_iff_nontrivial [propext, Quot.sound]

open Lean in
run_cmd do
  let forbidden := #[`Classical, `Tsumugi.EM, `Tsumugi.IsField, `Tsumugi.ZeroCases,
    `Tsumugi.Field, `Tsumugi.Matrix.det, `Tsumugi.Matrix.detp, `Tsumugi.CommRing,
    `Tsumugi.AddCommGroup, `Tsumugi.Subspace.IndependentOver.length_le, `Tsumugi.StableZero,
    `Tsumugi.UniqueChoice, `Div.div, `HDiv.hDiv, `Inv.inv]
  for root in #[``BalancedElimination.collapse, ``BalancedElimination.strongRankCondition,
      ``LinearMap.le_of_fin_injective, ``Matrix.cols_le_rows_of_injective,
      ``Subspace.IndependentMod.length_le_scaled, ``Subspace.IsBasis.length_eq,
      ``Matrix.HasRank.transpose_eq, ``Subspace.dimension_unique_iff_nontrivial,
      ``LinearMap.rank_nullity_of_kNormal, ``Matrix.mul_eq_identity_comm,
      ``LinearMap.injective_of_surjective_of_dimension_eq] do
    let idx ← ofExcept (TsumugiTactic.Dependencies.index (← getEnv) #[root])
    let bad := idx.visited.toArray.filter fun x => forbidden.any (fun p => p.isPrefixOf x)
    unless bad.isEmpty do throwError "{root} uses unexpected dependencies {bad}"

/-! Regression over the Boolean semiring. The sequential one-sided
condition admits 11,10,01 although 10 and 01 already span all three.
These instances are local to this namespace. -/
namespace SemiringSRCTest
local instance : CommSemiring Bool where
  zero := false
  one := true
  add := (· || ·)
  mul := (· && ·)
  add_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_comm a b := by cases a <;> cases b <;> rfl
  zero_add a := by cases a <;> rfl
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_add a b c := by cases a <;> cases b <;> cases c <;> rfl
  add_mul a b c := by cases a <;> cases b <;> cases c <;> rfl
  zero_mul a := by cases a <;> rfl
  mul_zero a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

local instance : NontrivialSemiring Bool := ⟨fun h => Bool.noConfusion h⟩

private def x : Bool → Bool := fun _ => true
private def y : Bool → Bool := fun i => !i
private def z : Bool → Bool := fun i => i
private def S := Subspace.bot Bool (Bool → Bool)

private theorem weak : S.IndependentOver [x,y,z] := by
  refine ⟨?_, ?_, ?_, trivial⟩
  · intro a h
    cases a with
    | false => rfl
    | true => exact Bool.noConfusion (congrFun (show true • x = 0 from h) false)
  · rintro a ⟨b,v,hv,e⟩
    rw [show v = 0 from hv, add_zero] at e
    cases a with
    | false => rfl
    | true =>
      cases b with
      | false => exact Bool.noConfusion (congrFun e false)
      | true => exact Bool.noConfusion (congrFun e true)
  · rintro a ⟨b,_,⟨c,v,hv,rfl⟩,e⟩
    rw [show v = 0 from hv, add_zero] at e
    cases a with
    | false => rfl
    | true =>
      cases c with
      | false =>
        cases b <;> exact Bool.noConfusion (congrFun e true)
      | true =>
        cases b <;> exact Bool.noConfusion (congrFun e false)

private theorem spanned : S.spanFrom [x,y,z] ≤ S.spanFrom [y,z] := by
  have hy : y ∈ S.spanFrom [y,z] := S.mem_spanFrom (.head _)
  have hz : z ∈ S.spanFrom [y,z] := S.mem_spanFrom (.tail _ (.head _))
  have hx : x ∈ S.spanFrom [y,z] := by
    rw [show x = y+z from funext fun i => by cases i <;> rfl]
    exact (S.spanFrom [y,z]).add_mem hy hz
  exact Subspace.adjoin_le (Subspace.adjoin_le
    (Subspace.adjoin_le (S.le_spanFrom [y,z]) hx) hy) hz

theorem boolean_counterexample :
    S.IndependentOver [x,y,z] ∧ S.spanFrom [x,y,z] ≤ S.spanFrom [y,z] ∧
    ¬ S.IndependentMod [x,y,z] :=
  ⟨weak, spanned, fun h => Nat.not_succ_le_self 2 (h.length_le spanned)⟩

#tsumugi_check boolean_counterexample [Quot.sound]
end SemiringSRCTest
