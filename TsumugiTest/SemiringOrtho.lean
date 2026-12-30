import Tsumugi.Linear.Determinant.Multiplicative
import Tsumugi.Linear.Orthogonal
import Tsumugi.Linear.Logic
import TsumugiTactic.Audit

/-!
# Semiring boundaries for alternating and symmetric forms

The natural numbers admit orthogonal coordinate projections and the
balanced polynomial identity, but no normalized determinant of order
at least two with the usual alternating property.
-/

namespace TsumugiTest.SemiringOrtho
open Tsumugi Tsumugi.SymmetricForm

#tsumugi_check SymmetricForm.independentMod_of_cancel []
#tsumugi_check SymmetricForm.independent_of_cancel []
#tsumugi_check SymmetricForm.projectionWith_self []
#tsumugi_check SymmetricForm.projectionWith_selfAdjoint []
#tsumugi_check SymmetricForm.projectionSum_eq_iff [propext, Quot.sound]
#tsumugi_check SymmetricForm.projectSpan_eq_projectionSum [propext, Quot.sound]
#tsumugi_inputs SymmetricForm.projectionSum_eq_iff []
#tsumugi_check Alternating.eq_of_basis [propext, Quot.sound]
#tsumugi_check Alternating.exists_normalized_iff [propext, Quot.sound]
#tsumugi_inputs Alternating.exists_normalized_iff []
#tsumugi_inputs Matrix.cayleyHamilton_two_balanced []

example (n : Nat) :
    ¬ ∃ f : (Fin (n+2) → Fin (n+2) → Nat) → Nat,
      Alternating f ∧ f (Matrix.unitVector Nat) = 1 := by
  intro h
  obtain ⟨c, hc⟩ := ((Alternating.exists_normalized_iff Nat n).mp h).2
  rw [Nat.add_comm] at hc
  exact Nat.succ_ne_zero c hc

example (A : Matrix Nat 2 2) :
    Matrix.add (A.mul A) (Matrix.scale (A 0 0 * A 1 1) (Matrix.identity Nat 2)) =
      Matrix.add (Matrix.scale A.trace A)
        (Matrix.scale (A 0 1 * A 1 0) (Matrix.identity Nat 2)) :=
  Matrix.cayleyHamilton_two_balanced A

private def e₀ : Fin 2 → Nat := Matrix.unitVector Nat 0
private def e₁ : Fin 2 → Nat := Matrix.unitVector Nat 1

private theorem orthogonal : [e₀, e₁].Pairwise (fun u v => (dot Nat 2).pair u v = 0) :=
  List.pairwise_cons.mpr
    ⟨fun v hv => (List.mem_singleton.mp hv).symm ▸ (show (dot Nat 2).pair e₀ e₁ = 0 by decide),
      List.pairwise_singleton _ _⟩

private theorem normalized (u : Fin 2 → Nat) (hu : u ∈ [e₀, e₁]) :
    (dot Nat 2).pair u u = 1 := by
  rcases List.mem_cons.mp hu with rfl | hv
  · decide
  · rw [List.mem_singleton.mp hv]
    decide

example : LinearIndependent Nat [e₀, e₁] := by
  apply (dot Nat 2).independent_of_cancel orthogonal
  intro u hu a b h
  simpa only [normalized u hu, Nat.mul_one] using h

example : ((dot Nat 2).projectionWith e₀ 1 (by decide)).range = Subspace.span Nat [e₀] :=
  (dot Nat 2).projectionWith_range _ _ _

example : ((dot Nat 2).projectionWith e₀ 1 (by decide)).ker =
    (dot Nat 2).perp (Subspace.span Nat [e₀]) :=
  (dot Nat 2).projectionWith_ker _ _ _

private def coeffs : (dot Nat 2).Reciprocals [e₀, e₁] :=
  fun u hu => ⟨1, by rw [normalized u hu, Nat.one_mul]⟩

example (x : Fin 2 → Nat) : (dot Nat 2).projectionSum [e₀, e₁] coeffs x = x := by
  apply (dot Nat 2).projectionSum_fixed coeffs orthogonal
  change x ∈ Subspace.span Nat (List.ofFn (Matrix.unitVector Nat (n := 2)))
  rw [(Subspace.standard_basis Nat 2).spans]
  trivial

example (P : Prop) (n : Nat) (h : (Subspace.conditionalLine Nat P).HasDimension n) : P ∨ ¬P :=
  Subspace.cases_of_conditional_dimension h

end TsumugiTest.SemiringOrtho
