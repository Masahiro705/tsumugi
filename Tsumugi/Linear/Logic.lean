import Tsumugi.Linear.Quotient.Dimension
import Tsumugi.Linear.Basis.Standard

/-!
# The logical cost of arbitrary subspaces

Subspaces of the line may carry arbitrary membership predicates. Even
when scalar equality is decidable, a finite basis of every subspace
of the line would decide arbitrary propositions in Prop.
-/

namespace Tsumugi.Subspace

universe u

/-- The subspace that contains the whole line exactly when P holds. -/
def conditionalLine (K : Type u) [Semiring K] (P : Prop) : Subspace K (Fin 1 → K) where
  carrier x := x = 0 ∨ P
  zero_mem := .inl rfl
  add_mem := by
    rintro _ _ (rfl | hp) (rfl | hq)
    · exact .inl (zero_add _)
    · exact .inr hq
    · exact .inr hp
    · exact .inr hp
  smul_mem := by
    rintro a _ (rfl | hp)
    · exact .inl (smul_zero a)
    · exact .inr hp

/-- Reading an empty or a nonempty basis is enough to resolve P.
No field laws are needed for this direction. -/
theorem cases_of_conditional_dimension {K : Type u} [Semiring K] [NontrivialSemiring K]
    {P : Prop} {n : Nat} (h : (conditionalLine K P).HasDimension n) : P ∨ ¬ P := by
  obtain ⟨xs, hx, _⟩ := h
  cases xs with
  | nil =>
    right
    intro hp
    have hm : (fun _ : Fin 1 => (1 : K)) ∈ conditionalLine K P := Or.inr hp
    rw [← hx.spans] at hm
    exact one_ne_zero (congrFun (show (fun _ : Fin 1 => (1 : K)) = 0 from hm) 0)
  | cons x xs =>
    left
    have hm : x = 0 ∨ P := hx.mem (.head _)
    exact hm.resolve_left fun e =>
      one_ne_zero ((IndependentMod.independentOver hx.independent).1 1 (by rw [e, smul_zero]; rfl))

/-- Universal finite-dimensionality of subspaces of the line has the
strength of excluded middle, for each fixed field of scalars. -/
theorem line_dimensions_iff_em (K : Type u) [CommRing K] [IsField K] :
    (∀ S : Subspace K (Fin 1 → K), ∃ n, S.HasDimension n) ↔ EM := by
  constructor
  · intro h P
    obtain ⟨n, hn⟩ := h (conditionalLine K P)
    exact cases_of_conditional_dimension hn
  · intro em S
    obtain ⟨k, _, hk, _, _⟩ := S.dimension_quotient em (hasDimension_fin K 1)
    exact ⟨k, hk⟩

/-- This version quantifies over every codomain in the same universe,
including all quotients by arbitrary subspaces. A finite matrix with specified
coordinates is a different problem. -/
theorem rank_nullity_line_iff_em (K : Type u) [CommRing K] [IsField K] :
    (∀ (W : Type u) [AddCommGroup W] [Module K W] (f : LinearMap K (Fin 1 → K) W),
      ∃ k r, f.ker.HasDimension k ∧ f.range.HasDimension r ∧ 1 = k + r) ↔ EM := by
  constructor
  · intro h
    apply (line_dimensions_iff_em K).mp
    intro S
    obtain ⟨k, _, hk, _, _⟩ := h S.Cosets S.projection
    rw [S.projection_ker] at hk
    exact ⟨k, hk⟩
  · intro em W _ _ f
    exact f.rank_nullity_of_finite em (hasDimension_fin K 1)

end Tsumugi.Subspace
