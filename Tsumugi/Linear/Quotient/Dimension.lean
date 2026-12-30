import Tsumugi.Linear.Quotient.Isomorphism
import Tsumugi.Linear.Basis.RankNullity

/-!
# Dimensions under inclusions and quotients

The finite dimension of a subspace agrees with the finite dimension
of its carrier type. Passing to a quotient or to an isomorphic copy
is always explicit.
-/

namespace Tsumugi

universe u v w
variable {K : Type u} {V : Type v} {W : Type w}
  [CommRing K] [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W] {n : Nat}

namespace LinearMap
open Subspace

variable (f : LinearMap K V W)

theorem basis_range_of_injective (hi : Function.Injective f) {xs : List V}
    (h : (top K V).IsBasis xs) : f.range.IsBasis (xs.map f) := by
  constructor
  · apply (independentOver_comap f (bot K W) xs).mp
    change f.ker.IndependentOver xs
    rw [f.injective_iff_ker_eq_bot.mp hi]
    exact h.independent
  · have hle : span K (xs.map f) ≤ f.range := by
      apply span_le
      intro y hy
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hy
      exact ⟨x, rfl⟩
    have hge := f.range_le_span_map
      (show top K V ≤ span K xs by rw [h.spans]; exact fun {_} hx => hx)
    exact Subspace.ext fun _ => ⟨fun hx => hle hx, fun hx => hge hx⟩

theorem dimension_range_of_injective (hi : Function.Injective f) :
    f.range.HasDimension n ↔ (top K V).HasDimension n := by
  constructor
  · intro hr
    have hk : f.ker.HasDimension 0 := hasDimension_zero_iff.mpr (f.injective_iff_ker_eq_bot.mp hi)
    have h := f.hasDimension_of_ker_range hk hr
    rwa [Nat.zero_add] at h
  · rintro ⟨xs, hx, rfl⟩
    exact ⟨_, f.basis_range_of_injective hi hx, by rw [List.length_map]⟩

theorem dimension_of_bijective (hi : Function.Injective f) (hs : Function.Surjective f) :
    (top K V).HasDimension n ↔ (top K W).HasDimension n := by
  rw [← f.surjective_iff_range_eq_top.mp hs, f.dimension_range_of_injective hi]

end LinearMap

namespace Subspace

variable (S : Subspace K V)

theorem dimension_space_iff : (top K S.Space).HasDimension n ↔ S.HasDimension n := by
  rw [← S.inclusion.dimension_range_of_injective S.inclusion_injective, S.inclusion_range]

/-- A quotient by a finite-dimensional subspace of a finite-dimensional
space has the expected dimension, stated additively. -/
theorem dimension_quotient_add [NontrivialSemiring K] {k q : Nat} (hv : (top K V).HasDimension n)
    (hs : S.HasDimension k) (hq : (top K S.Cosets).HasDimension q) :
    n = k + q := by
  apply S.projection.rank_nullity hv
  · rw [S.projection_ker]
    exact hs
  · rw [S.projection.surjective_iff_range_eq_top.mp S.projection_surjective]
    exact hq

theorem dimension_quotient [IsField K] (em : EM) (hv : (top K V).HasDimension n) :
    ∃ k q, S.HasDimension k ∧ (top K S.Cosets).HasDimension q ∧ n = k + q := by
  obtain ⟨k, q, hk, hq, e⟩ := S.projection.rank_nullity_of_finite em hv
  rw [S.projection_ker] at hk
  rw [S.projection.surjective_iff_range_eq_top.mp S.projection_surjective] at hq
  exact ⟨k, q, hk, hq, e⟩

end Subspace

theorem LinearMap.dimension_quotient_ker (f : LinearMap K V W) :
    (Subspace.top K f.ker.Cosets).HasDimension n ↔ f.range.HasDimension n :=
  (f.firstIso.dimension_of_bijective f.first_isomorphism.1 f.first_isomorphism.2).trans
    f.range.dimension_space_iff

end Tsumugi
