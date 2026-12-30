import Tsumugi.RCLike.Model
import Tsumugi.Linear.Basis.Dimension

/-!
# Finite free modules from scalar coordinates

The scalar action belongs to the given map, so it is local to each statement.
The reduction of the direction list to at most one entry is proved in
Directions. Only the passage from pointwise membership to equality of
subspaces requires extensionality here.
-/

namespace Tsumugi.RCLike
open Subspace

universe u v

section
variable {A : Type u} {V : Type v} [Semiring A] [AddCommMonoid V] [Module A V]

private theorem basis_of_pointwise {xs : List V}
    (h : LinearIndependent A xs ∧ ∀ x : V, x ∈ span A xs) :
    (top A V).IsBasis xs :=
  ⟨h.1, Subspace.ext fun x => ⟨fun _ => trivial, fun _ => h.2 x⟩⟩

end

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K]
    {s : ScalarMap R K} {i : K}

theorem IsReal.basis (h : IsReal s) :
    letI := s.module
    (top R K).IsBasis [1] := by
  letI := s.module
  exact basis_of_pointwise h.basis_pointwise

theorem IsComplex.basis (h : IsComplex s i) :
    letI := s.module
    (top R K).IsBasis [1, i] := by
  letI := s.module
  exact basis_of_pointwise (ScalarMap.basis_pair_pointwise (s := s) h.2)

theorem IsReal.dimension (h : IsReal s) :
    letI := s.module
    (top R K).HasDimension 1 :=
  ⟨[1], h.basis, rfl⟩

theorem IsComplex.dimension (h : IsComplex s i) :
    letI := s.module
    (top R K).HasDimension 2 :=
  ⟨[1, i], h.basis, rfl⟩

/-- The alternative stays in Prop. No dimension function or orientation is
selected, and over the zero ring the two alternatives may overlap. -/
theorem IsRCLike.dimension (h : IsRCLike s) :
    letI := s.module
    (top R K).HasDimension 1 ∨ (top R K).HasDimension 2 := by
  letI := s.module
  rcases h.basis_cases with hr | ⟨j, hj⟩
  · exact .inl ⟨[1], basis_of_pointwise hr, rfl⟩
  · exact .inr ⟨[1,j], basis_of_pointwise hj, rfl⟩

end Tsumugi.RCLike
