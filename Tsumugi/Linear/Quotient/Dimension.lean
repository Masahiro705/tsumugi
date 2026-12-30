import Tsumugi.Linear.Quotient.Isomorphism
import Tsumugi.Linear.Basis

/-!
# Dimensions under inclusions and quotients

The finite dimension of a subspace agrees with the finite dimension
of its carrier type. Passing to a quotient or to an isomorphic copy
is always explicit.
-/

namespace Tsumugi

universe u v w
variable {K : Type u} {V : Type v} {W : Type w}

section
variable [Semiring K] [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]
  {n : Nat}

namespace LinearMap
open Subspace

variable (f : LinearMap K V W)

/-- Projecting the family preserves exactly the coefficients that are
unique modulo the congruence. This does not require subtraction. -/
theorem linearIndependent_map_iff_of_congruence (S : Subspace K V)
    (he : ∀ x y, f x = f y ↔ S.coset x = S.coset y) (xs : List V) :
    LinearIndependent K (xs.map f) ↔ S.IndependentMod xs := by
  suffices ∀ {m : Nat} (b : Fin m → V),
      LinearIndependent K ((List.ofFn b).map f) ↔ S.IndependentMod (List.ofFn b) by
    have h := this xs.get
    rwa [Coordinates.ofFn_get] at h
  intro m b
  rw [f.map_ofFn, linearIndependent_ofFn_iff, S.independentMod_ofFn]
  constructor
  · intro hi p q s t hs ht e
    apply hi
    rw [← f.map_linearCombination, ← f.map_linearCombination, he, S.coset_eq_iff_add]
    exact ⟨s, t, hs, ht, e⟩
  · intro h p q e
    rw [← f.map_linearCombination, ← f.map_linearCombination, he, S.coset_eq_iff_add] at e
    obtain ⟨s, t, hs, ht, heq⟩ := e
    exact h p q s t hs ht heq

theorem linearIndependent_map_iff_of_kNormal (hn : f.IsKNormal) (xs : List V) :
    LinearIndependent K (xs.map f) ↔ f.ker.IndependentMod xs := by
  apply f.linearIndependent_map_iff_of_congruence
  intro x y
  exact ⟨fun e => (f.ker.coset_eq_iff_add x y).mpr (hn e),
    fun e => congrArg (f.range.inclusion.comp f.firstIso) e⟩

theorem linearIndependent_map_iff (hi : Function.Injective f) (xs : List V) :
    LinearIndependent K (xs.map f) ↔ LinearIndependent K xs := by
  rw [f.linearIndependent_map_iff_of_kNormal (f.isKNormal_of_injective hi),
    f.ker_eq_bot_of_injective hi]
  exact Iff.rfl

theorem span_map (xs : List V) :
    span K (xs.map f) = Subspace.map f (span K xs) := by
  have hle : span K (xs.map f) ≤ Subspace.map f (span K xs) := by
    apply span_le
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨x, mem_span K hx, rfl⟩
  have hge : Subspace.map f (span K xs) ≤ span K (xs.map f) :=
    (map_le_iff_le_comap _ _ _).mpr
      (span_le fun x hx => mem_span K (List.mem_map.mpr ⟨x, hx, rfl⟩))
  exact Subspace.ext fun _ => ⟨fun hx => hle hx, fun hx => hge hx⟩

theorem basis_range_iff_of_injective (hi : Function.Injective f) (xs : List V) :
    f.range.IsBasis (xs.map f) ↔ (top K V).IsBasis xs := by
  constructor
  · intro h
    refine ⟨(f.linearIndependent_map_iff hi xs).mp h.independent, ?_⟩
    have hs := h.spans
    rw [f.span_map] at hs
    apply Subspace.ext
    intro x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hm : f x ∈ Subspace.map f (span K xs) := by rw [hs]; exact ⟨x, rfl⟩
    obtain ⟨y, hy, e⟩ := hm
    exact hi e ▸ hy
  · intro h
    refine ⟨(f.linearIndependent_map_iff hi xs).mpr h.independent, ?_⟩
    rw [f.span_map, h.spans]
    exact Subspace.ext fun _ => ⟨fun ⟨x, _, e⟩ => ⟨x, e⟩, fun ⟨x, e⟩ => ⟨x, trivial, e⟩⟩

theorem basis_range_of_injective (hi : Function.Injective f) {xs : List V}
    (h : (top K V).IsBasis xs) : f.range.IsBasis (xs.map f) :=
  (f.basis_range_iff_of_injective hi xs).mpr h

theorem dimension_range_of_injective (hi : Function.Injective f) :
    f.range.HasDimension n ↔ (top K V).HasDimension n := by
  constructor
  · rintro ⟨ys, hy, rfl⟩
    obtain ⟨xs, rfl⟩ := f.lift_list (ys := ys) fun _ hm => hy.mem hm
    exact ⟨xs, (f.basis_range_iff_of_injective hi xs).mp hy, (List.length_map _).symm⟩
  · rintro ⟨xs, hx, rfl⟩
    exact ⟨_, f.basis_range_of_injective hi hx, List.length_map _⟩

theorem dimension_of_bijective (hi : Function.Injective f) (hs : Function.Surjective f) :
    (top K V).HasDimension n ↔ (top K W).HasDimension n := by
  rw [← f.surjective_iff_range_eq_top.mp hs, f.dimension_range_of_injective hi]

end LinearMap

namespace Subspace

/-- A semiring is free on one generator as a left semimodule over itself. -/
theorem hasDimension_self (K : Type u) [Semiring K] : (top K K).HasDimension 1 := by
  let f : LinearMap K (Fin 1 → K) K := LinearMap.proj K (0 : Fin 1)
  have hi : Function.Injective f := by
    intro x y e
    exact funext (Fin.cases e (fun i => Fin.elim0 i))
  exact (f.dimension_of_bijective hi (fun x => ⟨fun _ => x, rfl⟩)).mp (hasDimension_fin K 1)

variable (S : Subspace K V)

theorem dimension_space_iff : (top K S.Space).HasDimension n ↔ S.HasDimension n := by
  rw [← S.inclusion.dimension_range_of_injective S.inclusion_injective, S.inclusion_range]

theorem independentMod_iff_projection (xs : List V) :
    S.IndependentMod xs ↔ LinearIndependent K (xs.map S.projection) :=
  (S.projection.linearIndependent_map_iff_of_congruence S (fun _ _ => Iff.rfl) xs).symm

end Subspace

theorem LinearMap.dimension_quotient_ker_of_kNormal (f : LinearMap K V W) (hn : f.IsKNormal) :
    (Subspace.top K f.ker.Cosets).HasDimension n ↔ f.range.HasDimension n :=
  (f.firstIso.dimension_of_bijective (f.firstIso_injective_iff.mpr hn)
    f.firstIso_surjective).trans f.range.dimension_space_iff

end

section
variable [CommSemiring K] [NontrivialSemiring K] [AddCommMonoid V] [AddCommMonoid W]
  [Module K V] [Module K W] {n q : Nat}
open Subspace

theorem LinearMap.dimension_range_le (f : LinearMap K V W)
    (hv : (top K V).HasDimension n) (hr : f.range.HasDimension q) : q ≤ n :=
  f.toRange.dimension_le_of_surjective f.toRange_surjective hv (f.range.dimension_space_iff.mpr hr)

theorem Subspace.dimension_quotient_le (S : Subspace K V)
    (hv : (top K V).HasDimension n) (hq : (top K S.Cosets).HasDimension q) : q ≤ n :=
  S.projection.dimension_le_of_surjective S.projection_surjective hv hq

/-- The offsets defining the quotient already lie in S. Hence even
non-subtractive S is allowed, provided addition in V is cancellative. -/
theorem Subspace.dimension_quotient_add_of_cancel (S : Subspace K V)
    (cancel : ∀ x y z : V, x + z = y + z → x = y) {k : Nat}
    (hv : (top K V).HasDimension n) (hs : S.HasDimension k)
    (hq : (top K S.Cosets).HasDimension q) : n = k + q := by
  apply S.projection.rank_nullity_of_congruence cancel S.le_projection_ker
    (fun {x y} => (S.coset_eq_iff_add x y).mp) hv hs
  rw [S.projection.surjective_iff_range_eq_top.mp S.projection_surjective]
  exact hq

end

theorem LinearMap.dimension_quotient_ker [Semiring K] [AddCommGroup V] [AddCommMonoid W]
    [Module K V] [Module K W] {n : Nat} (f : LinearMap K V W) :
    (Subspace.top K f.ker.Cosets).HasDimension n ↔ f.range.HasDimension n :=
  f.dimension_quotient_ker_of_kNormal f.isKNormal

namespace Subspace
/-- The ordinary additive formula for a module whose addition is a group. -/
theorem dimension_quotient_add [CommSemiring K] [NontrivialSemiring K]
    [AddCommGroup V] [Module K V] (S : Subspace K V) {n k q : Nat}
    (hv : (top K V).HasDimension n) (hs : S.HasDimension k)
    (hq : (top K S.Cosets).HasDimension q) : n = k + q :=
  S.dimension_quotient_add_of_cancel (fun _ _ _ => add_right_cancel) hv hs hq

variable [CommRing K] [AddCommMonoid V] [Module K V] {n : Nat} (S : Subspace K V)

theorem dimension_quotient [IsField K] (em : EM) (hv : (top K V).HasDimension n) :
    ∃ k q, S.HasDimension k ∧ (top K S.Cosets).HasDimension q ∧ n = k + q := by
  obtain ⟨k, q, hk, hq, e⟩ := S.projection.rank_nullity_of_finite em hv
  rw [S.projection_ker] at hk
  rw [S.projection.surjective_iff_range_eq_top.mp S.projection_surjective] at hq
  exact ⟨k, q, hk, hq, e⟩

end Subspace

end Tsumugi
