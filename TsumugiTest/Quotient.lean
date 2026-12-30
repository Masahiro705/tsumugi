import Tsumugi.Linear.Quotient
import Tsumugi.Linear.Operations
import Tsumugi.Linear.Basis.Standard
import Tsumugi.Algebra.Numbers

/-! Equality of cosets, vanishing on a kernel, and zero-dimensional cases. -/

namespace TsumugiTest.Quotient

open Tsumugi Tsumugi.Subspace
universe u v w

section
variable {K : Type u} {V : Type v} {W : Type w} [CommRing K]
  [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
  (f : LinearMap K V W)

example : Function.Injective f.firstIso ∧ Function.Surjective f.firstIso :=
  f.first_isomorphism

example : HasUnique (fun g : LinearMap K f.ker.Cosets W => g.comp f.ker.projection = f) :=
  (f.ker.factors_iff f).mpr (fun {_} hx => hx)

example (uc : UniqueChoice.{v}) (x : V) :
    f.firstIsoInv uc (f.toRange x) = f.ker.coset x :=
  f.firstIsoInv_firstIso uc (f.ker.coset x)

example (x y : V) : f.ker.coset x = f.ker.coset y ↔ f x = f y :=
  (f.ker.coset_eq_iff x y).trans (f.map_eq_iff x y).symm

end

def headMap : LinearMap Rational (Fin 2 → Rational) Rational :=
  LinearMap.proj Rational 0

/-- The second coordinate is immaterial. -/
example : headMap.ker.coset (Matrix.unitVector Rational 1) = headMap.ker.coset 0 :=
  (headMap.ker.coset_eq_iff _ _).mpr ((headMap.map_eq_iff _ _).mp rfl)

/-- The first coordinate is retained. -/
example : headMap.ker.coset (Matrix.unitVector Rational 0) ≠ headMap.ker.coset 0 :=
  fun h => one_ne_zero (K := Rational) ((headMap.map_eq_iff _ _).mpr
    ((headMap.ker.coset_eq_iff _ _).mp h))

/-- Quotient by the entire space. -/
example (K : Type u) [Field K] (n : Nat) :
    (top K (top K (Fin n → K)).Cosets).HasDimension 0 := by
  apply hasDimension_zero_iff.mpr
  apply Subspace.ext
  intro q
  obtain ⟨x, rfl⟩ := (top K (Fin n → K)).projection_surjective q
  exact ⟨fun _ => ((top K (Fin n → K)).coset_eq_iff x 0).mpr trivial, fun _ => trivial⟩

/-- The identity has zero kernel. Quotienting by it preserves dimension. -/
example (K : Type u) [Field K] (n : Nat) :
    (top K (LinearMap.id K (Fin n → K)).ker.Cosets).HasDimension n := by
  have hs : Function.Surjective (LinearMap.id K (Fin n → K)) := fun x => ⟨x, rfl⟩
  rw [LinearMap.dimension_quotient_ker, (LinearMap.surjective_iff_range_eq_top _).mp hs]
  exact hasDimension_fin K n

example (K : Type u) [Field K] (n : Nat) (em : EM) (S : Subspace K (Fin n → K)) :
    ∃ k q, S.HasDimension k ∧ (top K S.Cosets).HasDimension q ∧ n = k + q :=
  S.dimension_quotient em (hasDimension_fin K n)

example (K : Type u) [Field K] (n : Nat) (em : EM)
    (S T : Subspace K (Fin n → K)) :
    ∃ s t d i, S.HasDimension s ∧ T.HasDimension t ∧
      (S.sum T).HasDimension d ∧ (S.inter T).HasDimension i ∧ d + i = s + t := by
  have h (U : Subspace K (Fin n → K)) : ∃ m, U.HasDimension m := by
    obtain ⟨m, _, hm, _, _⟩ := U.dimension_quotient em (hasDimension_fin K n)
    exact ⟨m, hm⟩
  obtain ⟨s, hs⟩ := h S
  obtain ⟨t, ht⟩ := h T
  obtain ⟨d, i, hd, hi, e⟩ := dimension_sum_inter em hs ht
  exact ⟨s, t, d, i, hs, ht, hd, hi, e⟩

example {s t d i : Nat} {S T : Subspace Rational (Fin 3 → Rational)}
    (hs : S.HasDimension s) (ht : T.HasDimension t)
    (hd : (S.sum T).HasDimension d) (hi : (S.inter T).HasDimension i) :
    d + i = s + t := dimension_sum_inter_eq hs ht hd hi

example :
    (top Rational ((Fin 2 → Rational) × (Fin 3 → Rational))).HasDimension 5 :=
  dimension_prod (hasDimension_fin Rational 2) (hasDimension_fin Rational 3)

example (v : Rational) :
    HasUnique (fun p : (bot Rational Rational).Space × (top Rational Rational).Space =>
      p.1.val + p.2.val = v) := by
  apply ((bot Rational Rational).complementary_iff_unique (top Rational Rational)).mp _ v
  constructor
  · exact Subspace.ext fun _ => ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  · exact Subspace.ext fun x => ⟨fun _ => trivial, fun _ => ⟨0, x, rfl, trivial, zero_add _⟩⟩

end TsumugiTest.Quotient
