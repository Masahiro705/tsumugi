import Tsumugi.Linear.Basis.RankNullity
import Tsumugi.Linear.Basis.Standard

/-!
# Finite dimension and the space of sequences

The projection onto the first n coordinates is onto for every n.
This separates infinite dimension from the dimension of the zero space
over a nontrivial commutative semiring, with no field, choice, excluded
middle or scalar equality tests. Over the zero semiring every length is a
basis length for the zero module, so no unique value can be returned.
-/

namespace Tsumugi
open Subspace
universe u v w

theorem LinearMap.dimension_le_of_surjective {K : Type u} {V : Type v} {W : Type w}
    [CommSemiring K] [NontrivialSemiring K] [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]
    (f : LinearMap K V W) {m n : Nat} (hs : Function.Surjective f)
    (hv : (top K V).HasDimension m) (hw : (top K W).HasDimension n) : n ≤ m := by
  obtain ⟨xs, hx, rfl⟩ := hv
  obtain ⟨ys, hy, rfl⟩ := hw
  have h : top K V ≤ span K xs := by rw [hx.spans]; exact fun {_} h => h
  have he := f.range_le_span_map h
  rw [f.surjective_iff_range_eq_top.mp hs] at he
  have e := hy.length_le he
  rw [List.length_map] at e
  exact e

namespace Subspace
section
variable (K : Type u) [Semiring K]

def takeCoordinates (n : Nat) : LinearMap K (Nat → K) (Fin n → K) where
  toFun x i := x i.val
  map_add _ _ := rfl
  map_smul _ _ := rfl

theorem takeCoordinates_surjective (n : Nat) : Function.Surjective (takeCoordinates K n) := by
  intro y
  refine ⟨fun i => if h : i < n then y ⟨i, h⟩ else 0, ?_⟩
  funext i
  change (if h : i.val < n then y ⟨i.val, h⟩ else 0) = y i
  split
  · rfl
  · next h => exact False.elim (h i.isLt)

end

variable (K : Type u) [CommSemiring K]

theorem not_hasDimension_sequences [NontrivialSemiring K] (n : Nat) :
    ¬ (top K (Nat → K)).HasDimension n :=
  fun h => Nat.not_succ_le_self n
    ((takeCoordinates K (n+1)).dimension_le_of_surjective
      (takeCoordinates_surjective K (n+1)) h (hasDimension_fin K (n+1)))

/-- For every fixed module, uniqueness of basis length is exactly the
nontriviality of the coefficient semiring. If 0 = 1 then every vector is zero,
so both the empty list and a singleton are bases. -/
theorem dimension_unique_iff_nontrivial (V : Type v) [AddCommMonoid V] [Module K V] :
    (∀ m n : Nat, (top K V).HasDimension m → (top K V).HasDimension n → m = n) ↔
      NontrivialSemiring K := by
  constructor
  · intro hu
    constructor
    intro e
    have hz (a : K) : a = 0 := (mul_one a).symm.trans
      ((congrArg (fun b => a*b) e.symm).trans (mul_zero a))
    have he (xs : List V) : span K xs = top K V := by
      apply ext
      intro x
      have hx : x = 0 := (one_smul (R := K) x).symm.trans
        ((congrArg (fun a : K => a • x) e.symm).trans (zero_smul (R := K) x))
      exact ⟨fun _ => trivial, fun _ => hx.symm ▸ (span K xs).zero_mem⟩
    exact Nat.zero_ne_one (hu 0 1 ⟨[], ⟨linearIndependent_nil K, he []⟩, rfl⟩
      ⟨[0], ⟨fun p q _ _ _ _ _ j => (hz (p j)).trans (hz (q j)).symm, he [0]⟩, rfl⟩)
  · intro h m n hm hn
    letI : NontrivialSemiring K := h
    exact hm.unique hn

theorem dimension_undefined_sequences (uc : UniqueChoice.{0}) :
    ¬ (dimension uc).Defined (top K (Nat → K)) := by
  intro h
  change HasUnique (fun n => (top K (Nat → K)).HasDimension n) at h
  letI : NontrivialSemiring K := (dimension_unique_iff_nontrivial K (Nat → K)).mp
    fun _ _ hm hn => h.unique hm hn
  obtain ⟨n, hn⟩ := (dimension_defined uc).mp h
  exact not_hasDimension_sequences K n hn

end Subspace
end Tsumugi
