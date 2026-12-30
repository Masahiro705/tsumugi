import Tsumugi.Linear.Basis.RankNullity
import Tsumugi.Linear.Basis.Standard

/-!
# Finite dimension and the space of sequences

The projection onto the first n coordinates is onto for every n.
This separates infinite dimension from the dimension of the zero space
with no choice, excluded middle or decision procedure for field equality.
-/

namespace Tsumugi
open Subspace
universe u v w

theorem LinearMap.dimension_le_of_surjective {K : Type u} {V : Type v} {W : Type w}
    [CommRing K] [NontrivialSemiring K] [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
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

end Subspace

namespace Subspace
variable (K : Type u) [CommRing K] [NontrivialSemiring K]

theorem not_hasDimension_sequences (n : Nat) : ¬ (top K (Nat → K)).HasDimension n :=
  fun h => Nat.not_succ_le_self n
    ((takeCoordinates K (n+1)).dimension_le_of_surjective
      (takeCoordinates_surjective K (n+1)) h (hasDimension_fin K (n+1)))

theorem dimension_undefined_sequences (uc : UniqueChoice.{0}) :
    ¬ (dimension uc).Defined (top K (Nat → K)) := by
  intro h
  obtain ⟨n, hn⟩ := (dimension_defined uc).mp h
  exact not_hasDimension_sequences K n hn

end Subspace
end Tsumugi
