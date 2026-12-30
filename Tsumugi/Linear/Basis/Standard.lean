import Tsumugi.Linear.Basis.Coordinates
import Tsumugi.Linear.Matrix.Basic

/-!
# Standard basis of the coordinate space

The expansion used by the matrix API certifies the basis and dimension.
This also includes n = 0.
-/

namespace Tsumugi.Subspace

universe u

variable (K : Type u) [CommRing K] (n : Nat)

theorem standard_basis :
    (top K (Fin n → K)).IsBasis (List.ofFn (Matrix.unitVector K)) := by
  apply isBasis_ofFn_iff.mpr
  have h (x : Fin n → K) :
      linearCombination K (Matrix.unitVector K) x = x := Matrix.standard_expansion x
  exact ⟨fun {x y} e => (h x).symm.trans (e.trans (h y)),
    Subspace.ext fun x => ⟨fun _ => trivial, fun _ => ⟨x, h x⟩⟩⟩

theorem hasDimension_fin : (top K (Fin n → K)).HasDimension n :=
  ⟨_, standard_basis K n, List.length_ofFn⟩

end Tsumugi.Subspace
