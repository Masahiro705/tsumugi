import Tsumugi.Linear.Basis.Coordinates
import Tsumugi.Linear.Determinant.Adjugate
import Tsumugi.Linear.Matrix.DirectFinite
import Tsumugi.Linear.Operations

/-!
# Linear maps between finite free modules

Choose coordinates for the images of finitely many basis vectors in
Prop. The resulting matrix has the same injectivity and surjectivity
properties as the map. This avoids choosing a function that computes
coordinates for arbitrary vectors.
-/

namespace Tsumugi

open Subspace

universe u v w

variable {K : Type u} {V : Type v} {W : Type w}

/-- A basis gives a bijective map from coordinate space. Its inverse
does not need to be constructed. -/
theorem Subspace.HasDimension.exists_parametrization
    [Semiring K] [AddCommMonoid V] [Module K V] {n : Nat} (hv : (top K V).HasDimension n) :
    ∃ p : LinearMap K (Fin n → K) V, Function.Injective p ∧ Function.Surjective p := by
  obtain ⟨xs, hx, rfl⟩ := hv
  have hb : (top K V).IsBasis (List.ofFn xs.get) := by
    rw [Coordinates.ofFn_get]
    exact hx
  obtain ⟨hi, hr⟩ := isBasis_ofFn_iff.mp hb
  exact ⟨linearCombination K xs.get, hi,
    (linearCombination K xs.get).surjective_iff_range_eq_top.mpr hr⟩

namespace LinearMap

/-- Lift a map on a finite coordinate space through a surjection by
lifting just the images of the unit vectors. -/
theorem exists_matrix_lift [CommSemiring K] [AddCommMonoid W] [Module K W]
    {m n : Nat} (g : LinearMap K (Fin n → K) W) (q : LinearMap K (Fin m → K) W)
    (hq : Function.Surjective q) :
    ∃ A : Matrix K m n, ∀ x, q (A.act x) = g x := by
  obtain ⟨b, hb⟩ := Matrix.assemble
    (fun (i : Fin n) (y : Fin m → K) => q y = g (Matrix.unitVector K i))
    (fun i => hq (g (Matrix.unitVector K i)))
  let p := linearCombination K b
  refine ⟨Matrix.ofLinearMap p, ?_⟩
  intro x
  change q ((Matrix.ofLinearMap p).toLinearMap x) = g x
  rw [Matrix.toLinearMap_ofLinearMap]
  change q (fsum (fun i => x i • b i)) = g x
  rw [q.map_fsum]
  calc
    _ = fsum (fun i => g (x i • Matrix.unitVector K i)) :=
      congrArg fsum (funext fun i => by rw [q.map_smul, hb, g.map_smul])
    _ = g x := by rw [← g.map_fsum, Matrix.standard_expansion]

section
variable [CommSemiring K] [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]
  (f : LinearMap K V W)

private theorem compare_matrix {m n : Nat}
    (hv : (top K V).HasDimension m) (hw : (top K W).HasDimension n) :
    ∃ A : Matrix K n m, (Function.Injective f ↔ Function.Injective A.act) ∧
      (Function.Surjective f ↔ Function.Surjective A.act) := by
  obtain ⟨p, hpi, hps⟩ := hv.exists_parametrization
  obtain ⟨q, hqi, hqs⟩ := hw.exists_parametrization
  obtain ⟨A, hA⟩ := (f.comp p).exists_matrix_lift q hqs
  have e (x : Fin m → K) : q (A.act x) = f (p x) := hA x
  refine ⟨A, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro hi x y h
    exact hpi (hi ((e x).symm.trans ((congrArg q h).trans (e y))))
  · intro hi x y h
    obtain ⟨a, rfl⟩ := hps x
    obtain ⟨b, rfl⟩ := hps y
    exact congrArg p (hi (hqi ((e a).trans (h.trans (e b).symm))))
  · intro hs y
    obtain ⟨x, hx⟩ := hs (q y)
    obtain ⟨a, rfl⟩ := hps x
    exact ⟨a, hqi ((e a).trans hx)⟩
  · intro hs y
    obtain ⟨b, rfl⟩ := hqs y
    obtain ⟨a, ha⟩ := hs b
    exact ⟨p a, (e a).symm.trans (congrArg q ha)⟩

/-- A surjection between finite free modules with bases of the same
length is injective over any commutative semiring. -/
theorem injective_of_surjective_of_dimension_eq {n : Nat} (hs : Function.Surjective f)
    (hv : (top K V).HasDimension n) (hw : (top K W).HasDimension n) :
    Function.Injective f := by
  obtain ⟨A, hi, he⟩ := f.compare_matrix hv hw
  obtain ⟨_, hA⟩ := A.surjective_iff_invertible.mp (he.mp hs)
  exact hi.mpr (Matrix.injective_of_left_inverse hA.2)

/-- Strong rank condition transported to finite free semimodules. -/
theorem dimension_le_of_injective [NontrivialSemiring K] {m n : Nat}
    (hi : Function.Injective f) (hv : (top K V).HasDimension m)
    (hw : (top K W).HasDimension n) : m ≤ n := by
  obtain ⟨A, he, _⟩ := f.compare_matrix hv hw
  exact A.toLinearMap.le_of_fin_injective (he.mp hi)

end

variable [CommRing K] [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]
  (f : LinearMap K V W)

/-- Equal finite dimensions make injectivity equivalent to surjectivity
over a field. No case distinction on scalar equality is required. -/
theorem injective_iff_surjective_of_dimension_eq [IsField K] {n : Nat}
    (hv : (top K V).HasDimension n) (hw : (top K W).HasDimension n) :
    Function.Injective f ↔ Function.Surjective f := by
  obtain ⟨A, hi, hs⟩ := f.compare_matrix hv hw
  exact hi.trans (A.injective_iff_surjective.trans hs.symm)

end LinearMap
end Tsumugi
