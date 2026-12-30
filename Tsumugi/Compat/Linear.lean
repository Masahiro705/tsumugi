import Tsumugi.Linear.Basis.Comparison
import Tsumugi.Logic.Principles

/-!
# Linear algebra migration

The sequential definition through f4a63e43 is sound as a characterization
over rings. The older call with an EM argument predates 904c3560.
-/

namespace Tsumugi
open Subspace

universe u v w
variable {K : Type u} {V : Type v} {W : Type w}

namespace Compat

/-- The former definition. Keep it ring-only, even though the underlying
sequential test can also be written over a semiring. -/
abbrev LinearIndependent (K : Type u) [CommRing K] [AddCommGroup V] [Module K V]
    (xs : List V) : Prop :=
  (bot K V).IndependentOver xs

namespace LinearIndependent
variable [CommRing K] [AddCommGroup V] [Module K V] {xs : List V}

theorem toCurrent (h : Compat.LinearIndependent K xs) : Tsumugi.LinearIndependent K xs :=
  (linearIndependent_iff_independentOver K xs).mpr h

theorem ofCurrent (h : Tsumugi.LinearIndependent K xs) : Compat.LinearIndependent K xs :=
  (linearIndependent_iff_independentOver K xs).mp h

theorem iff_current : Compat.LinearIndependent K xs ↔ Tsumugi.LinearIndependent K xs :=
  ⟨toCurrent, ofCurrent⟩

end LinearIndependent
end Compat

/-- Append `_withEM` to retain the old argument order. New callers can
drop both the suffix and the unused proof of excluded middle. -/
theorem LinearMap.injective_iff_surjective_of_dimension_eq_withEM
    [CommRing K] [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
    (f : LinearMap K V W) [IsField K] (em : EM) {n : Nat}
    (hv : (top K V).HasDimension n) (hw : (top K W).HasDimension n) :
    Function.Injective f ↔ Function.Surjective f := by
  let _ := em
  exact f.injective_iff_surjective_of_dimension_eq hv hw

end Tsumugi
