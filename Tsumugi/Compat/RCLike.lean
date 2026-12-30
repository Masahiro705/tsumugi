import Tsumugi.RCLike.Model

/-!
# Real and complex scalar migration

Keep the disjunction used in 742fa1bf available for old case splits.
All conversions use the classification of the direction-based model.
-/

namespace Tsumugi
open RCLike

universe u v
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] {s : ScalarMap R K}

namespace Compat

/-- The disjunctive presentation permits the original `rcases` patterns. -/
abbrev IsRCLike (s : ScalarMap R K) : Prop :=
  IsReal s ∨ ∃ i, IsComplex s i

namespace IsRCLike

theorem toCurrent (h : Compat.IsRCLike s) : RCLike.IsRCLike s :=
  RCLike.IsRCLike.classification.mpr h

theorem ofCurrent (h : RCLike.IsRCLike s) : Compat.IsRCLike s :=
  RCLike.IsRCLike.classification.mp h

theorem iff_current : Compat.IsRCLike s ↔ RCLike.IsRCLike s :=
  ⟨toCurrent, ofCurrent⟩

end IsRCLike
end Compat

/-- Keep `.inl hr` working when the expected type is the current predicate. -/
theorem RCLike.IsRCLike.inl (hr : IsReal s) : IsRCLike s := hr.isRCLike

/-- Keep `.inr ⟨i, hi⟩` working with the current predicate. -/
theorem RCLike.IsRCLike.inr (hc : ∃ i, IsComplex s i) : IsRCLike s :=
  Compat.IsRCLike.toCurrent (.inr hc)

/-- Eliminate into a proposition without choosing a direction in data. -/
theorem RCLike.IsRCLike.elim (h : IsRCLike s) {P : Prop}
    (real : IsReal s → P) (complex : (∃ i, IsComplex s i) → P) : P :=
  Or.elim (Compat.IsRCLike.ofCurrent h) real complex

end Tsumugi
