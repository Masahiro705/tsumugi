import Tsumugi.Logic.DependentChoice
import Tsumugi.Logic.ExcludedMiddle

/-!
# Opt-in realizations in standard Lean

These values are passed explicitly. No default instances or new axioms are added.
-/

namespace Tsumugi

universe u v

noncomputable def Selector.ofClassical : Selector.{u} where
  select := Classical.choice

/-- The old entry point is preserved. -/
noncomputable def UniqueChoice.ofClassical : UniqueChoice.{u} :=
  Selector.ofClassical.toUniqueChoice

theorem EM.ofClassical : EM := Classical.em

theorem AC.ofClassical : AC.{u,v} := Selector.ofClassical.toAC

theorem DC.ofClassical : DC.{u} := AC.ofClassical.toDC

end Tsumugi
