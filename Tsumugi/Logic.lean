import Tsumugi.Logic.DependentChoice
import Tsumugi.Logic.Diaconescu

/-! Assumptions and their implications. No implementation of choice is installed. -/

namespace Tsumugi

universe u

theorem Selector.toEM (s : Selector.{u}) : EM :=
  AC.toEMAt (s.toAC : AC.{0,u})
theorem Run.toEM (r : Run.{u}) : EM := r.toSelector.toEM
theorem SplitSurjections.toEM (h : SplitSurjections.{u}) : EM := h.toAC.toEMAt

theorem em_of_selector (s : ∀ {X : Type u}, Nonempty X → X) : EM :=
  Selector.toEM (⟨s⟩ : Selector.{u})

theorem em_of_nonempty_selector (s : Nonempty (Selector.{u})) : EM :=
  s.elim Selector.toEM

theorem em_of_nonempty_run (h : Nonempty (Run.{u})) : EM :=
  h.elim Run.toEM

end Tsumugi
