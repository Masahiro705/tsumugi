import Tsumugi.Logic.DependentChoice
import Tsumugi.Logic.Diaconescu

/-! Assumptions and their implications. No implementation of choice is installed. -/

namespace Tsumugi

universe u

theorem Selector.toEM (s : Selector.{u}) : EM :=
  AC.toEMAt (s.toAC : AC.{0,u})
theorem Run.toEM (r : Run.{u}) : EM := r.toSelector.toEM
theorem SplitSurjections.toEM (h : SplitSurjections.{u}) : EM := h.toAC.toEMAt

end Tsumugi
