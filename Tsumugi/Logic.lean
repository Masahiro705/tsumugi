import Tsumugi.Logic.DependentChoice
import Tsumugi.Logic.Diaconescu

/-! Assumptions and their implications. No implementation of choice is installed. -/

namespace Tsumugi

theorem Selector.toEM (s : Selector.{0}) : EM := AC.toEM s.toAC
theorem Run.toEM (r : Run.{0}) : EM := r.toSelector.toEM
theorem SplitSurjections.toEM (h : SplitSurjections.{0}) : EM := h.toAC.toEM

end Tsumugi
