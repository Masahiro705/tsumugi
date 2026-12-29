import Tsumugi.Game
import Tsumugi.Logic.Classical

/-! Specialize the obstruction to all payoffs of standard Lean. -/

namespace Tsumugi.Game

/-- Under standard Lean choice, not every payoff can be determined. -/
theorem notAD : ¬ AD := incompatible AC.ofClassical

/-- A witness to failure, not just the negation of a universal statement. -/
theorem exists_undetermined : ∃ W, ¬ Determined W := by
  obtain ⟨s, hs⟩ := sectionOfAC AC.ofClassical
  exact ⟨win s, undetermined s hs⟩

end Tsumugi.Game
