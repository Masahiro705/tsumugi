import Tsumugi.Game.CountableChoice
import Tsumugi.Game.Tail
import Tsumugi.Logic.DependentChoice
import Tsumugi.Logic.Diaconescu

/-!
# Common consequences and the exact point of conflict

Use the restricted family needed by an application. For example,
`DetOn Requests` can be proved from either full determinacy or general choice.
Neither route should be an implicit input to the application itself.
-/

namespace Tsumugi.Game

/-- One restriction that can be proved using only classical propositional
reasoning and dependent choice. -/
theorem detOnRequestsOfDC (em : EM) (dc : DC.{0}) : DetOn Requests :=
  (detOnRequests_iff em).mpr dc.toCountableChoice.toCountableChoiceBaire

/-- Derive the same restricted statement in the AC branch. -/
theorem detOnRequestsOfAC (ac : AC.{0,0}) : DetOn Requests :=
  detOnRequestsOfDC ac.toEM ac.toDC

/-- A shared consequence for arbitrary sets of payoffs with determinacy.
A section yields an explicit game outside the given family. -/
theorem DetOn.omitsPayoff {Γ : Payoff → Prop} (det : DetOn Γ) (sectionExists : HasSection) :
    ∃ W, ¬ Γ W ∧ ¬ Determined W := by
  obtain ⟨s, hs⟩ := sectionExists
  exact ⟨win s, outside det s hs, undetermined s hs⟩

/-- With AC, determinacy for requests is possible but does not cover all games. -/
theorem requestsBoundary (ac : AC.{0,0}) :
    DetOn Requests ∧ ∃ W, ¬ Requests W ∧ ¬ Determined W :=
  let det := detOnRequestsOfAC ac
  ⟨det, det.omitsPayoff (sectionOfAC ac)⟩

end Tsumugi.Game
