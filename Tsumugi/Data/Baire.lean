import Tsumugi.Logic.Choice

/-!
# Countable choice on a fixed space

Keep the common statement here. A topology theorem can use it without
importing games, and a game can produce it without importing topology.
-/

namespace Tsumugi

/-- The underlying set of Baire space. -/
abbrev Baire := Nat → Nat

abbrev CountableChoiceBaire := CountableChoiceOn Baire

theorem CountableChoice.toCountableChoiceBaire (cc : CountableChoice.{0}) :
    CountableChoiceBaire :=
  cc.onType Baire

end Tsumugi
