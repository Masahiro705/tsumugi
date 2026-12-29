import Tsumugi.Data.PartialMap

namespace TsumugiTest
open Tsumugi

/-- Natural-number quotient. Require a positive divisor at the API boundary. -/
def quotient : PartialMap (Nat × Nat) Nat where
  Defined p := 0 < p.2
  eval p _ := p.1 / p.2

example (n : Nat) : ¬ quotient.Defined (n, 0) := Nat.not_lt_zero _
example (n : Nat) : ¬ ∃ y, quotient.Graph (n, 0) y :=
  fun ⟨_, h, _⟩ => Nat.not_lt_zero _ h

local instance (p : Nat × Nat) : Decidable (quotient.Defined p) :=
  inferInstanceAs (Decidable (0 < p.2))

-- An absent answer differs from a legitimate zero.
example : quotient.value? (0, 3) = some 0 := rfl
example : quotient.value? (8, 0) = none := rfl

example (g : PartialMap Nat Nat) (n z : Nat) : ¬ (g.comp quotient).Graph (n, 0) z := by
  intro hg
  obtain ⟨_, ⟨h, _⟩, _⟩ := (quotient.graph_comp g _ _).mp hg
  exact Nat.not_lt_zero _ h

end TsumugiTest
