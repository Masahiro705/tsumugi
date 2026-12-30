import Tsumugi.Data.Division

namespace TsumugiTest.Division
open Tsumugi.Division

example : natDivMod? 0 3 = some (0, 0) := rfl
example : natDivMod? 8 3 = some (2, 2) := rfl
example : natDivMod? 8 0 = none := rfl
example : intDivMod? 0 0 = none := rfl
example : intDivMod? (-8) 3 = some (-3, 1) := rfl
example : intDivMod? 8 (-3) = some (-2, 2) := rfl
example : intDivMod? (-8) (-3) = some (3, 1) := rfl

example (n : Nat) : ¬ ∃ qr, natDivMod.Graph (n, 0) qr :=
  fun ⟨_, h, _⟩ => Nat.not_lt_zero _ h

example (n : Int) : ¬ ∃ qr, intDivMod.Graph (n, 0) qr :=
  fun ⟨_, h, _⟩ => h rfl

example (a b q r : Int) (h : intDivMod? a b = some (q,r)) :
    b ≠ 0 ∧ b*q + r = a ∧ 0 ≤ r ∧ r < (b.natAbs : Int) :=
  intDivMod_spec a b _ ((intDivMod?_eq_some_iff a b _).mp h)

example (a b q r : Nat) (h : natDivMod? a b = some (q,r)) :
    0 < b ∧ b*q + r = a ∧ r < b :=
  natDivMod_spec a b _ ((natDivMod?_eq_some_iff a b _).mp h)

-- An exact quotient is a solution of multiplication, not a rounded value.
example : natExactDiv? 6 3 = some 2 := rfl
example : natExactDiv? 1 3 = none := rfl
example : natExactDiv? 0 3 = some 0 := rfl
example : natExactDiv? 0 0 = none := rfl
example : natExactDiv? 6 0 = none := rfl
example : intExactDiv? (-6) 3 = some (-2) := rfl
example : intExactDiv? 6 (-3) = some (-2) := rfl
example : intExactDiv? (-6) (-3) = some 2 := rfl
example : intExactDiv? (-8) 3 = none := rfl
example : intExactDiv? 8 (-3) = none := rfl
example : intExactDiv? 0 (-3) = some 0 := rfl
example : intExactDiv? 0 0 = none := rfl
example : intExactDiv? (-6) 0 = none := rfl

example : natExactDiv.eval (6,3) ⟨by decide, rfl⟩ = 2 := rfl
example : intExactDiv.eval (-6,-3) ⟨by decide, rfl⟩ = 2 := rfl

example (a b q : Nat) : natExactDiv? a b = some q ↔ 0 < b ∧ b*q = a :=
  natExactDiv?_eq_some_iff a b q
example (a b q : Int) : intExactDiv? a b = some q ↔ b ≠ 0 ∧ b*q = a :=
  intExactDiv?_eq_some_iff a b q

example (a b : Nat) : natExactDiv? a b = none ↔ b = 0 ∨ a % b ≠ 0 :=
  natExactDiv?_eq_none_iff a b
example (a b : Int) : intExactDiv? a b = none ↔ b = 0 ∨ a % b ≠ 0 :=
  intExactDiv?_eq_none_iff a b

example (a b q r : Int) (hb : b ≠ 0) (hq : b*q = a) (hr : b*r = a) : q = r :=
  intExactDiv.graph_unique ((intExactDiv_graph_iff a b q).mpr ⟨hb, hq⟩)
    ((intExactDiv_graph_iff a b r).mpr ⟨hb, hr⟩)

end TsumugiTest.Division
