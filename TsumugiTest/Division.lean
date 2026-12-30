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

end TsumugiTest.Division
