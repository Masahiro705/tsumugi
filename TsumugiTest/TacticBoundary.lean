import Tsumugi.Tactic

/-!
# Intentional violations

A rejected branch must not affect the next one. Conversely, a local guard
cannot discard proof steps that were already elaborated outside its scope.
-/

namespace TsumugiTest.Boundary

theorem standardSplit (P : Prop) : P ∨ ¬ P := by
  by_cases hp : P
  · exact .inl hp
  · exact .inr hp

theorem decidableSplit (P : Prop) [Decidable P] : P ∨ ¬ P := by
  by_cases hp : P
  · exact .inl hp
  · exact .inr hp

theorem localValue (P : Prop) [Decidable P] : P ∨ ¬ P := by
  let bad := Classical.em P
  have aliasOfBad := bad
  fail_if_success ts_guard (exact aliasOfBad)
  -- The earlier let and have still occur in the enclosing declaration.
  ts_guard! (exact Decidable.em P)

theorem chosenType {X : Type} (h : Nonempty X) :
    Classical.choice h = Classical.choice h := by
  fail_if_success ts_guard (rfl)
  rfl

theorem viaLemma (P : Prop) [Decidable P] : P ∨ ¬ P := by
  fail_if_success ts_guard (exact standardSplit P)
  ts_guard! (exact decidableSplit P)

theorem viaSimp (P : Prop) [Decidable P] : ¬ ¬ P ↔ P := by
  fail_if_success ts_guard (simp only [Classical.not_not])
  ts_guard! (exact Decidable.not_not)

-- Compare the very same goal under several proof procedures on the pinned Lean.
theorem viaGrind {X : Type} (a b c : X) (h : a = b) (k : b = c) : a = c := by grind
theorem viaChain {X : Type} (a b c : X) (_h : a = b) (_k : b = c) : a = c := by ts_chain
theorem viaOmega (a b : Nat) : a - b = 0 ↔ a ≤ b := by omega
theorem simpOpen (P : Prop) : ¬ ¬ P ↔ P := by simp
theorem simpDec (P : Prop) [Decidable P] : ¬ ¬ P ↔ P := by simp

#tsumugi_check viaGrind [propext, Classical.choice, Quot.sound]
#tsumugi_check viaChain []
#tsumugi_check viaOmega [propext, Classical.choice, Quot.sound]
#tsumugi_check simpOpen [propext, Classical.choice, Quot.sound]
#tsumugi_check simpDec [propext]
#tsumugi_check standardSplit [propext, Classical.choice, Quot.sound]
#tsumugi_check decidableSplit []
#tsumugi_check localValue [propext, Classical.choice, Quot.sound]
#tsumugi_check chosenType [Classical.choice]
#tsumugi_check viaLemma []
#tsumugi_check viaSimp []

/-- error: TsumugiTest.Boundary.chosenType depends on [Classical.choice] outside [propext, Quot.sound]. Run #tsumugi_audit TsumugiTest.Boundary.chosenType -/
#guard_msgs (whitespace := lax) in
#tsumugi_check chosenType

/-- error: TsumugiTest.Boundary.chosenType: expected [], found [Classical.choice] -/
#guard_msgs (whitespace := lax) in
#tsumugi_check chosenType []

end TsumugiTest.Boundary
