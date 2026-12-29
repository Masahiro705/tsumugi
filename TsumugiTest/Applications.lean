import Tsumugi
import Tsumugi.Game
import Tsumugi.Topology.Baire

/-!
# How to depend on a small statement

The same client accepts a proof from either choice or determinacy.
All examples in this file typecheck without importing a classical adapter.
-/

namespace TsumugiTest

open Tsumugi Tsumugi.Game

/-- In a proof, split using EM, with no selector. -/
theorem doubleNegation (em : EM) (P : Prop) : ¬ ¬ P → P :=
  em.byContradiction

/-- For a data-valued branch, supply the decision locally. -/
def indicator (uc : UniqueChoice.{0}) (em : EM) (P : Prop) : Nat := by
  letI := em.decidable uc P
  exact if P then 1 else 0

theorem indicator_of_true (uc : UniqueChoice.{0}) (em : EM) {P : Prop} (h : P) :
    indicator uc em P = 1 := by
  letI := em.decidable uc P
  exact ite_eq_left h

/-- Equality of the two decisions follows from subsingletonhood. -/
theorem indicator_independent (uc vc : UniqueChoice.{0}) (em : EM) (P : Prop) :
    indicator uc em P = indicator vc em P := by
  unfold indicator
  rw [Subsingleton.elim (em.decidable uc P) (em.decidable vc P)]

/-- The constant game, including the zero horizon. -/
example (uc : UniqueChoice.{0}) (em : EM) (P : Prop) : Determined (fun _ => P) :=
  detOnFinite uc em _ ⟨0, fun _ _ _ => Iff.rfl⟩

/-- The two players independently select an unbounded natural number.
The criterion can be an arbitrary binary predicate. -/
theorem twoMoves (uc : UniqueChoice.{0}) (em : EM) (R : Nat → Nat → Prop) :
    Determined (fun x => R (x 0) (x 1)) := by
  apply detOnFinite uc em
  refine ⟨2, fun x y e => ?_⟩
  change [x 0, x 1] = [y 0, y 1] at e
  have first := (List.cons.inj e).1
  have second := (List.cons.inj (List.cons.inj e).2).1
  change R (x 0) (x 1) ↔ R (y 0) (y 1)
  rw [first, second]

/-- A single request can observe arbitrarily late moves. -/
theorem request_unbounded : ∃ W, Requests W ∧ ¬ FiniteHorizon W := by
  let R (_ : Nat) (y : Play) := ∀ i, y i = 0
  refine ⟨request R, ⟨R, rfl⟩, ?_⟩
  rintro ⟨n, bound⟩
  let x : Play := fun _ => 0
  let y : Play := fun i => if i < n then 0 else 1
  have e : hist x n = hist y n := hist_eq fun _ hi => (ite_eq_left hi).symm
  have no : ¬ request R x := fun h => h (fun _ => rfl)
  have yes : request R y := by
    intro h
    have later : n ≤ 2*n+1 := by
      rw [Nat.two_mul]
      exact Nat.le.step (Nat.le_add_right _ _)
    have bad : y (2*n+1) = 0 := h n
    unfold y at bad
    rw [ite_eq_right (Nat.not_lt_of_le later)] at bad
    cases bad
  exact no ((bound x y e).mpr yes)

/-- One consumer. The relation may specify a different set for each index. -/
theorem chooseRows (cc : CountableChoiceBaire) (R : Nat → Play → Prop)
    (h : ∀ n, ∃ y, R n y) : ∃ f : Nat → Play, ∀ n, R n (f n) :=
  cc R h

example (dc : DC.{0}) := chooseRows dc.toCountableChoice.toCountableChoiceBaire
example (ad : AD) := chooseRows (adToCountableChoice ad)

example (ac : AC.{0,0}) : DetOn Requests := detOnRequestsOfAC ac
example (ad : AD) : DetOn Requests := ad.detOn Requests

-- The topology theorem mentions neither games nor unrestricted choice.
example (ac : AC.{0,0}) : Baire.ClosureBySequences :=
  Baire.closureBySequences ac.toDC.toCountableChoice.toCountableChoiceBaire

example (ad : AD) : Baire.ClosureBySequences :=
  Baire.closureBySequences (adToCountableChoice ad)

/-- A direct equivalence between the topology and game formulations. -/
theorem requests_iff_closure (em : EM) : DetOn Requests ↔ Baire.ClosureBySequences :=
  (detOnRequests_iff em).trans Baire.closureBySequences_iff.symm

end TsumugiTest
