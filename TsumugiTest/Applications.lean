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

-- The previous implementation serves as the reference for every strategy.
private def causalResponse (p : Player) (σ : Strategy) (b : Play) :
    {x : Play // Follows p σ x ∧ ∀ n, turn n ≠ p → x n = b n} := by
  let F (x : Play) (n : Nat) := if turn n = p then σ (hist x n) else b n
  have past (x y : Play) (n : Nat) (h : ∀ i, i < n → x i = y i) : F x n = F y n := by
    unfold F
    rw [hist_eq h]
  obtain ⟨x, hx⟩ := causal F past
  exact ⟨x, fun n hn => (hx n).trans (ite_eq_left hn),
    fun n hn => (hx n).trans (ite_eq_right hn)⟩

/-- A pointwise comparison avoids any need for extensionality. -/
theorem response_agrees_causal (p : Player) (σ : Strategy) (b : Play) (n : Nat) :
    (response p σ b).val n = (causalResponse p σ b).val n :=
  let z := causalResponse p σ b
  response_unique z.property.1 z.property.2 n

-- The two players see histories in chronological order, starting with [].
example (σ : Strategy) (b : Play) : responseHistory .first σ b 0 = [] := rfl
example : responseHistory .second (fun s => s.headD 0 * 2 + s.length) (fun i => i+3) 4 =
    [3, 7, 5, 9] := by decide
-- The full-history sum forces the strategy to read every earlier move.
-- A program that reconstructs all earlier turns for each read is impractical here.
#guard (response .first (fun s => s.sum) (fun _ => 1)).val 128 == 2^64 - 1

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

-- A negated predicate is stable even if its truth is undecidable.
example (R : Nat → Play → Prop)
    (det : Determined (request (fun n y => ¬ R n y))) (ex : ∀ n, ∃ y, ¬ R n y) :
    ∃ f : Nat → Play, ∀ n, ¬ R n (f n) :=
  chooseOfDeterminedStable (R := fun n y => ¬ R n y)
    (fun _ _ nn h => nn (fun no => no h)) det ex

-- A single empty row gives a winning first move, with no logical assumptions.
example (R : Nat → Play → Prop) (empty : ∀ y, ¬ R 3 y) :
    Determined (request R) :=
  (determined_request_iff R).mpr (.inl ⟨3, empty⟩)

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
