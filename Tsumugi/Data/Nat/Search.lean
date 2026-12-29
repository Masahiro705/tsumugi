import Tsumugi.Order.AccRec

/-!
# Search with a proof of termination

For a decidable predicate on natural numbers we can walk from zero up to
a witness. An existence proof supplies accessibility of the starting state.
This uses the direct accessibility recursor on Lean 4.37.1. It takes no
selector and makes no decision about arbitrary propositions.
-/

namespace Tsumugi

private def NextIfFalse (P : Nat → Prop) (j i : Nat) : Prop :=
  j = i+1 ∧ ¬ P i

private theorem searchAccessible {P : Nat → Prop} (h : ∃ n, P n) :
    Acc (NextIfFalse P) 0 := by
  have go (d i : Nat) (hit : P (i+d)) : Acc (NextIfFalse P) i := by
    induction d generalizing i with
    | zero => exact .intro _ (fun _ step => False.elim (step.2 hit))
    | succ d ih =>
      refine .intro _ ?_
      rintro j ⟨rfl, _⟩
      apply ih
      rw [Nat.succ_add]
      exact hit
  obtain ⟨n, hn⟩ := h
  exact go n 0 (by rw [Nat.zero_add]; exact hn)

/-- Find a witness of a decidable predicate. The noncomputable marker is
inherited from `AccRec.atAcc`. The returned value includes its specification. -/
noncomputable def searchNat (P : Nat → Prop) [DecidablePred P] (h : ∃ n, P n) :
    {n // P n} :=
  AccRec.atAcc (r := NextIfFalse P) (C := fun _ => {n // P n})
    (fun i next => if hi : P i then ⟨i, hi⟩ else next (i+1) ⟨rfl, hi⟩)
    0 (searchAccessible h)

end Tsumugi
