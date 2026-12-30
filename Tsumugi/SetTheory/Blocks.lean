import Tsumugi.Game.Tail

/-!
# Coding a play by alternating blocks

The subset of ω coding a play `x` starts with a block of `x 0 + 1` ones,
then `x 1 + 1` zeros, and so on. The endpoints are `Game.total x i`.
Merging any two adjacent blocks deletes one switch, so the new code agrees
eventually with the complement of the old one. This lets a choice between
eventual-equality classes of sets of naturals produce an undetermined game.
-/

namespace Tsumugi.SetTheory

open Game

/-- Which block contains position `n`? The left endpoint is included. -/
def blockIndex (x : Play) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let i := blockIndex x n
    if n+1 < total x (i+1) then i else i+1

theorem blockIndex_spec (x : Play) (n : Nat) :
    total x (blockIndex x n) ≤ n ∧ n < total x (blockIndex x n + 1) := by
  induction n with
  | zero => exact ⟨Nat.le_refl _, grows x (Nat.lt_succ_self 0)⟩
  | succ n ih =>
    rw [blockIndex]
    by_cases h : n+1 < total x (blockIndex x n + 1)
    · rw [ite_eq_left h]
      exact ⟨Nat.le_succ_of_le ih.1, h⟩
    · rw [ite_eq_right h]
      exact ⟨Nat.le_of_not_lt h, Nat.lt_of_le_of_lt ih.2 (grows x (Nat.lt_succ_self _))⟩

private theorem total_mono (x : Play) {i j : Nat} (h : i ≤ j) : total x i ≤ total x j :=
  (Nat.eq_or_lt_of_le h).elim (fun e => e ▸ Nat.le_refl _) (fun l => Nat.le_of_lt (grows x l))

/-- Every position belongs to one block. -/
theorem blockIndex_eq (x : Play) {i n : Nat} (lo : total x i ≤ n)
    (hi : n < total x (i+1)) : blockIndex x n = i := by
  have h := blockIndex_spec x n
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt fun lt =>
      Nat.not_le_of_lt hi (Nat.le_trans (total_mono x lt) h.1)
  · exact Nat.le_of_not_lt fun lt =>
      Nat.not_le_of_lt h.2 (Nat.le_trans (total_mono x lt) lo)

/-- The real represented as a subset of ω. -/
def bit (x : Play) (n : Nat) : Prop := turn (blockIndex x n) = .first

theorem bit_iff_turn (x : Play) {i n : Nat} (lo : total x i ≤ n)
    (hi : n < total x (i+1)) : bit x n ↔ turn i = .first := by
  rw [bit, blockIndex_eq x lo hi]

private theorem parity (i : Nat) : turn i = .first ↔ ¬ turn (i+1) = .first := by
  rw [turn]
  cases turn i <;> decide

theorem bit_cases (x : Play) (n : Nat) : bit x n ∨ ¬ bit x n :=
  Decidable.em (turn (blockIndex x n) = .first)

/-- Both values recur arbitrarily late. In particular, this coding does
not use the eventually constant binary sequences. -/
theorem bit_cofinal (x : Play) (b : Nat) :
    (∃ n, b < n ∧ bit x n) ∧ (∃ n, b < n ∧ ¬ bit x n) := by
  have bound (i : Nat) : i ≤ total x i := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ i ih => exact Nat.lt_of_le_of_lt ih (grows x (Nat.lt_succ_self _))
  have atStart (i : Nat) : bit x (total x i) ↔ turn i = .first :=
    bit_iff_turn x (Nat.le_refl _) (grows x (Nat.lt_succ_self _))
  have e : b < total x (2*(b+1)) := by
    apply Nat.le_trans _ (bound _)
    rw [Nat.two_mul]
    exact Nat.le_add_right _ _
  exact ⟨⟨_, e, (atStart _).mpr (turn_even (b+1))⟩,
    ⟨_, Nat.lt_trans e (grows x (Nat.lt_succ_self _)),
      fun h => (parity _).mp (turn_even (b+1)) ((atStart _).mp h)⟩⟩

/-- If two plays have equal codes and the same left endpoint, neither
can end its block before the other. Look at the first bit beyond it. -/
private theorem end_le {x y : Play} (h : ∀ n, bit x n ↔ bit y n)
    {i : Nat} (e : total x i = total y i) : total x (i+1) ≤ total y (i+1) := by
  apply Nat.le_of_not_lt
  intro early
  have lo := Nat.le_of_lt (grows y (Nat.lt_succ_self i))
  rw [← e] at lo
  have eq := h (total y (i+1))
  rw [bit_iff_turn x lo early,
    bit_iff_turn y (Nat.le_refl (total y (i+1))) (grows y (Nat.lt_succ_self _))] at eq
  have bad : turn (i+1) = .first ↔ ¬ turn (i+1) = .first := eq.symm.trans (parity i)
  have no : ¬ turn (i+1) = .first := fun a => bad.mp a a
  exact no (bad.mpr no)

/-- Recover each coordinate without invoking function extensionality. -/
theorem bit_pointwise {x y : Play} (h : ∀ n, bit x n ↔ bit y n) (i : Nat) : x i = y i := by
  have endpoints (i : Nat) : total x i = total y i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      exact Nat.le_antisymm (end_le h ih) (end_le (fun n => (h n).symm) ih.symm)
  have e := endpoints (i+1)
  rw [total, total, endpoints i] at e
  exact Nat.succ.inj (Nat.add_left_cancel e)

theorem bit_injective {x y : Play} (h : ∀ n, bit x n ↔ bit y n) : x = y :=
  funext (bit_pointwise h)

/-- Beyond the merged block, the same interval now has the opposite parity. -/
theorem bit_merge (k : Nat) (x : Play) :
    ∃ b, ∀ n : Nat, b < n → (bit (merge k x) n ↔ ¬ bit x n) := by
  let y := merge k x
  refine ⟨total y (k+1), fun n hn => ?_⟩
  have bounds := blockIndex_spec y n
  have above : k+1 ≤ blockIndex y n :=
    Nat.le_of_not_lt fun lt => Nat.not_le_of_lt bounds.2
      (Nat.le_trans (total_mono y lt) (Nat.le_of_lt hn))
  obtain ⟨t, eq⟩ := Nat.exists_eq_add_of_le above
  rw [eq] at bounds
  have lo : total x (k+2+t) ≤ n := (mergeAlign x k t).symm ▸ bounds.1
  have hi : n < total x (k+2+t+1) := (mergeAlign x k (t+1)).symm ▸ bounds.2
  rw [bit_iff_turn y bounds.1 bounds.2, bit_iff_turn x lo hi, Nat.succ_add (k+1) t]
  exact parity _

end Tsumugi.SetTheory
