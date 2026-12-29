import Tsumugi.Game.Basic
import Tsumugi.Logic.Choice

/-!
# One quotient whose sections refute determinacy

Encode a play by its cumulative sums of positive increments. Identify two
plays when the sums eventually agree, allowing a shift in their indices.

1. Merging two adjacent increments changes the shift by one. A strategy can
   be followed on *both* the original and the merged play (`twin`).
2. Once a representative is fixed for the whole class, parity of the shift
   to that representative gives opposite winners on those two plays (`flips`).
3. No strategy can therefore win. A single section suffices for this argument.
   Only `sectionOfAC` uses the general choice hypothesis to supply a section.

All statements about determinacy and choice are conditional.
-/

namespace Tsumugi.Game

/-- Combine two positive increments, deleting one position in the play. -/
def merge (k : Nat) (x : Play) (i : Nat) : Nat :=
  if i < k then x i else if i = k then x i + x (i+1) + 1 else x (i+1)

/-- Computing the first m entries of the merge uses at most m+1 entries. -/
theorem mergePast (k : Nat) (x y : Play) (m : Nat)
    (h : ∀ i, i < m+1 → x i = y i) : hist (merge k x) m = hist (merge k y) m := by
  apply hist_eq
  intro i hi
  unfold merge
  rw [h i (Nat.lt_succ_of_lt hi), h (i+1) (Nat.succ_lt_succ hi)]

/-- Merge at an opponent's turn. After the merge, the turns in the
two plays are opposite: a move prescribed by the strategy in one play
can be copied into an unrestricted move of the other. -/
theorem twin (p : Player) (σ : Strategy) (k : Nat) (hk : turn k ≠ p) :
    ∃ x, Follows p σ x ∧ Follows p σ (merge k x) := by
  let other (x : Play) : Play := fun
    | 0 => 0
    | m+1 => σ (hist (merge k x) m)
  let F (x : Play) (n : Nat) := if turn n = p then σ (hist x n) else other x n
  have past (x y : Play) (n : Nat) (h : ∀ i, i < n → x i = y i) : F x n = F y n := by
    have e : other x n = other y n := by
      cases n with
      | zero => rfl
      | succ m => exact congrArg σ (mergePast k x y m h)
    unfold F
    rw [hist_eq h, e]
  obtain ⟨x, hx⟩ := causal F past
  have ok : Follows p σ x := fun n hn => (hx n).trans (ite_eq_left hn)
  refine ⟨x, ok, ?_⟩
  intro n hn
  by_cases small : n < k
  · have e : hist (merge k x) n = hist x n :=
      hist_eq (fun _ hi => ite_eq_left (Nat.lt_trans hi small))
    rw [e]
    exact (ite_eq_left small).trans (ok n hn)
  · have ne : n ≠ k := fun e => hk (e ▸ hn)
    have hn' : turn (n+1) ≠ p := by
      rw [turn, hn]
      exact p.other_ne
    unfold merge
    rw [ite_eq_right small, ite_eq_right ne]
    exact (hx (n+1)).trans (ite_eq_right hn')

/-! ## Tails of strictly increasing sequences -/

/-- Move `i` contributes the positive increment `x i + 1`. -/
def total (x : Play) : Nat → Nat
  | 0 => 0
  | i+1 => total x i + (x i + 1)

theorem grows (x : Play) {i j : Nat} (h : i < j) : total x i < total x j := by
  induction j with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ j ih =>
    have s : total x j < total x (j+1) := Nat.lt_add_of_pos_right (Nat.succ_pos _)
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | inl he => exact he.symm ▸ s
    | inr hl => exact Nat.lt_trans (ih hl) s

theorem totalInj (x : Play) {i j : Nat} (e : total x i = total x j) : i = j := by
  apply Decidable.byContradiction
  intro ne
  cases Nat.lt_or_gt_of_ne ne with
  | inl h => exact Nat.ne_of_lt (grows x h) e
  | inr h => exact Nat.ne_of_lt (grows x h) e.symm

/-- Discarding i and j entries makes the cumulative sums agree. -/
def Align (x y : Play) (i j : Nat) : Prop :=
  ∀ n, total x (i+n) = total y (j+n)

theorem join {x y z : Play} {i j k l : Nat} (h : Align x y i j) (g : Align y z k l) :
    Align x z (i+k) (l+j) := by
  intro n
  rw [Nat.add_assoc, Nat.add_assoc l, h (k+n), Nat.add_left_comm j k, g (j+n)]

/-- Tail agreement with an arbitrary shift. -/
def tails : Setoid Play where
  r x y := ∃ i j, Align x y i j
  iseqv := {
    refl := fun _ => ⟨0, 0, fun _ => rfl⟩
    symm := fun ⟨i, j, h⟩ => ⟨j, i, fun n => (h n).symm⟩
    trans := fun ⟨_, _, h⟩ ⟨_, _, g⟩ => ⟨_, _, join h g⟩
  }

/-- The quotient formed without selecting any representatives. -/
abbrev TailClass := Quotient tails

def proj : Play → TailClass := Quotient.mk tails

theorem before (x : Play) (k : Nat) {i : Nat} (hi : i ≤ k) :
    total x i = total (merge k x) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he : merge k x i = x i := ite_eq_left hi
    rw [total, total, he, ih (Nat.le_of_lt hi)]

/-- After the combined increment, the totals agree with a shift of one. -/
theorem mergeAlign (x : Play) (k : Nat) :
    Align x (merge k x) (k+2) (k+1) := by
  intro n
  induction n with
  | zero =>
    have he : merge k x k = x k + x (k+1) + 1 := by
      unfold merge
      rw [ite_eq_right (Nat.lt_irrefl k), ite_eq_left rfl]
    change total x (k+1) + (x (k+1) + 1) =
      total (merge k x) k + (merge k x k + 1)
    rw [total, before x k (Nat.le_refl k), he, Nat.add_assoc,
      Nat.add_assoc (x k) 1, Nat.one_add, Nat.add_assoc (x k), Nat.add_assoc (x k)]
  | succ n ih =>
    have hk : k < k+1+n := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_add_right _ _)
    have he : merge k x (k+1+n) = x (k+2+n) := by
      unfold merge
      rw [ite_eq_right (Nat.not_lt_of_le (Nat.le_of_lt hk)),
        ite_eq_right (Nat.ne_of_lt hk).symm, Nat.succ_add (k+1) n]
    rw [Nat.add_succ, Nat.add_succ (k+1), total, total, ih, he]

/-- Moving both indices forward by the same amount preserves parity. -/
theorem parityPair (a b t : Nat) : turn (a+t+(b+t)) = turn (a+b) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.add_succ a, Nat.add_succ b, Nat.succ_add, Nat.add_succ, turn, turn,
      Player.other_other, ih]

/-- The parity of the shift is independent of the chosen alignment. -/
theorem wellDefined {x y : Play} {i j k l : Nat}
    (h : Align x y i j) (g : Align x y k l) : turn (i+j) = turn (k+l) := by
  have eq : i+l = k+j :=
    totalInj x ((h l).trans ((congrArg (total y) (Nat.add_comm j l)).trans (g j).symm))
  rw [← parityPair i j l, ← parityPair k l j, eq, Nat.add_comm j l]

/-- The first player wins if the shift relative to the representative
is even. The sum of the indices has the same parity as their difference. -/
def win (s : TailClass → Play) (x : Play) : Prop :=
  ∃ i j, Align x (s (proj x)) i j ∧ turn (i+j) = .first

def IsSection (s : TailClass → Play) : Prop := ∀ q, proj (s q) = q

/-- A simultaneous choice of representatives for the tail classes. -/
def HasSection : Prop := ∃ s, IsSection s

/-- Merging changes the winner because both plays use *the same* representative. -/
theorem flips (s : TailClass → Play) (hs : IsSection s) (x : Play) (k : Nat) :
    win s x ↔ ¬ win s (merge k x) := by
  let y := merge k x
  have h : Align x y (k+2) (k+1) := mergeAlign x k
  have eq : proj x = proj y := Quotient.sound (s := tails) ⟨_, _, h⟩
  have rel : tails.r y (s (proj y)) := Quotient.exact (s := tails) (hs (proj y)).symm
  obtain ⟨i, j, e⟩ := rel
  have ex : Align x (s (proj x)) (k+2+i) (j+(k+1)) := by
    rw [eq]
    exact join h e
  have odd : turn (k+2+i+(j+(k+1))) = (turn (i+j)).other := by
    rw [Nat.add_comm (k+2), Nat.add_succ i, Nat.succ_add, turn, parityPair]
  constructor
  · rintro ⟨a, b, hab, hp⟩ ⟨c, d, hcd, hq⟩
    have bad := (wellDefined ex hab).trans hp
    rw [odd, wellDefined e hcd, hq] at bad
    cases bad
  · intro no
    refine ⟨_, _, ex, ?_⟩
    rw [odd]
    cases hp : turn (i+j) with
    | first => exact False.elim (no ⟨i, j, e, hp⟩)
    | second => rfl

/-- The two plays defeat any proposed winning strategy. -/
theorem undetermined (s : TailClass → Play) (hs : IsSection s) : ¬ Determined (win s) := by
  intro h
  cases h with
  | inl h =>
    obtain ⟨σ, w⟩ := h
    obtain ⟨x, a, b⟩ := twin .first σ 1 (by decide)
    exact (flips s hs x 1).mp (w x a) (w _ b)
  | inr h =>
    obtain ⟨σ, w⟩ := h
    obtain ⟨x, a, b⟩ := twin .second σ 0 (by decide)
    exact w x a ((flips s hs x 0).mpr (w _ b))

/-- A family supporting determinacy cannot contain the payoff built
from a section, even if a section exists in the ambient theory. -/
theorem outside {Γ : (Play → Prop) → Prop} (det : DetOn Γ)
    (s : TailClass → Play) (hs : IsSection s) : ¬ Γ (win s) :=
  fun hw => undetermined s hs (det _ hw)

/-- Full determinacy rules out even this one simultaneous choice. -/
theorem adForbidsSection : AD → ¬ HasSection :=
  fun ad ⟨s, hs⟩ => undetermined s hs (ad _)

/-- Apply choice only to the fibers of this particular quotient map. -/
theorem sectionOfAC (ac : AC.{0,0}) : HasSection := ac.sectionOfQuotient tails

/-- Choice and full determinacy cannot hold over the same plays and payoffs. -/
theorem incompatible : AC.{0,0} → ¬ AD :=
  fun ac ad => adForbidsSection ad (sectionOfAC ac)

end Tsumugi.Game
