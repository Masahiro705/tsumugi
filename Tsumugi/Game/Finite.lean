import Tsumugi.Game.Basic
import Tsumugi.Data.Nat.Least

/-!
# Backward induction with infinitely many possible moves

A uniform finite bound on the *number* of moves that matter does not bound
their values. At every node, recurse on every continuation and choose the
least winning move if one exists. This replaces arbitrary choice among
strategies with a canonical rule. The definition needs only UC and EM.
-/

namespace Tsumugi.Game

/-- Agreement on the first `n` moves suffices to decide the outcome. -/
def BoundedBy (n : Nat) (W : Payoff) : Prop :=
  ∀ x y, hist x n = hist y n → (W x ↔ W y)

/-- The bound may depend on the payoff, but is uniform over plays. -/
def FiniteHorizon (W : Payoff) : Prop := ∃ n, BoundedBy n W

/-- Carry a strategy as data for use at a parent node. -/
structure Solution (W : Payoff) where
  winner : Player
  strategy : Strategy
  firstWins : winner = .first → ∀ x, Follows .first strategy x → W x
  secondWins : winner = .second → ∀ x, Follows .second strategy x → ¬ W x

namespace Solution

variable {W : Payoff}

def first (σ : Strategy) (h : ∀ x, Follows .first σ x → W x) : Solution W :=
  ⟨.first, σ, fun _ => h, fun e => nomatch e⟩

def second (σ : Strategy) (h : ∀ x, Follows .second σ x → ¬ W x) : Solution W :=
  ⟨.second, σ, (fun e => nomatch e), fun _ => h⟩

theorem determined (r : Solution W) : Determined W := by
  cases h : r.winner with
  | first => exact .inl ⟨_, r.firstWins h⟩
  | second => exact .inr ⟨_, r.secondWins h⟩

end Solution

def prepend (a : Nat) (y : Play) : Play
  | 0 => a
  | i+1 => y i

theorem prepend_tail (x : Play) : prepend (x 0) (tail x) = x := by
  funext i
  cases i <;> rfl

/-- After the opening move, the players swap roles. -/
def afterMove (W : Payoff) (a : Nat) : Payoff := fun x => ¬ W (prepend a x)

theorem BoundedBy.afterMove {n : Nat} {W : Payoff} (h : BoundedBy (n+1) W) (a : Nat) :
    BoundedBy n (Game.afterMove W a) := by
  intro x y e
  apply not_congr
  apply h
  rw [hist_succ, hist_succ]
  exact congrArg (List.cons a) e

/-- A strategy specifies an opening move and a continuation after every opening. -/
def branch (a : Nat) (k : Nat → Strategy) : Strategy
  | [] => a
  | b :: s => k b s

theorem Follows.tail {p : Player} {a : Nat} {k : Nat → Strategy} {x : Play}
    (h : Follows p (branch a k) x) : Follows p.other (k (x 0)) (Game.tail x) := by
  intro n hn
  have hp : turn (n+1) = p := by rw [turn, hn, Player.other_other]
  have e := h _ hp
  rw [hist_succ] at e
  exact e

private def combine (uc : UniqueChoice.{0}) (em : EM) (W : Payoff)
    (child : ∀ a, Solution (afterMove W a)) : Solution W := by
  let opening (a : Nat) := (child a).winner = .second
  let k (a : Nat) := (child a).strategy
  letI := em.decidable uc (∃ a, opening a)
  if h : ∃ a, opening a then
    let a := uc.leastNat em h
    refine .first (branch a.val k) ?_
    intro x hx
    have move : x 0 = a.val := hx 0 rfl
    have win : opening (x 0) := move.symm ▸ a.property.1
    have nn : ¬ ¬ W (prepend (x 0) (tail x)) :=
      (child (x 0)).secondWins win _ hx.tail
    rw [prepend_tail] at nn
    exact em.byContradiction nn
  else
    -- The first argument to branch is unused on the second player's turns.
    refine .second (branch 0 k) ?_
    intro x hx
    have win : (child (x 0)).winner = .first := by
      cases e : (child (x 0)).winner with
      | first => rfl
      | second => exact False.elim (h ⟨_, e⟩)
    have no : ¬ W (prepend (x 0) (tail x)) := (child (x 0)).firstWins win _ hx.tail
    rw [prepend_tail] at no
    exact no

/-- Construct a certified winner and strategy. No countable choice is needed. -/
def solveFinite (uc : UniqueChoice.{0}) (em : EM) (n : Nat) (W : Payoff)
    (bound : BoundedBy n W) : Solution W := by
  induction n generalizing W with
  | zero =>
    let z : Play := fun _ => 0
    have eq (x : Play) : W z ↔ W x :=
      bound z x rfl
    letI := em.decidable uc (W z)
    if h : W z then
      exact .first (fun _ => 0) (fun x _ => (eq x).mp h)
    else
      exact .second (fun _ => 0) (fun x _ hx => h ((eq x).mpr hx))
  | succ n ih => exact combine uc em W (fun a => ih _ (bound.afterMove a))

theorem detOnFinite (uc : UniqueChoice.{0}) (em : EM) : DetOn FiniteHorizon := by
  rintro W ⟨n, bound⟩
  exact (solveFinite uc em n W bound).determined

theorem detOnFinite_to_em (d : DetOn FiniteHorizon) : EM :=
  fun P => (determined_constant_iff P).mp (d _ ⟨0, fun _ _ _ => Iff.rfl⟩)

/-- Constant games witness necessity of EM, already at horizon zero. -/
theorem detOnFinite_iff_em (uc : UniqueChoice.{0}) : DetOn FiniteHorizon ↔ EM :=
  ⟨detOnFinite_to_em, detOnFinite uc⟩

end Tsumugi.Game
