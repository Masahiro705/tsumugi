import Tsumugi.Logic.Principles

/-!
# Alternating games on the natural numbers

A strategy can inspect only a finite history. The first player wins exactly
when the completed play belongs to the payoff set. `DetOn Γ` restricts the
payoff sets. `AD` quantifies over all of them and is only a hypothesis.

The constructions here use ordinary induction and finite approximations.
In particular, playing against a strategy needs no choice of a witness.
-/

namespace Tsumugi.Game

/-- A point in Baire space records the moves of both players in order. -/
abbrev Play := Nat → Nat

/-- The input lists all earlier moves, oldest first. -/
abbrev Strategy := List Nat → Nat

/-- A set of plays won by the first player. -/
abbrev Payoff := Play → Prop

inductive Player where
  | first
  | second
  deriving DecidableEq

def Player.other : Player → Player
  | .first => .second
  | .second => .first

theorem Player.other_other (p : Player) : p.other.other = p := by cases p <;> rfl

theorem Player.other_ne (p : Player) : p.other ≠ p := by cases p <;> decide

/-- Uses zero-based move numbers. -/
def turn : Nat → Player
  | 0 => .first
  | n+1 => (turn n).other

theorem turn_even (n : Nat) : turn (2*n) = .first := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, turn, turn, Player.other_other, ih]

theorem turn_odd (n : Nat) : turn (2*n+1) = .second := by
  rw [turn, turn_even]
  rfl

/-- Drop the opening move. -/
def tail (x : Play) : Play := fun i => x (i+1)

/-- A history is written oldest first. Structural recursion makes both the
empty history and the effect of the opening move definitional equalities. -/
def hist (x : Play) : Nat → List Nat
  | 0 => []
  | n+1 => x 0 :: hist (tail x) n

theorem hist_succ (x : Play) (n : Nat) :
    hist x (n+1) = x 0 :: hist (tail x) n := rfl

theorem hist_length (x : Play) (n : Nat) : (hist x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih (tail x))

theorem hist_eq {x y : Play} {n : Nat} (h : ∀ i, i < n → x i = y i) :
    hist x n = hist y n := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih =>
    have e : hist (tail x) n = hist (tail y) n :=
      ih (fun i hi => h (i+1) (Nat.succ_lt_succ hi))
    rw [hist_succ, hist_succ, h 0 (Nat.zero_lt_succ n), e]

/-- The opponent is unrestricted. -/
def Follows (p : Player) (σ : Strategy) (x : Play) : Prop :=
  ∀ n, turn n = p → x n = σ (hist x n)

/-- A winning strategy exists for one of the players. -/
def Determined (W : Payoff) : Prop :=
  (∃ σ, ∀ x, Follows .first σ x → W x) ∨ (∃ σ, ∀ x, Follows .second σ x → ¬ W x)

/-- Determinacy for a specified family of payoffs. -/
def DetOn (Γ : Payoff → Prop) : Prop := ∀ W, Γ W → Determined W

/-- Full determinacy for games of length ω with natural number moves. -/
def AD : Prop := ∀ W, Determined W

theorem AD.detOn (ad : AD) (Γ : Payoff → Prop) : DetOn Γ :=
  fun W _ => ad W

/-- Restrict a determinacy proof to any subfamily of payoffs. -/
theorem DetOn.mono {Γ Δ : Payoff → Prop} (det : DetOn Γ)
    (sub : ∀ W, Δ W → Γ W) : DetOn Δ :=
  fun W h => det W (sub W h)

/-- The plays starting with the finite list of moves `s`. -/
def cylinder : List Nat → Payoff
  | [], _ => True
  | a :: s, x => x 0 = a ∧ cylinder s (fun i => x (i+1))

/-- The first player can prescribe one move. The second can always spoil
a longer prescribed prefix by playing a different second move. -/
theorem determined_cylinder (s : List Nat) : Determined (cylinder s) := by
  match s with
  | [] => exact .inl ⟨fun _ => 0, fun _ _ => trivial⟩
  | [a] => exact .inl ⟨fun _ => a, fun _ h => ⟨h 0 rfl, trivial⟩⟩
  | _ :: b :: _ =>
    right
    refine ⟨fun _ => b+1, fun x h hx => ?_⟩
    exact Nat.ne_of_lt (Nat.lt_succ_self b) (hx.2.1.symm.trans (h 1 rfl))

/-- An explicit family admitting determinacy without a logical assumption. -/
theorem detOnCylinders : DetOn (fun W => ∃ s, W = cylinder s) := by
  rintro _ ⟨s, rfl⟩
  exact determined_cylinder s

/-- Solve a strictly causal recursion: output `n` depends only on entries
before `n`. After `n+1` iterations, the nth entry stops changing. -/
def causal (F : Play → Play)
    (h : ∀ x y n, (∀ i, i < n → x i = y i) → F x n = F y n) :
    {x : Play // ∀ n, x n = F x n} := by
  let a : Nat → Play := Nat.rec (fun _ => 0) (fun _ z => F z)
  have stable (m l i : Nat) (hm : i < m) (hl : i < l) : a m i = a l i := by
    induction m generalizing l i with
    | zero => exact False.elim (Nat.not_lt_zero i hm)
    | succ m ih =>
      cases l with
      | zero => exact False.elim (Nat.not_lt_zero i hl)
      | succ l =>
        apply h (a m) (a l)
        intro j hj
        exact ih l j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hm))
          (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hl))
  refine ⟨fun n => a (n+1) n, fun n => ?_⟩
  exact h (a n) _ n (fun i hi => stable n (i+1) i hi (Nat.lt_succ_self i))

/-- Extend a history by the move at its right endpoint. -/
theorem hist_append (x : Play) (n : Nat) : hist x (n+1) = hist x n ++ [x n] := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons (x 0)) (ih (tail x))

/-- Compute a whole prefix in one pass. Each strategy move is evaluated once.
The oldest-first list interface still allows quadratic work in the prefix length,
even before counting the strategy's own cost. -/
def responseHistory (p : Player) (σ : Strategy) (b : Play) : Nat → List Nat
  | 0 => []
  | n+1 =>
    let s := responseHistory p σ b n
    s ++ [if turn n = p then σ s else b n]

/-- Follow `σ` with the opponent playing `b n` on move `n` of the full play.
Use `responseHistory` to obtain many consecutive moves in one call. -/
def response (p : Player) (σ : Strategy) (b : Play) :
    {x : Play // Follows p σ x ∧ ∀ n, turn n ≠ p → x n = b n} := by
  let x : Play := fun n => if turn n = p then σ (responseHistory p σ b n) else b n
  have prefixEq (n : Nat) : hist x n = responseHistory p σ b n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [hist_append, ih]; rfl
  refine ⟨x, fun n hn => ?_, fun n hn => ite_eq_right hn⟩
  rw [prefixEq]
  exact ite_eq_left hn

/-- Every solution to the response equations, including the one obtained by
`causal`, has exactly this prefix. No function extensionality is needed. -/
theorem responseHistory_eq_hist {p : Player} {σ : Strategy} {b x : Play}
    (follow : Follows p σ x) (opp : ∀ n, turn n ≠ p → x n = b n) (n : Nat) :
    responseHistory p σ b n = hist x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [hist_append, responseHistory, ih]
    change hist x n ++ [if turn n = p then σ (hist x n) else b n] = hist x n ++ [x n]
    by_cases h : turn n = p
    · rw [ite_eq_left h, follow n h]
    · rw [ite_eq_right h, opp n h]

/-- Agreement at every move, including with a play specified independently. -/
theorem response_unique {p : Player} {σ : Strategy} {b x : Play}
    (follow : Follows p σ x) (opp : ∀ n, turn n ≠ p → x n = b n) (n : Nat) :
    (response p σ b).val n = x n := by
  change (if turn n = p then σ (responseHistory p σ b n) else b n) = x n
  by_cases h : turn n = p
  · rw [ite_eq_left h, responseHistory_eq_hist follow opp, follow n h]
  · rw [ite_eq_right h, opp n h]

/-- Determinacy of a constant payoff already decides the proposition in `Prop`. -/
theorem determined_constant_iff (P : Prop) : Determined (fun _ => P) ↔ P ∨ ¬ P := by
  constructor
  · intro h
    cases h with
    | inl h =>
      obtain ⟨σ, w⟩ := h
      let z := response .first σ (fun _ => 0)
      exact Or.inl (w z.val z.property.1)
    | inr h =>
      obtain ⟨σ, w⟩ := h
      let z := response .second σ (fun _ => 0)
      exact Or.inr (w z.val z.property.1)
  · intro h
    exact h.elim (fun hp => .inl ⟨fun _ => 0, fun _ _ => hp⟩)
      (fun hn => .inr ⟨fun _ => 0, fun _ _ => hn⟩)

/-- Full determinacy implies propositional excluded middle. -/
theorem adToEM (ad : AD) : EM :=
  fun P => (determined_constant_iff P).mp (ad _)

end Tsumugi.Game
