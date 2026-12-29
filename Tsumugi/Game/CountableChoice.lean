import Tsumugi.Game.Basic
import Tsumugi.Data.Baire
import Tsumugi.Logic.ExcludedMiddle

/-!
# Selecting countably many points of Baire space

The first player requests an index and the second writes a witness, digit by
digit. For a given relation, determinacy of just this game suffices together
with excluded middle. Full AD also supplies the required excluded middle.

This result concerns subsets of Baire space. It does not assert countable
choice for arbitrary types or dependent choice.
-/

namespace Tsumugi.Game

/-- The sequence written by the second player. -/
def odds (x : Play) : Play := fun n => x (2*n + 1)

/-- The first player wins if the answer to the first move is invalid. -/
def request (R : Nat → Play → Prop) : Payoff := fun x => ¬ R (x 0) (odds x)

/-- Both moves in a round use the same answer digit. Structural recursion
keeps the arithmetic proof independent of propositional extensionality. -/
private def roundIndex : Nat → Nat
  | 0 | 1 => 0
  | n+2 => roundIndex n + 1

private theorem roundIndex_odd (n : Nat) : roundIndex (2*n+1) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ]
    exact congrArg Nat.succ ih

/-- Any prescribed answer can be played against a first-player strategy. -/
theorem answer (σ : Strategy) (y : Play) :
    ∃ x, Follows .first σ x ∧ x 0 = σ [] ∧ odds x = y := by
  let z := response .first σ (fun i => y (roundIndex i))
  have ini : z.val 0 = σ [] := z.property.1 0 rfl
  refine ⟨z.val, z.property.1, ini, ?_⟩
  apply funext
  intro n
  have odd : turn (2*n + 1) ≠ .first := by rw [turn_odd]; decide
  exact (z.property.2 _ odd).trans (congrArg y (roundIndex_odd n))

/-- A first-player strategy fails on a single witness for its first move.
A second-player strategy supplies a uniform response for *every* first move.
Excluded middle is used only to eliminate the double negation of membership. -/
theorem chooseOfDetermined (em : EM) {R : Nat → Play → Prop}
    (det : Determined (request R)) (ex : ∀ n, ∃ y, R n y) :
    ∃ f : Nat → Play, ∀ n, R n (f n) := by
  cases det with
  | inl h =>
    obtain ⟨σ, w⟩ := h
    obtain ⟨y, hy⟩ := ex (σ [])
    obtain ⟨x, hx, ini, ans⟩ := answer σ y
    have bad : ¬ R (x 0) (odds x) := w x hx
    rw [ini, ans] at bad
    exact False.elim (bad hy)
  | inr h =>
    obtain ⟨σ, w⟩ := h
    let z := fun n => response .second σ (fun _ => n)
    refine ⟨fun n => odds (z n).val, fun n => ?_⟩
    have nn : ¬ ¬ R ((z n).val 0) (odds (z n).val) := w (z n).val (z n).property.1
    have ini : (z n).val 0 = n := (z n).property.2 0 (by decide)
    rw [ini] at nn
    exact em.byContradiction nn

/-- Restricted determinacy suffices if the specified family covers each
request payoff. For a single such payoff, use `chooseOfDetermined`. -/
theorem DetOn.countableChoice {Γ : Payoff → Prop} (det : DetOn Γ)
    (em : EM) (covers : ∀ R, Γ (request R)) : CountableChoiceBaire :=
  fun R => chooseOfDetermined em (det _ (covers R))

/-- The determinacy route to countable choice on Baire space. -/
theorem adToCountableChoice (ad : AD) : CountableChoiceBaire :=
  fun R => chooseOfDetermined (adToEM ad) (ad (request R))

/-- Exactly the games in which the first player requests one infinite sequence. -/
def Requests (W : Payoff) : Prop := ∃ R, W = request R

/-- With a family of witnesses, the second player reads the requested row. -/
theorem determinedOfAnswers {R : Nat → Play → Prop}
    (f : Nat → Play) (hf : ∀ n, R n (f n)) : Determined (request R) := by
  let reply : Strategy := fun s => f (s.headD 0) (roundIndex s.length)
  right
  refine ⟨reply, fun x h bad => ?_⟩
  have e : odds x = f (x 0) := by
    apply funext
    intro i
    have played := h (2*i+1) (turn_odd i)
    unfold reply at played
    rw [hist_length, roundIndex_odd, hist_succ] at played
    exact played
  exact bad (e.symm ▸ hf (x 0))

/-- With EM, countable choice on Baire space exactly characterizes determinacy
of this family of games. In particular, this restricted form coexists with AC. -/
theorem detOnRequests_iff (em : EM) : DetOn Requests ↔ CountableChoiceBaire := by
  refine ⟨fun det => det.countableChoice em (fun R => ⟨R, rfl⟩), ?_⟩
  rintro cc _ ⟨R, rfl⟩
  cases em (∃ n, ¬ ∃ y, R n y) with
  | inl empty =>
    obtain ⟨n, hn⟩ := empty
    left
    refine ⟨fun _ => n, fun x h hx => ?_⟩
    have e : x 0 = n := h 0 rfl
    exact hn ⟨odds x, e ▸ hx⟩
  | inr all =>
    have ex (n : Nat) : ∃ y, R n y :=
      em.byContradiction fun no => all ⟨n, no⟩
    obtain ⟨f, hf⟩ := cc R ex
    exact determinedOfAnswers f hf

end Tsumugi.Game
