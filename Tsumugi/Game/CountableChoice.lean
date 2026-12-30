import Tsumugi.Game.Basic
import Tsumugi.Data.Baire
import Tsumugi.Logic.ExcludedMiddle

/-!
# Selecting countably many points of Baire space

The first player requests an index and the second writes a witness, digit by
digit. Determinacy of a single game has a constructive characterization.
To obtain actual witnesses in a proof, it suffices that membership in the
specified relation admits double negation elimination. Full AD implies EM.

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

/-- A family of double-negated answers already gives a strategy. -/
private theorem determinedOfNotNot {R : Nat → Play → Prop}
    (f : Nat → Play) (hf : ∀ n, ¬ ¬ R n (f n)) : Determined (request R) := by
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
  exact hf (x 0) (fun good => bad (e.symm ▸ good))

/-- With a family of witnesses, the second player reads the requested row. -/
theorem determinedOfAnswers {R : Nat → Play → Prop}
    (f : Nat → Play) (hf : ∀ n, R n (f n)) : Determined (request R) :=
  determinedOfNotNot f (fun n no => no (hf n))

/-- A winning first move identifies an empty row. A winning reply uniformly
gives double-negated answers. Both directions work without excluded middle. -/
theorem determined_request_iff (R : Nat → Play → Prop) :
    Determined (request R) ↔
      (∃ n, ∀ y, ¬ R n y) ∨ (∃ f : Nat → Play, ∀ n, ¬ ¬ R n (f n)) := by
  constructor
  · rintro (⟨σ, h⟩ | ⟨σ, h⟩)
    · left
      refine ⟨σ [], fun y => ?_⟩
      obtain ⟨x, hx, init, eq⟩ := answer σ y
      have no : ¬ R (x 0) (odds x) := h x hx
      rw [init, eq] at no
      exact no
    · right
      let z (n : Nat) := response .second σ (fun _ => n)
      refine ⟨fun n => odds (z n).val, fun n => ?_⟩
      have nn : ¬ ¬ R ((z n).val 0) (odds (z n).val) := h (z n).val (z n).property.1
      have e : (z n).val 0 = n := (z n).property.2 0 (by decide)
      rw [e] at nn
      exact nn
  · rintro (⟨n, empty⟩ | ⟨f, good⟩)
    · left
      refine ⟨fun _ => n, fun x hx => ?_⟩
      have e : x 0 = n := hx 0 rfl
      show ¬ R (x 0) (odds x)
      rw [e]
      exact empty _
    · exact determinedOfNotNot f good

/-- Stability of the given relation suffices when every row is inhabited. -/
theorem chooseOfDeterminedStable {R : Nat → Play → Prop}
    (stable : ∀ n y, ¬ ¬ R n y → R n y)
    (det : Determined (request R)) (ex : ∀ n, ∃ y, R n y) :
    ∃ f : Nat → Play, ∀ n, R n (f n) := by
  rcases (determined_request_iff R).mp det with ⟨n, empty⟩ | ⟨f, h⟩
  · obtain ⟨y, hy⟩ := ex n
    exact False.elim (empty y hy)
  · exact ⟨f, fun n => stable n _ (h n)⟩

/-- Use excluded middle to supply stability for arbitrary membership. -/
theorem chooseOfDetermined (em : EM) {R : Nat → Play → Prop}
    (det : Determined (request R)) (ex : ∀ n, ∃ y, R n y) :
    ∃ f : Nat → Play, ∀ n, R n (f n) :=
  chooseOfDeterminedStable (fun _ _ => em.byContradiction) det ex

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

/-- With EM, countable choice on Baire space exactly characterizes determinacy
of this family of games. In particular, this restricted form coexists with AC. -/
theorem detOnRequests_iff (em : EM) : DetOn Requests ↔ CountableChoiceBaire := by
  refine ⟨fun det => det.countableChoice em (fun R => ⟨R, rfl⟩), ?_⟩
  rintro cc _ ⟨R, rfl⟩
  cases em (∃ n, ¬ ∃ y, R n y) with
  | inl empty =>
    obtain ⟨n, hn⟩ := empty
    exact (determined_request_iff R).mpr (.inl ⟨n, fun y hy => hn ⟨y, hy⟩⟩)
  | inr all =>
    have ex (n : Nat) : ∃ y, R n y :=
      em.byContradiction fun no => all ⟨n, no⟩
    obtain ⟨f, hf⟩ := cc R ex
    exact determinedOfAnswers f hf

end Tsumugi.Game

namespace Tsumugi.Game

theorem detOnRequests_to_wem (d : DetOn Requests) : WEM :=
  fun P => (determined_constant_iff (¬ P)).mp (d _ ⟨fun _ _ => P, rfl⟩)

theorem detOnRequests_to_lpo (d : DetOn Requests) : LPO := by
  intro b
  let R : Nat → Play → Prop := fun n _ => b n = false
  rcases (determined_request_iff R).mp (d _ ⟨R, rfl⟩) with ⟨n, no⟩ | ⟨_, yes⟩
  · left
    refine ⟨n, ?_⟩
    cases h : b n with
    | true => rfl
    | false => exact False.elim (no (fun _ => 0) h)
  · exact .inr fun n => Decidable.not_not.mp (yes n)

end Tsumugi.Game
