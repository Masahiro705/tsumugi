import Tsumugi.SetTheory.Blocks
import Tsumugi.Logic.UniqueChoice

/-!
# A game from a transversal

Group plays whose block codes eventually agree up to a possible flip.
A transversal picks one orientation per class. The first player wins on
the side that eventually agrees with its representative. The transversal
is used as a predicate throughout. This avoids choosing a function on the
quotient, even by unique choice.
-/

namespace Tsumugi.SetTheory.PartitionGame

open Game

def Agree (x y : Play) : Prop := ∃ b, ∀ n : Nat, b < n → (bit x n ↔ bit y n)
def Opposite (x y : Play) : Prop := ∃ b, ∀ n : Nat, b < n → (bit x n ↔ ¬ bit y n)
def Related (x y : Play) : Prop := Agree x y ∨ Opposite x y

variable {x y z : Play}

theorem Agree.refl (x : Play) : Agree x x := ⟨0, fun _ _ => Iff.rfl⟩

theorem Agree.symm : Agree x y → Agree y x :=
  fun ⟨b, h⟩ => ⟨b, fun n hn => (h n hn).symm⟩

theorem Opposite.symm : Opposite x y → Opposite y x := by
  rintro ⟨b, h⟩
  refine ⟨b, fun n hn => ⟨fun hy hx => (h n hn).mp hx hy, fun hx => ?_⟩⟩
  exact (bit_cases y n).elim id (fun hy => False.elim (hx ((h n hn).mpr hy)))

private theorem combine {P Q S : Nat → Prop}
    (p : ∃ b, ∀ n, b < n → P n) (q : ∃ b, ∀ n, b < n → Q n)
    (step : ∀ n, P n → Q n → S n) : ∃ b, ∀ n, b < n → S n := by
  obtain ⟨a, ha⟩ := p
  obtain ⟨b, hb⟩ := q
  exact ⟨max a b, fun n hn => step n (ha n (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hn))
    (hb n (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hn))⟩

theorem Agree.trans (a : Agree x y) (b : Agree y z) : Agree x z :=
  combine a b fun _ p q => p.trans q

theorem Agree.flip (a : Agree x y) (b : Opposite y z) : Opposite x z :=
  combine a b fun _ p q => p.trans q

theorem Opposite.cancel (a : Opposite x y) (b : Opposite z y) : Agree x z :=
  combine a b fun _ p q => p.trans q.symm

theorem Opposite.not_agree (a : Opposite x y) (b : Agree x y) : False := by
  obtain ⟨k, h⟩ := b.symm.flip a
  have bad := h (k+1) (Nat.lt_succ_self _)
  have no : ¬ bit y (k+1) := fun yes => bad.mp yes yes
  exact no (bad.mpr no)

theorem Related.refl (x : Play) : Related x x := .inl (Agree.refl x)

theorem Related.symm (a : Related x y) : Related y x :=
  a.elim (fun h => .inl h.symm) (fun h => .inr h.symm)

theorem Related.trans (a : Related x y) (b : Related y z) : Related x z := by
  rcases a with h | h <;> rcases b with k | k
  · exact .inl (h.trans k)
  · exact .inr (h.flip k)
  · exact .inr (k.symm.flip h.symm).symm
  · exact .inl (h.cancel k.symm)

def Represents (T : Payoff) : Prop := ∀ x, HasUnique fun y => Related x y ∧ T y

def wins (T : Payoff) (x : Play) : Prop := ∃ y, T y ∧ Agree x y

variable {T : Payoff}

/-- A merge switches sides in the same class. Uniqueness gives exclusion
of two wins, and existence gives coverage by the two possible winners. -/
theorem switches (rep : Represents T) (k : Nat) (x : Play) :
    wins T x ↔ ¬ wins T (merge k x) := by
  have flip : Opposite (merge k x) x := bit_merge k x
  constructor
  · rintro ⟨y, ty, a⟩ ⟨z, tz, b⟩
    have opp := (b.symm.flip flip).symm
    have eq : y = z := (rep x).unique ⟨.inl a, ty⟩ ⟨.inr opp, tz⟩
    exact opp.not_agree (eq ▸ a)
  · intro no
    obtain ⟨y, h, ty⟩ := (rep x).exists_witness
    exact ⟨y, ty, h.elim id fun b => False.elim (no ⟨y, ty, flip.cancel b.symm⟩)⟩

theorem undetermined (rep : Represents T) : ¬ Determined (wins T) := by
  rintro (⟨σ, h⟩ | ⟨σ, h⟩)
  · obtain ⟨x, a, b⟩ := twin .first σ 1 (by decide)
    exact (switches rep 1 x).mp (h x a) (h _ b)
  · obtain ⟨x, a, b⟩ := twin .second σ 0 (by decide)
    exact h x a ((switches rep 0 x).mpr (h _ b))

end Tsumugi.SetTheory.PartitionGame
