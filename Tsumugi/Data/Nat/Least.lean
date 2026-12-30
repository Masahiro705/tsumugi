import Tsumugi.Logic.ExcludedMiddle
import Tsumugi.Order.WellFounded

/-!
# Least witnesses on the natural numbers

This is a first client of propositional well-founded induction.
Existence of a minimum uses case splits in `Prop`. To return the number
itself, `UniqueChoice` suffices, since a minimum is unique.
-/

namespace Tsumugi

/-- The witness belongs to the predicate and precedes every other witness. -/
def IsLeastNat (P : Nat → Prop) (m : Nat) : Prop := P m ∧ ∀ n, P n → m ≤ n

theorem EM.hasLeastNat (em : EM) {P : Nat → Prop} (h : ∃ n, P n) :
    HasUnique (IsLeastNat P) := by
  refine ⟨?_, fun {_ _} a b => Nat.le_antisymm (a.2 _ b.1) (b.2 _ a.1)⟩
  obtain ⟨n, hn⟩ := h
  revert hn
  refine WellFounded.inductionProp Nat.lt_wfRel.wf
    (motive := fun i => P i → ∃ m, IsLeastNat P m) n ?_
  intro i ih hi
  cases em (∃ j, j < i ∧ P j) with
  | inl smaller =>
    obtain ⟨j, hj, hp⟩ := smaller
    exact ih j hj hp
  | inr none =>
    exact ⟨i, hi, fun j hj => Nat.not_lt.mp (fun lt => none ⟨j, lt, hj⟩)⟩

/-- An explicit least witness. This definition is parameterized by the two
operations. It makes no claim of executable search for an arbitrary predicate. -/
def UniqueChoice.leastNat (uc : UniqueChoice.{0}) (em : EM) {P : Nat → Prop}
    (h : ∃ n, P n) : {m // IsLeastNat P m} :=
  uc.witness (em.hasLeastNat h)

end Tsumugi

namespace Tsumugi

/-- Existence alone, even with a guaranteed witness at 1, already suffices. -/
theorem leastNat_iff_em :
    (∀ P : Nat → Prop, (∃ n, P n) → ∃ m, IsLeastNat P m) ↔ EM := by
  constructor
  · intro h P
    obtain ⟨m, hm, least⟩ := h (fun n => n = 1 ∨ P) ⟨1, .inl rfl⟩
    rcases hm with rfl | hp
    · exact .inr fun hp => Nat.not_succ_le_zero 0 (least 0 (.inr hp))
    · exact .inl hp
  · exact fun em _ h => (em.hasLeastNat h).exists_witness

end Tsumugi
