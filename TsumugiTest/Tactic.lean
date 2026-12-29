import Tsumugi.Tactic

/-!
# Audited tactic clients

No classical adapter is imported. Named positive examples have exact budgets.
A separate module holds intentional classical counterexamples.
-/

namespace TsumugiTest.Tactic
open Tsumugi

universe u v

theorem splitLocal (P : Prop) [Decidable P] : P ∨ ¬ P := by
  ts_cases hp : P
  · exact .inl hp
  · exact .inr hp

theorem splitEM (em : EM) (P : Prop) : P ∨ ¬ P := by
  fail_if_success ts_cases hp : P
  ts_cases hp : P using em
  · exact .inl hp
  · exact .inr hp

theorem contraLocal (P : Prop) [Decidable P] (h : ¬ ¬ P) : P := by
  ts_contra hn
  exact h hn

theorem contraEM (em : EM) (P : Prop) (h : ¬ ¬ P) : P := by
  fail_if_success ts_contra hn
  ts_contra hn using em
  exact h hn

theorem borrow (em : EM) (P : Prop) : ¬ ¬ P ↔ P := by
  ts_with_decidable P using em
  ts_guard! (exact Decidable.not_not)

def single (uc : UniqueChoice.{u}) {X : Type u} {R : X → Prop} (h : HasUnique R) :
    {x // R x} := by
  ts_unique x hx from h using uc
  exact ⟨x, hx⟩

def family (uc : UniqueChoice.{v}) {I : Type u} {X : I → Type v}
    {R : (i : I) → X i → Prop} (h : ∀ i, HasUnique (R i)) :
    {f : (i : I) → X i // ∀ i, R i (f i)} := by
  ts_unique_fn f hf from h using uc
  exact ⟨f, hf⟩

theorem mereExists {X : Type u} {R S : X → Prop} (h : ∃ x, R x)
    (k : ∀ x, R x → S x) : ∃ x, S x := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, k x hx⟩

theorem fallback (P : Prop) [Decidable P] : P ∨ ¬ P := by
  fail_if_success ts_guard (left)
  fail_if_success ts_guard (exact Classical.em P)
  first
  | ts_guard (exact Classical.em P)
  | ts_guard! (exact Decidable.em P)

theorem fallbackHint (P : Prop) [Decidable P] : ¬ ¬ P ↔ P := by
  ts_auto [Classical.not_not]

theorem twoGoals (P : Prop) [Decidable P] : (P ∨ ¬ P) ∧ (¬ ¬ P ↔ P) := by
  constructor
  ts_auto
  ts_auto

theorem rearrange (P Q : Prop) : (P ∧ Q) → Q ∧ P := by ts_auto

theorem chained {X : Sort u} (a b c d : X) (_ab : a = b) (_cb : c = b) (_cd : c = d) :
    d = a := by
  fail_if_success ts_guard (grind)
  ts_auto

theorem iffChain (P Q R : Prop) (_h : P ↔ Q) (_k : R ↔ Q) : R ↔ P := by ts_chain
theorem natChain (a b c : Nat) (_h : a ≤ b) (_k : b ≤ c) : a ≤ c := by ts_chain
theorem intChain (a b c : Int) (_h : a < b) (_k : b < c) : a < c := by ts_chain

theorem subZero (a b : Nat) : a - b = 0 ↔ a ≤ b := by
  fail_if_success ts_guard (omega)
  ts_auto [Nat.sub_eq_zero_iff_le]

theorem propExt {P Q : Prop} (h : P ↔ Q) : P = Q := by
  fail_if_success ts_guard! (exact propext h)
  ts_guard (exact propext h)

theorem functionExt {X Y : Type} (f g : X → Y) (h : ∀ x, f x = g x) : f = g := by
  fail_if_success ts_guard! (exact funext h)
  ts_guard (exact funext h)

-- No local decision has been installed for P.
example (P : Prop) (em : EM) : ¬ ¬ P ↔ P := by
  fail_if_success ts_auto
  ts_with_decidable P using em
  ts_auto

example (P : Prop) (em : EM) : P ∨ ¬ P := by
  classical
  fail_if_success ts_cases hp : P
  ts_guard! (exact em P)

example (P : Prop) (em : EM) (h : ¬ ¬ P) : P := by
  classical
  fail_if_success ts_contra hn
  ts_contra hn using em
  exact h hn

example {X : Type u} {P : X → Prop} (_uc : UniqueChoice.{u}) (_h : ∃ x, P x) (a : X) : X := by
  fail_if_success ts_unique x hx from _h using _uc
  exact a

example (P : Prop) (em : EM) (uc : UniqueChoice.{0}) : Decidable P := by
  fail_if_success ts_with_decidable P using em
  exact em.decidable uc P

example (a b c d : Nat) (_ab : a = b) (_bc : b = c) (_ca : c = a) (h : False) : a = d := by
  fail_if_success ts_chain
  exact h.elim

example (a b c : Nat) (_ab : a ≤ b) (_bc : b ≤ c) (h : False) : c ≤ a := by
  fail_if_success ts_chain
  exact h.elim

section
-- Standard order rules must not prove facts about an unrelated local order.
local instance : LE Nat := ⟨fun _ _ => False⟩
example (a : Nat) (h : False) : a ≤ a := by
  fail_if_success ts_chain
  exact h.elim
end

example (n : Nat) : n ≤ n := by ts_chain
example (n : Nat) (h : False) : n < n := by
  fail_if_success ts_chain
  exact h.elim

#tsumugi_check EM.withDecidable []
#tsumugi_check splitLocal []
#tsumugi_check splitEM []
#tsumugi_check contraLocal []
#tsumugi_check contraEM []
#tsumugi_check borrow []
#tsumugi_check single []
#tsumugi_check family []
#tsumugi_check mereExists []
#tsumugi_check fallback []
#tsumugi_check fallbackHint []
#tsumugi_check twoGoals []
#tsumugi_check rearrange []
#tsumugi_check chained []
#tsumugi_check iffChain []
#tsumugi_check natChain []
#tsumugi_check intChain [propext]
#tsumugi_check subZero [propext]
#tsumugi_check propExt [propext]
#tsumugi_check functionExt [Quot.sound]

end TsumugiTest.Tactic
