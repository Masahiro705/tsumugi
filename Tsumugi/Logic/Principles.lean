/-!
# Logical assumptions

These propositions name different requests a theorem can make. None is asserted
globally. The order of the two levels in `AC` is index universe, then fiber universe.
`Nonempty` hides the chosen function in `Prop`, as does the existential in `DC`.
-/

namespace Tsumugi

universe u v

/-- Propositional excluded middle. No decision procedure is supplied. -/
def EM : Prop := ∀ P : Prop, P ∨ ¬ P

/-- Weak excluded middle, with both alternatives negative. -/
def WEM : Prop := ∀ P : Prop, ¬ P ∨ ¬ ¬ P

/-- Limited principle of omniscience for binary sequences. -/
def LPO : Prop := ∀ b : Nat → Bool, (∃ n, b n = true) ∨ ∀ n, b n = false

/-- Choice for families of types, with the conclusion in `Prop`. -/
def AC : Prop :=
  ∀ (I : Type u) (X : I → Type v), (∀ i, Nonempty (X i)) → Nonempty (∀ i, X i)

/-- Countable choice for arbitrary types in one universe. -/
def CountableChoice : Prop :=
  ∀ X : Nat → Type u, (∀ n, Nonempty (X n)) → Nonempty (∀ n, X n)

/-- Dependent choice with a prescribed initial point. -/
def DC : Prop :=
  ∀ (X : Type u) (R : X → X → Prop), (∀ x, ∃ y, R x y) →
    ∀ a : X, ∃ f : Nat → X, f 0 = a ∧ ∀ n, R (f n) (f (n+1))

/-- A data-valued selector, unlike the propositions above. -/
structure Selector where
  select : {α : Type u} → Nonempty α → α

end Tsumugi
