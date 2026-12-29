/-!
# Unique choice

A proof of `Nonempty α` lives in `Prop`. The extra operation supplied by
`UniqueChoice` returns data, and may only be used after proving uniqueness.
-/

namespace Tsumugi

universe u v

/-- Existence and uniqueness in `Prop`, with no chosen element in the data. -/
structure HasUnique {α : Sort u} (P : α → Prop) : Prop where
  exists_witness : ∃ x, P x
  unique : ∀ {x y}, P x → P y → x = y

/-- Select from any inhabited subsingleton at a fixed universe level. -/
structure UniqueChoice where
  select : {α : Type u} → Subsingleton α → Nonempty α → α

namespace UniqueChoice

variable (uc : UniqueChoice.{u}) {α : Type u} {P : α → Prop}

/-- Apply unique choice to the subtype of witnesses, keeping the certificate. -/
def witness (h : HasUnique P) : {x // P x} :=
  uc.select
    ⟨fun a b => Subtype.ext (h.unique a.property b.property)⟩
    (h.exists_witness.elim fun x hx => ⟨⟨x, hx⟩⟩)

/-- The unique value satisfying `P`. -/
def choose (h : HasUnique P) : α := (uc.witness h).val

theorem choose_spec (h : HasUnique P) : P (uc.choose h) :=
  (uc.witness h).property

theorem choose_eq (h : HasUnique P) {a : α} (ha : P a) : uc.choose h = a :=
  h.unique (uc.choose_spec h) ha

/-- Conversely, unique descriptions suffice to implement the selector. -/
def ofWitness (pick : ∀ {β : Type u} {Q : β → Prop}, HasUnique Q → {b // Q b}) :
    UniqueChoice.{u} where
  select := fun {_} sub ne =>
    (pick (Q := fun _ => True)
      ⟨ne.elim fun a => ⟨a, trivial⟩, fun {_ _} _ _ => sub.allEq _ _⟩).val

variable {ι : Sort v} {β : ι → Type u} {R : (i : ι) → β i → Prop}

/-- Assemble the pointwise descriptions into a dependent function. -/
def chooseFn (h : ∀ i, HasUnique (R i)) (i : ι) : β i :=
  uc.choose (h i)

theorem chooseFn_spec (h : ∀ i, HasUnique (R i)) (i : ι) :
    R i (uc.chooseFn h i) :=
  uc.choose_spec (h i)

end UniqueChoice
end Tsumugi
