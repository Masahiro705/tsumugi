import Tsumugi.Data.PartialMap

/-!
# Definite descriptions in a single codomain

An operation returning a real value should not require the ability to
select a witness in *every* inhabited subsingleton in a universe.
-/

namespace Tsumugi
universe u v

structure UniqueDescription (β : Type v) where
  witness : ∀ {P : β → Prop}, HasUnique P → {b // P b}

variable {α : Type u} {β : Type v}

def UniqueChoice.description (uc : UniqueChoice.{v}) (β : Type v) : UniqueDescription β :=
  ⟨fun h => uc.witness h⟩

namespace UniqueDescription

variable (D : UniqueDescription β) {P : β → Prop}

def choose (h : HasUnique P) : β := (D.witness h).val

theorem choose_spec (h : HasUnique P) : P (D.choose h) := (D.witness h).property

theorem choose_eq (h : HasUnique P) {b : β} (hb : P b) : D.choose h = b :=
  h.unique (D.choose_spec h) hb

def partialMap (R : α → β → Prop) : PartialMap α β where
  Defined a := HasUnique (R a)
  eval _ h := D.choose h

theorem graph (R : α → β → Prop) (a : α) (b : β) :
    (D.partialMap R).Graph a b ↔ HasUnique (R a) ∧ R a b := by
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h,D.choose_spec h⟩
  · rintro ⟨h,k⟩
    exact ⟨h,D.choose_eq h k⟩

theorem independent (E : UniqueDescription β) (h : HasUnique P) : D.choose h = E.choose h :=
  D.choose_eq h (E.choose_spec h)

end UniqueDescription

theorem HasUnique.image {P : α → Prop} (h : HasUnique P) (f : α → β) :
    HasUnique (fun b => ∃ a, P a ∧ f a = b) := by
  constructor
  · obtain ⟨a,ha⟩ := h.exists_witness
    exact ⟨_,a,ha,rfl⟩
  · rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    exact congrArg f (h.unique ha hb)

end Tsumugi
