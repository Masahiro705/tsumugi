import Tsumugi.Logic.UniqueChoice

/-!
# Operations with a domain

Keep the argument before its domain proof. There is no default value or
global decidability requirement. A graph is useful even when membership
in the domain is undecidable. A caller with a decision can ask for an Option.
-/

namespace Tsumugi

universe u v w

structure PartialMap (α : Type u) (β : Type v) where
  Defined : α → Prop
  eval : (x : α) → Defined x → β

namespace PartialMap

variable {α : Type u} {β : Type v} {γ : Type w} (f : PartialMap α β)

/-- Graph membership certifies that the input was in the domain. -/
def Graph (x : α) (y : β) : Prop := ∃ h : f.Defined x, f.eval x h = y

theorem graph_eval (x : α) (h : f.Defined x) : f.Graph x (f.eval x h) :=
  ⟨h, rfl⟩

theorem graph_unique {x : α} {y z : β} (hy : f.Graph x y) (hz : f.Graph x z) : y = z := by
  obtain ⟨_, rfl⟩ := hy
  obtain ⟨_, rfl⟩ := hz
  rfl

theorem defined_iff (x : α) : f.Defined x ↔ HasUnique (f.Graph x) :=
  ⟨fun h => ⟨⟨_, f.graph_eval x h⟩, fun ha hb => f.graph_unique ha hb⟩,
   fun h => h.exists_witness.elim fun _ hx => hx.elim fun p _ => p⟩

/-- Compose only where both operations are defined. -/
def comp (g : PartialMap β γ) (f : PartialMap α β) : PartialMap α γ where
  Defined x := ∃ h : f.Defined x, g.Defined (f.eval x h)
  eval x h :=
    let hx := h.elim (fun p _ => p)
    g.eval (f.eval x hx) (h.elim fun _ hp => hp)

theorem graph_comp (g : PartialMap β γ) (x : α) (z : γ) :
    (g.comp f).Graph x z ↔ ∃ y, f.Graph x y ∧ g.Graph y z := by
  constructor
  · rintro ⟨⟨h, k⟩, rfl⟩
    exact ⟨_, f.graph_eval x h, g.graph_eval _ k⟩
  · rintro ⟨y, ⟨h, rfl⟩, k, rfl⟩
    exact ⟨⟨h, k⟩, rfl⟩

/-- Decide the domain at this one input only. -/
def value? (x : α) [Decidable (f.Defined x)] : Option β :=
  if h : f.Defined x then some (f.eval x h) else none

theorem value?_eq_some_iff (x : α) [d : Decidable (f.Defined x)] (y : β) :
    f.value? x = some y ↔ f.Graph x y := by
  cases d with
  | isTrue h =>
    exact ⟨fun e => ⟨h, Option.some.inj e⟩, fun ⟨_, e⟩ => congrArg some e⟩
  | isFalse h =>
    exact ⟨fun e => (nomatch e), fun ⟨p, _⟩ => False.elim (h p)⟩

theorem value?_eq_none_iff (x : α) [d : Decidable (f.Defined x)] :
    f.value? x = none ↔ ¬ f.Defined x := by
  cases d with
  | isTrue h => exact ⟨fun e => (nomatch e), fun nh => False.elim (nh h)⟩
  | isFalse h => exact ⟨fun _ => h, fun _ => rfl⟩

/-- A relation yields a value exactly on its unique-existence domain.
Outside this domain the relation may have no solutions or several. -/
def ofUnique (R : α → β → Prop) (uc : UniqueChoice.{v}) : PartialMap α β where
  Defined x := HasUnique (R x)
  eval _ h := uc.choose h

theorem graph_ofUnique (R : α → β → Prop) (uc : UniqueChoice.{v}) (x : α) (y : β) :
    (ofUnique R uc).Graph x y ↔ HasUnique (R x) ∧ R x y := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, uc.choose_spec h⟩
  · rintro ⟨h, hy⟩
    exact ⟨h, uc.choose_eq h hy⟩

end PartialMap
end Tsumugi
