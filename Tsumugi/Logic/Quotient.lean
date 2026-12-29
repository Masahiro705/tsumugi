import Tsumugi.Logic.UniqueChoice

/-!
# Extensionality and truncation

Taking a quotient needs no simultaneous choice of representatives.
`Squash α` retains at most one element, and still lives in `Type`.
-/

namespace Tsumugi

universe u v

/-- Derive function extensionality by descending evaluation through a quotient. -/
theorem funextOfQuot {X : Sort u} {Y : X → Sort v} {f g : ∀ x, Y x}
    (h : ∀ x, f x = g x) : f = g := by
  let r (a b : ∀ x, Y x) := ∀ x, a x = b x
  let read (q : Quot r) (x : X) := Quot.lift (fun a => a x) (fun _ _ e => e x) q
  exact congrArg read (Quot.sound (r := r) h)

/-- Extensional equality of subsets represented as predicates. -/
theorem predicateExt {X : Sort u} {P Q : X → Prop} (h : ∀ x, P x ↔ Q x) : P = Q :=
  funextOfQuot fun x => propext (h x)

/-- The quotient identifying every pair of elements. -/
def Squash (α : Type u) := Quot (fun _ _ : α => True)

namespace Squash

variable {α : Type u} {β : Type v}

/-- Insert a value without retaining a usable representative. -/
def mk (a : α) : Squash α := Quot.mk _ a

instance : Subsingleton (Squash α) where
  allEq a b := Quot.inductionOn a fun _ => Quot.inductionOn b fun _ => Quot.sound trivial

/-- Every map into a subsingleton descends without a selector. -/
def lift [Subsingleton β] (f : α → β) : Squash α → β :=
  Quot.lift f (fun _ _ _ => Subsingleton.elim _ _)

theorem lift_mk [Subsingleton β] (f : α → β) (a : α) : lift f (mk a) = f a := rfl

/-- Pass back to a mere existence assertion. -/
theorem nonempty (a : Squash α) : Nonempty α :=
  Quot.inductionOn a (fun x => ⟨x⟩)

end Squash

/-- Package a mere existence proof as a truncated value. -/
def UniqueChoice.squash (uc : UniqueChoice.{u}) {α : Type u} (h : Nonempty α) : Squash α :=
  uc.select inferInstance (h.elim fun a => ⟨Squash.mk a⟩)

/-- Conversely, when the source has at most one element, the identity descends. -/
def UniqueChoice.ofSquash (s : ∀ {α : Type u}, Nonempty α → Squash α) :
    UniqueChoice.{u} where
  select := fun sub h => @Squash.lift _ _ sub id (s h)

end Tsumugi
