import Tsumugi.SetTheory.Formula

/-!
# One membership relation, several domains

An object of `U` represents a set of the ambient structure. A subclass
of that structure need not itself be represented by an object. Use the
unrestricted predicates below on transitive domains, where all members
of a given object are available.
-/

namespace Tsumugi.SetTheory

universe u

variable {U : Type u}

def UniverseClass (U : Type u) : Class U := fun _ => True

theorem included_universe (M : Class U) : Included M (UniverseClass U) :=
  fun _ _ => trivial

theorem transitive_universe (E : MembershipRel U) : Transitive E (UniverseClass U) :=
  fun _ _ _ _ => trivial

def Subset (E : MembershipRel U) (x y : U) : Prop := ∀ ⦃z⦄, E z x → E z y

def IsTransitiveSet (E : MembershipRel U) (a : U) : Prop :=
  ∀ ⦃x y⦄, E x y → E y a → E x a

/-- Von Neumann ordinals in a well-founded extensional universe. -/
def IsOrdinal (E : MembershipRel U) (a : U) : Prop :=
  IsTransitiveSet E a ∧ ∀ ⦃x⦄, E x a → IsTransitiveSet E x

theorem IsOrdinal.mem {E : MembershipRel U} {a x : U} (ha : IsOrdinal E a)
    (hx : E x a) : IsOrdinal E x :=
  ⟨ha.2 hx, fun _ hy => ha.2 (ha.1 hy hx)⟩

end Tsumugi.SetTheory
