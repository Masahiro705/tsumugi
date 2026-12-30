import Tsumugi.SetTheory.Basic
import Tsumugi.Logic.UniqueChoice

/-!
# Individual set-theoretic principles

Quantifiers are guarded even at bounded formulas. The schemas accept codes
and internal parameters. Neither an arbitrary Lean predicate nor a global
classical principle is part of their syntax.
-/

namespace Tsumugi.SetTheory

universe u
variable {U : Type u} (E : MembershipRel U) (M : Class U)

def SubsetIn (x a : U) : Prop := ∀ z, M z → E z x → E z a

def IsPower (a p : U) : Prop :=
  M p ∧ ∀ x, M x → (E x p ↔ SubsetIn E M x a)

def InductiveSet (a : U) : Prop :=
  (∃ o, M o ∧ E o a ∧ ∀ z, M z → ¬ E z o) ∧
  ∀ x, M x → E x a → ∃ y, M y ∧ E y a ∧ ∀ z, M z → (E z y ↔ E z x ∨ z = x)

def Separation : Prop :=
  ∀ {n : Nat} (φ : Formula (n+1)) (ρ : Fin n → U), InClass M ρ →
    ∀ a, M a → ∃ b, M b ∧ ∀ x, M x →
      (E x b ↔ E x a ∧ φ.Realize E M (extend x ρ))

/-- Bound variables are ordered as output, input, parameters. The graph
need only be total and functional on the set being mapped. -/
def Replacement : Prop :=
  ∀ {n : Nat} (φ : Formula (n+2)) (ρ : Fin n → U), InClass M ρ →
    ∀ a, M a →
      (∀ x, M x → E x a →
        HasUnique fun y => M y ∧ φ.Realize E M (extend y (extend x ρ))) →
      ∃ b, M b ∧ ∀ y, M y →
        (E y b ↔ ∃ x, M x ∧ E x a ∧ φ.Realize E M (extend y (extend x ρ)))

/-- Excluded middle restricted to first-order statements with internal parameters. -/
def FormulaEM (E : MembershipRel U) (M : Class U) : Prop :=
  ∀ {n : Nat} (φ : Formula n) (ρ : Fin n → U), InClass M ρ →
    φ.Realize E M ρ ∨ ¬ φ.Realize E M ρ

def BoundedFormulaEM : Prop :=
  ∀ {n : Nat} (φ : Formula n), φ.Bounded → ∀ (ρ : Fin n → U), InClass M ρ →
    φ.Realize E M ρ ∨ ¬ φ.Realize E M ρ

def BoundedSeparation : Prop :=
  ∀ {n : Nat} (φ : Formula (n+1)), φ.Bounded → ∀ (ρ : Fin n → U), InClass M ρ →
    ∀ a, M a → ∃ b, M b ∧ ∀ x, M x →
      (E x b ↔ E x a ∧ φ.Realize E M (extend x ρ))

def EmptySetExists : Prop := ∃ o, M o ∧ ∀ x, M x → ¬ E x o

def Pairing : Prop :=
  ∀ x, M x → ∀ y, M y → ∃ a, M a ∧ ∀ z, M z → (E z a ↔ z = x ∨ z = y)

/-- Every represented inhabited set has a membership-minimal element. -/
def Foundation : Prop :=
  ∀ a, M a → (∃ x, M x ∧ E x a) →
    ∃ x, M x ∧ E x a ∧ ∀ y, M y → E y a → ¬ E y x

/-- Induction for internal formulas with parameters. No external accessibility
proof and no minimal-element selection are part of this schema. -/
def SetInduction : Prop :=
  ∀ {n : Nat} (φ : Formula (n+1)) (ρ : Fin n → U), InClass M ρ →
    (∀ x, M x → (∀ y, M y → E y x → φ.Realize E M (extend y ρ)) →
      φ.Realize E M (extend x ρ)) → ∀ x, M x → φ.Realize E M (extend x ρ)

/-- An external principle. Kept out of all model structures. -/
def ExternalSeparation : Prop :=
  ∀ P : U → Prop, ∀ a, M a → ∃ b, M b ∧ ∀ x, M x → (E x b ↔ E x a ∧ P x)

def TruthRepresentation : Prop :=
  ∀ P : Prop, ∃ x y, M x ∧ M y ∧ (E x y ↔ P)

variable {E M}

theorem FormulaEM.bounded (h : FormulaEM E M) : BoundedFormulaEM E M :=
  fun φ _ ρ env => h φ ρ env

theorem Separation.bounded (h : Separation E M) : BoundedSeparation E M :=
  fun φ _ ρ env => h φ ρ env

end Tsumugi.SetTheory
