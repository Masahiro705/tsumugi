import Tsumugi.Compat
import TsumugiTactic.Audit

/-!
# Older clients, compiled against today's definitions

Keep the historical elimination forms in these examples. The modern
statements have separate tests, including over semirings.
-/

namespace TsumugiTest.Compatibility
open Tsumugi Tsumugi.Subspace Tsumugi.RCLike Tsumugi.SetTheory
universe u v w

section Linear
variable {K : Type u} {V : Type v} [CommRing K] [AddCommGroup V] [Module K V]

-- f4a63e43: the sequential test used to be the definition.
example (xs : List V) :
    Compat.LinearIndependent K xs = (bot K V).IndependentOver xs := rfl

example (x : V) (xs : List V) (h : LinearIndependent K (x :: xs)) :
    ∀ a : K, a • x ∈ bot K V → a = 0 := by
  have old := Compat.LinearIndependent.ofCurrent h
  exact old.1

example (xs ys : List V) (h : Compat.LinearIndependent K (xs ++ ys)) :
    LinearIndependent K xs :=
  Compat.LinearIndependent.toCurrent (independentOver_append.mp h).1

-- be3db8af: keep the three universe levels, instance order and EM slot.
example : ∀ {A : Type u} {X : Type v} {Y : Type w}
    [CommRing A] [AddCommGroup X] [AddCommGroup Y] [Module A X] [Module A Y]
    (f : LinearMap A X Y) [IsField A], EM → ∀ {n : Nat},
      (top A X).HasDimension n → (top A Y).HasDimension n →
      (Function.Injective f ↔ Function.Surjective f) :=
  @LinearMap.injective_iff_surjective_of_dimension_eq_withEM

example {W : Type w} [AddCommGroup W] [Module K W] [IsField K]
    (f : LinearMap K V W) (em : EM) {n : Nat}
    (hv : (top K V).HasDimension n) (hw : (top K W).HasDimension n) :
    Function.Injective f ↔ Function.Surjective f :=
  f.injective_iff_surjective_of_dimension_eq_withEM (em := em) hv hw

end Linear

section Scalars
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] {s : ScalarMap R K}

-- 742fa1bf: both old constructors still elaborate with a current target.
example (hr : IsReal s) : IsRCLike s := .inl hr
example (i : K) (hi : IsComplex s i) : IsRCLike s := .inr ⟨i, hi⟩
example : Compat.IsRCLike s = (IsReal s ∨ ∃ i, IsComplex s i) := rfl

example (h : IsRCLike s) : Function.Injective s := by
  rcases Compat.IsRCLike.ofCurrent h with hr | ⟨_, hc⟩
  · exact hr.injective
  · exact hc.injective

example (h : IsRCLike s) : Function.Injective s :=
  h.elim (fun hr => hr.injective) (fun ⟨_, hc⟩ => hc.injective)

end Scalars

section Models
variable {U : Type u} {E : MembershipRel U} {M : Class U}

-- 982f8c84: historical literals, constructor order and pattern matching.
example (z : ZF E M) : Compat.ZF E M where
  logic := z.logic
  ext := z.ext
  empty := z.empty
  pair := z.pair
  union := z.union
  power := z.power
  infinity := z.infinity
  foundation := z.foundation
  separation := z.separation
  replacement := z.replacement

-- Build and deconstruct independently so a simultaneous field reordering
-- cannot make both sides of a round-trip test pass.
example (z : ZF E M) : Compat.ZF E M :=
  Compat.ZF.mk z.logic z.ext z.empty z.pair z.union z.power z.infinity
    z.foundation z.separation z.replacement

example (z : ZF E M) : ZF E M := by
  obtain ⟨logic, ext, empty, pair, union, power, infinity, reg, sep, repl⟩ :=
    Compat.ZF.ofCurrent z
  have old : Compat.ZF E M :=
    { logic, ext, empty, pair, union, power, infinity, foundation := reg,
      separation := sep, replacement := repl }
  exact old.toCurrent

example (z : Compat.ZF E M) {n : Nat} (φ : Formula n) (ρ : Fin n → U) (h : InClass M ρ) :
    φ.Realize E M ρ ∨ ¬ φ.Realize E M ρ :=
  z.logic φ ρ h

end Models

#tsumugi_check Compat.LinearIndependent.iff_current []
#tsumugi_check Compat.IsRCLike.iff_current []
#tsumugi_check IsRCLike.inl []
#tsumugi_check IsRCLike.inr []
#tsumugi_check IsRCLike.elim []
#tsumugi_check Compat.ZF.iff_current []
#tsumugi_check LinearMap.injective_iff_surjective_of_dimension_eq_withEM [propext, Quot.sound]
#tsumugi_inputs LinearMap.injective_iff_surjective_of_dimension_eq_withEM [EM]
#tsumugi_inputs LinearMap.injective_iff_surjective_of_dimension_eq []

end TsumugiTest.Compatibility
