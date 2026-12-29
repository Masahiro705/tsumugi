import Tsumugi.SetTheory.ZF
import Tsumugi.SetTheory.Constructible

/-!
# Definable subsets of a represented domain

Suppose a set `s` belongs to a transitive ZF model. Relativize the formula
to the members of `s` before using separation in the model. Quantifiers in
the original definition can be unbounded, even though the formula passed
to separation is bounded (`Formula.bounded_over`).

This produces each subset individually. Collecting them all in a single
object representing the next level is a separate question.
-/

namespace Tsumugi.SetTheory

universe u
variable {U : Type u} {E : MembershipRel U} {M : Class U} {s : U}

/-- Every definition over the members of `s`, with parameters from `s`,
gives a set in the model. The set `s` need not be transitive. -/
theorem ZF.definableSubset (zf : ZF E M) (tr : Transitive E M) (hs : M s)
    {n : Nat} (φ : Formula (n+1)) {ρ : Fin n → U} (hρ : InClass (fun z => E z s) ρ) :
    ∃ b, M b ∧ Constructible.Def E (fun z => E z s) b ∧
      ∀ x, E x b ↔ E x s ∧ φ.Realize E (fun z => E z s) (extend x ρ) := by
  have params : InClass M ρ := fun i => tr (hρ i) hs
  obtain ⟨b, hb, h⟩ := zf.separate tr φ.over (params.extend hs) hs
  have spec (x : U) : E x b ↔ E x s ∧ φ.Realize E (fun z => E z s) (extend x ρ) :=
    (h x).trans (and_congr Iff.rfl (φ.realize_over tr hs ρ x))
  exact ⟨b, hb, ⟨n, φ, ρ, hρ, spec⟩, spec⟩

/-- Ambient extensionality identifies a candidate outside the model with
the internal representative of the same definition. Extensionality inside
`M` alone would only apply after membership in `M` had been established. -/
theorem Constructible.def_subset (zf : ZF E M) (tr : Transitive E M)
    (ext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y) (hs : M s) :
    Included (Constructible.Def E (fun z => E z s)) M := by
  rintro a ⟨_, φ, _, hρ, ha⟩
  obtain ⟨b, hb, _, spec⟩ := zf.definableSubset tr hs φ hρ
  have eq := ext b a (fun x => (spec x).trans (ha x).symm)
  exact eq ▸ hb

end Tsumugi.SetTheory
