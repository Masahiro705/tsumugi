import Tsumugi.SetTheory.RealCoding
import Tsumugi.SetTheory.Definability

/-!
# What internal determinacy says about externally described games

A payoff may be presented as a Lean predicate. A first-order definition
with internal parameters lets the model form a set by separation. When
the definition is evaluated outside the model, an additional comparison
of truth is needed. Here it comes from relativization or Δ₀ absoluteness.
-/

namespace Tsumugi.SetTheory.InternalAD

open Game

universe u
variable {U : Type u} {E : MembershipRel U} {M : Class U} {n : Nat}
  (c : BaireCode E) (ad : InternalAD E M c.real c.space)
  (zf : ZF E M) (tr : Transitive E M) (hR : M c.space)
  {W : Payoff} {ρ : Fin n → U}

include ad zf tr hR

/-- The definition is interpreted in the same domain that satisfies AD.
Only pointwise equivalence is required of the external presentation. -/
theorem determined_of_definition (φ : Formula (n+1)) (hρ : InClass M ρ)
    (spec : ∀ x, W x ↔ φ.Realize E M (extend (c.real x) ρ)) : Determined W := by
  obtain ⟨a, ha, h⟩ := zf.separate tr φ hρ hR
  have sub : Subset E a c.space := fun _ hx => ((h _).mp hx).1
  have eq (x : Play) : W x ↔ payoff E c.real a x :=
    (spec x).trans ⟨fun hx => (h _).mpr ⟨c.mem x, hx⟩, fun hx => ((h _).mp hx).2⟩
  have all := c.allReals tr hR
  rcases ad a ha sub with ⟨σ, _, win⟩ | ⟨σ, _, win⟩
  · exact .inl ⟨decodeStrategy σ, fun x hx => (eq x).mpr (win x (all x) hx)⟩
  · exact .inr ⟨decodeStrategy σ, fun x hx w => win x (all x) hx ((eq x).mp w)⟩

/-- A set in the model can bound all quantifiers. It need not be transitive.
The parameters and the real input may lie outside that bounding set. -/
theorem determined_over {s : U} (hs : M s) (φ : Formula (n+1)) (hρ : InClass M ρ)
    (spec : ∀ x, W x ↔ φ.Realize E (fun z => E z s) (extend (c.real x) ρ)) :
    Determined W :=
  ad.determined_of_definition c zf tr hR φ.over (hρ.extend hs) fun x =>
    (spec x).trans (φ.realize_over tr hs ρ _).symm

/-- A bounded definition in any larger domain with parameters in `M`
already suffices. Take `incl := included_universe M` for the ambient V. -/
theorem determined_bounded {N : Class U} (incl : Included M N)
    (φ : Formula (n+1)) (hb : φ.Bounded) (hρ : InClass M ρ)
    (spec : ∀ x, W x ↔ φ.Realize E N (extend (c.real x) ρ)) : Determined W :=
  ad.determined_of_definition c zf tr hR φ hρ fun x =>
    (spec x).trans (φ.absolute hb tr incl _ (hρ.extend (c.allReals tr hR x))).symm

/-- If an undetermined game has a Δ₀ definition in V, its defining
parameters cannot all belong to this inner domain. -/
theorem parameters_escape (bad : ¬ Determined W) (φ : Formula (n+1)) (hb : φ.Bounded)
    (spec : ∀ x, W x ↔ φ.Realize E (UniverseClass U) (extend (c.real x) ρ)) :
    ¬ InClass M ρ :=
  fun hρ => bad (ad.determined_bounded c zf tr hR (included_universe M) φ hb hρ spec)

end Tsumugi.SetTheory.InternalAD
