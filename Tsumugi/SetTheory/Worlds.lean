import Tsumugi.SetTheory.LReal
import Tsumugi.SetTheory.DefinableGames

/-!
# ZFC in V and ZF + AD in L(ℝ)

The hypotheses concern two domains of one membership structure. The
outer domain is all of `U`, the inner domain is computed from the set of
real codes. Nothing asserts the existence of such a structure.
-/

namespace Tsumugi.SetTheory

open Game

universe u
variable {U : Type u}

/-- The simultaneous assumptions. In particular, neither Lean's type-level
choice principle nor unrestricted determinacy is a field. -/
structure Worlds (E : MembershipRel U) (wf : _root_.WellFounded E) (c : BaireCode E) : Prop where
  outer : ZFC E (UniverseClass U)
  inner : ZF E (LReal E wf c)
  ad : InternalAD E (LReal E wf c) c.real c.space

namespace Worlds

variable {E : MembershipRel U} {wf : _root_.WellFounded E} {c : BaireCode E}

/-- Alternatively it suffices to supply inner Power Set and Replacement
alongside AD. The external case splits use explicit propositional EM. -/
theorem ofRemainder (em : EM) (v : ZFC E (UniverseClass U))
    (rest : Constructible.Remainder E wf c.space)
    (ad : InternalAD E (LReal E wf c) c.real c.space) : Worlds E wf c :=
  ⟨v, (Constructible.innerModel E wf c.space em v.toZF rest).zf, ad⟩

/-- A second construction uses external information about the hierarchy
to derive inner ZF, including Power Set and Replacement. -/
theorem ofReflection (em : EM) (v : ZFC E (UniverseClass U))
    (h : Constructible.Reflection E wf c.space)
    (ad : InternalAD E (LReal E wf c) c.real c.space) : Worlds E wf c :=
  ofRemainder em v (h.remainder em v.toZF) ad

/-- Fully relativized AD and the hierarchy assumptions suffice. All logic
used to construct the inner model comes from the outer first-order ZF. -/
theorem ofReflectionIn (v : ZFC E (UniverseClass U))
    (h : Constructible.Reflection E wf c.space)
    (ad : InternalADIn E (LReal E wf c) c.real c.space) : Worlds E wf c :=
  ⟨v, (h.innerModel v.toZF).zf, ad.toInternalAD⟩

/-- A uniform first-order definition of stage membership replaces the two
separate obligations of stage representation and power-set bounds. -/
theorem ofLevelDefinition (v : ZFC E (UniverseClass U))
    (d : Constructible.LevelDefinition E wf c.space)
    (reflect : Constructible.GraphReflection E wf c.space)
    (ad : InternalADIn E (LReal E wf c) c.real c.space) : Worlds E wf c :=
  ⟨v, (LReal.innerModel_of_definition wf c v.toZF d reflect).zf, ad.toInternalAD⟩

variable (w : Worlds E wf c)
include w

theorem model (em : EM) : InnerModel E (LReal E wf c) :=
  ⟨LReal.transitive wf c,
    Constructible.ordinals E wf c.space em w.outer.toZF.ext_universe w.outer.toZF.nextOrdinal,
    w.inner⟩

theorem adIn : InternalADIn E (LReal E wf c) c.real c.space :=
  (LReal.adIn_iff wf c).mpr w.ad

theorem detOn : DetOn (Payoffs E (LReal E wf c) c.real c.space) :=
  (LReal.ad_iff wf c).mp w.ad

theorem notAC : ¬ InternalAC E (LReal E wf c) :=
  LReal.not_ac wf c w.outer.toZF w.ad

/-- The game is witnessed by a set of V, even if V omits some external
Lean predicates on plays. -/
theorem missingPayoff :
    ∃ a, Subset E a c.space ∧ ¬ LReal E wf c a ∧ ¬ Determined (payoff E c.real a) := by
  obtain ⟨a, _, sub, bad⟩ :=
    c.undetermined_of_ac (transitive_universe E) trivial trivial w.outer.toZF w.outer.ac
  exact ⟨a, sub, w.ad.excludes (LReal.allReals wf c) sub bad, bad⟩

theorem notAD : ¬ InternalAD E (UniverseClass U) c.real c.space := by
  obtain ⟨_, sub, _, bad⟩ := w.missingPayoff
  exact fun ad => ad.excludes (fun _ => trivial) sub bad trivial

/-- Witness the difference on one and the same family of disjoint sets.
All its members and their individual elements are shared. -/
theorem sharedPartition_spec :
    ∃ f, (∀ a, E a f ↔ ∃ x, c.Fibre x a) ∧
      LReal E wf c f ∧ IsPartition E (LReal E wf c) f ∧
      IsPartition E (UniverseClass U) f ∧
      (∃ t, IsTransversal E (UniverseClass U) f t) ∧
      (∀ t, IsTransversal E (UniverseClass U) f t → ¬ LReal E wf c t) ∧
      ¬ ∃ t, IsTransversal E (LReal E wf c) f t := by
  obtain ⟨f, spec, mf, p, q, outside⟩ := LReal.obstruction_spec wf c w.outer.toZF w.ad
  refine ⟨f, spec, mf, q, p, w.outer.ac f trivial p, outside, ?_⟩
  rintro ⟨t, one⟩
  exact outside t (one.lift (LReal.transitive wf c) (included_universe _) mf) one.1

/-- Forget the description of the partition when only the gap is needed. -/
theorem sharedPartition :
    ∃ f, LReal E wf c f ∧ IsPartition E (LReal E wf c) f ∧
      IsPartition E (UniverseClass U) f ∧
      (∃ t, IsTransversal E (UniverseClass U) f t) ∧
      (∀ t, IsTransversal E (UniverseClass U) f t → ¬ LReal E wf c t) ∧
      ¬ ∃ t, IsTransversal E (LReal E wf c) f t := by
  obtain ⟨f, _, witness⟩ := w.sharedPartition_spec
  exact ⟨f, witness⟩

/-- The internal power set is the trace of the outer power set. The
strict difference has an explicit witness with no winning strategy. -/
theorem powerGap :
    ∃ p q, IsPower E (LReal E wf c) c.space p ∧ IsPower E (UniverseClass U) c.space q ∧
      (∀ a, E a p ↔ LReal E wf c a ∧ E a q) ∧
      ∃ a, E a q ∧ ¬ E a p ∧ ¬ Determined (payoff E c.real a) := by
  obtain ⟨p, hp⟩ := w.inner.power _ (LReal.space wf c)
  obtain ⟨q, hq⟩ := w.outer.power c.space trivial
  have tr := LReal.transitive wf c
  obtain ⟨a, sub, outside, bad⟩ := w.missingPayoff
  exact ⟨p, q, hp, hq, hp.trace hq tr (transitive_universe E) (included_universe _),
    a, (hq.mem_iff (transitive_universe E) a).mpr ⟨trivial, sub⟩,
    fun h => outside (tr h hp.1), bad⟩

/-- The outer power set of ℝ cannot itself be an inner object. -/
theorem outerPowerOutside {q : U} (hq : IsPower E (UniverseClass U) c.space q) :
    ¬ LReal E wf c q := by
  obtain ⟨a, sub, outside, _⟩ := w.missingPayoff
  have h := (hq.mem_iff (transitive_universe E) a).mpr ⟨trivial, sub⟩
  exact fun mq => outside (LReal.transitive wf c h mq)

end Worlds
end Tsumugi.SetTheory
