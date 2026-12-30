import Tsumugi.Data.UniqueDescription
import Tsumugi.Analysis.Limit

/-!
# Differentiability as local factorization

Given a neighborhood of the proposed derivative, all sufficiently near
increments admit a slope *in that neighborhood*. A slope may depend on the
increment and the neighborhood. This pointwise formulation does not choose
a function of slopes, test equality with the base point, or divide by zero.

The definition allows approach within any set, including at a point outside
the set. The value at the base point is always part of the specification.
Uniqueness requires a supply of increments that can be cancelled.
-/

namespace Tsumugi
universe u

variable {R : Type u} [CommRing R] [Neighborhood R]
  {f g : R → R} {a b x : R} {s t : R → Prop}

/-- In every neighborhood of the derivative, a local factor of the increment.
Over fields with zero cases this is equivalent to the punctured quotient limit. -/
def HasDerivWithinAt (f : R → R) (a : R) (s : R → Prop) (x : R) : Prop :=
  ∀ ⦃p : R → Prop⦄, (nhds a).eventually p →
    ((nhds x).within s).eventually fun y =>
      ∃ m, p m ∧ f y = f x + (y + -x) * m

/-- Two-sided (or, over the complex numbers, all-directional) derivative. -/
abbrev HasDerivAt (f : R → R) (a x : R) : Prop :=
  HasDerivWithinAt f a (fun _ => True) x

/-- A continuous Carathéodory factor suffices. Only eventual equality is needed. -/
theorem HasDerivWithinAt.of_factor {m : R → R}
    (hm : Tendsto m ((nhds x).within s) (nhds a))
    (he : ((nhds x).within s).eventually fun y => f y = f x + (y + -x) * m y) :
    HasDerivWithinAt f a s x := by
  intro p hp
  exact Filter.mono _ (fun y h => ⟨m y, h.1, h.2⟩) (Filter.inter _ (hm hp) he)

theorem HasDerivWithinAt.mono (hf : HasDerivWithinAt f a s x)
    (h : ∀ y, t y → s y) : HasDerivWithinAt f a t x := by
  intro p hp
  exact (nhds x).mono (fun y k hy => k (h y hy)) (hf hp)

theorem HasDerivAt.within (hf : HasDerivAt f a x) (s : R → Prop) :
    HasDerivWithinAt f a s x :=
  hf.mono (fun _ _ => trivial)

/-- Agreement on the approach set near the base point, and at the point itself.
These are separate requirements when the point lies outside the set. -/
theorem HasDerivWithinAt.congr (hf : HasDerivWithinAt f a s x) (he : f x = g x)
    (h : ((nhds x).within s).eventually fun y => f y = g y) :
    HasDerivWithinAt g a s x := by
  intro p hp
  refine ((nhds x).within s).mono ?_ (((nhds x).within s).inter (hf hp) h)
  rintro y ⟨⟨m,hm,e⟩,ey⟩
  exact ⟨m,hm, by rw [← he, ← ey, e]⟩

theorem hasDerivWithinAt_const (c : R) (s : R → Prop) (x : R) :
    HasDerivWithinAt (fun _ => c) 0 s x := by
  intro p hp
  exact Filter.mono _ (fun y _ =>
    ⟨0, Neighborhood.pure hp, by rw [mul_zero, add_zero]⟩) (Filter.univ _)

theorem hasDerivAt_const (c x : R) : HasDerivAt (fun _ => c) 0 x :=
  hasDerivWithinAt_const c _ x

theorem hasDerivWithinAt_id (s : R → Prop) (x : R) :
    HasDerivWithinAt (fun y => y) 1 s x := by
  intro p hp
  exact Filter.mono _ (fun y _ =>
    ⟨1, Neighborhood.pure hp, by rw [mul_one, add_left_comm, add_neg_cancel, add_zero]⟩)
    (Filter.univ _)

theorem hasDerivAt_id (x : R) : HasDerivAt (fun y => y) 1 x :=
  hasDerivWithinAt_id _ x

/-- At a singleton, every proposed derivative satisfies the relation. -/
theorem hasDerivWithinAt_singleton (f : R → R) (a x : R) :
    HasDerivWithinAt f a (fun y => y = x) x := by
  intro p hp
  refine (nhds x).mono ?_ (nhds x).univ
  intro y _ e
  exact ⟨a, Neighborhood.pure hp, by rw [show y = x from e, add_neg_cancel, zero_mul, add_zero]⟩

/-- Every neighborhood contains an approach point with a cancellable
increment. This works even if arbitrary nonzero elements need not be units. -/
def RegularApproach (s : R → Prop) (x : R) : Prop :=
  ((nhds x).within (fun y => s y ∧ Function.Injective (fun z => (y + -x) * z))).NeBot

theorem RegularApproach.exists_mem (h : RegularApproach s x) {p : R → Prop}
    (hp : (nhds x).eventually p) :
    ∃ y, p y ∧ s y ∧ Function.Injective (fun z => (y + -x) * z) :=
  h ((nhds x).mono (fun _ k m => ⟨k,m⟩) hp)

theorem RegularApproach.mono (h : RegularApproach s x) (k : ∀ y, s y → t y) :
    RegularApproach t x := by
  intro p hp
  obtain ⟨y,e,hy,c⟩ := h.exists_mem (Filter.eventually_within.mp hp)
  exact ⟨y,e ⟨k y hy,c⟩⟩

theorem HasDerivWithinAt.unique [Separated R] (hf : HasDerivWithinAt f a s x)
    (hg : HasDerivWithinAt f b s x) (h : RegularApproach s x) : a = b := by
  apply Separated.neighborhoods_inter
  intro p q hp hq
  obtain ⟨y, ⟨f₁,f₂⟩, hy, hc⟩ := h.exists_mem ((nhds x).inter
    (Filter.eventually_within.mp (hf hp)) (Filter.eventually_within.mp (hg hq)))
  obtain ⟨u,hu,eu⟩ := f₁ hy
  obtain ⟨v,hv,ev⟩ := f₂ hy
  have e : u = v := hc (add_left_cancel (eu.symm.trans ev))
  exact ⟨u,hu,e.symm ▸ hv⟩

/-- In a field, ordinary accumulation is enough. -/
theorem regularApproach_of_accumulation [IsField R]
    (h : ((nhds x).within (fun y => s y ∧ y ≠ x)).NeBot) : RegularApproach s x := by
  intro p hp
  apply h
  refine (nhds x).mono ?_ hp
  intro y hy k
  exact hy ⟨k.1, fun _ _ e => mul_left_cancel₀ (fun z => k.2 ((add_neg_eq_zero_iff y x).mp z)) e⟩

theorem HasDerivWithinAt.hasUnique [Separated R] (hf : HasDerivWithinAt f a s x)
    (h : RegularApproach s x) : HasUnique (fun b => HasDerivWithinAt f b s x) :=
  ⟨⟨a,hf⟩, fun {_ _} u v => HasDerivWithinAt.unique u v h⟩

/-- Extract a derivative only on the unique-existence domain. -/
def derivWithin (f : R → R) (s : R → Prop) (uc : UniqueDescription R) : PartialMap R R :=
  uc.partialMap (fun x b => HasDerivWithinAt f b s x)

theorem derivWithin_graph (f : R → R) (s : R → Prop) (uc : UniqueDescription R) (x a : R) :
    (derivWithin f s uc).Graph x a ↔
      HasUnique (fun b => HasDerivWithinAt f b s x) ∧ HasDerivWithinAt f a s x :=
  uc.graph _ x a

theorem derivWithin_independent (D E : UniqueDescription R)
    (h : (derivWithin f s D).Defined x) :
    (derivWithin f s D).eval x h = (derivWithin f s E).eval x h :=
  D.independent E h

theorem derivWithin_graph_iff [Separated R] (uc : UniqueDescription R)
    (h : RegularApproach s x) :
    (derivWithin f s uc).Graph x a ↔ HasDerivWithinAt f a s x :=
  (derivWithin_graph f s uc x a).trans ⟨And.right, fun hf => ⟨hf.hasUnique h,hf⟩⟩

theorem derivWithin_singleton_undefined [NontrivialSemiring R] (f : R → R)
    (uc : UniqueDescription R) (x : R) : ¬ (derivWithin f (fun y => y = x) uc).Defined x :=
  fun h => zero_ne_one (HasUnique.unique h
    (hasDerivWithinAt_singleton f 0 x) (hasDerivWithinAt_singleton f 1 x))

end Tsumugi
