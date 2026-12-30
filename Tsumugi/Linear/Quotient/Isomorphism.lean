import Tsumugi.Linear.Quotient.Basic

/-!
# First isomorphism theorem

The map from the Bourne quotient V / ker f to range f is always onto.
It is injective exactly for k-normal maps. This condition is automatic
for an additive group as domain. An optional inverse uses a unique
selector on cosets, never a choice of representatives.
-/

namespace Tsumugi.LinearMap

universe u v w

variable {K : Type u} {V : Type v} {W : Type w}

section
variable [Semiring K] [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]
  (f : LinearMap K V W)

/-- Corestrict the codomain. -/
def toRange : LinearMap K V f.range.Space where
  toFun x := ⟨f x, ⟨x, rfl⟩⟩
  map_add x y := Subtype.ext (f.map_add x y)
  map_smul a x := Subtype.ext (f.map_smul a x)

theorem toRange_surjective : Function.Surjective f.toRange := by
  intro y
  obtain ⟨x, hx⟩ := y.property
  exact ⟨x, Subtype.ext hx⟩

theorem unique_preimage_of_bijective (hi : Function.Injective f)
    (hs : Function.Surjective f) (y : W) : HasUnique (fun x => f x = y) :=
  ⟨hs y, fun {_ _} h g => hi (h.trans g.symm)⟩

/-- Turning a bijective map into a reverse map requires extraction from Prop.
No equality test or selector of arbitrary preimages is used. -/
def inverseOfBijective (uc : UniqueChoice.{v}) (hi : Function.Injective f)
    (hs : Function.Surjective f) : LinearMap K W V where
  toFun y := uc.choose (f.unique_preimage_of_bijective hi hs y)
  map_add x y := by
    apply hi
    rw [f.map_add, uc.choose_spec (f.unique_preimage_of_bijective hi hs x),
      uc.choose_spec (f.unique_preimage_of_bijective hi hs y)]
    exact uc.choose_spec (f.unique_preimage_of_bijective hi hs (x + y))
  map_smul a x := by
    apply hi
    rw [f.map_smul, uc.choose_spec (f.unique_preimage_of_bijective hi hs x)]
    exact uc.choose_spec (f.unique_preimage_of_bijective hi hs (a • x))

theorem inverseOfBijective_apply (uc : UniqueChoice.{v}) (hi : Function.Injective f)
    (hs : Function.Surjective f) (x : V) :
    f.inverseOfBijective uc hi hs (f x) = x :=
  uc.choose_eq (f.unique_preimage_of_bijective hi hs (f x)) rfl

theorem apply_inverseOfBijective (uc : UniqueChoice.{v}) (hi : Function.Injective f)
    (hs : Function.Surjective f) (y : W) :
    f (f.inverseOfBijective uc hi hs y) = y :=
  uc.choose_spec (f.unique_preimage_of_bijective hi hs y)

/-- A k-normal map identifies two inputs only when kernel elements
can be added on the two sides to obtain an equality. -/
def IsKNormal : Prop :=
  ∀ ⦃x y⦄, f x = f y → ∃ s t, s ∈ f.ker ∧ t ∈ f.ker ∧ x+s = y+t

theorem isKNormal_of_injective (hi : Function.Injective f) : f.IsKNormal := by
  intro x y h
  exact ⟨0, 0, f.ker.zero_mem, f.ker.zero_mem, congrArg (· + 0) (hi h)⟩

theorem injective_iff_ker_eq_bot_of_kNormal (hn : f.IsKNormal) :
    Function.Injective f ↔ f.ker = Subspace.bot K V := by
  refine ⟨f.ker_eq_bot_of_injective, ?_⟩
  intro he x y h
  obtain ⟨s, t, hs, ht, e⟩ := hn h
  rw [he] at hs ht
  rwa [show s = 0 from hs, show t = 0 from ht, add_zero, add_zero] at e

/-- The canonical linear map [x] ↦ f x, with the codomain restricted to the image. -/
def firstIso : LinearMap K f.ker.Cosets f.range.Space :=
  f.ker.descend f.toRange (fun {_} h => Subtype.ext h)

theorem firstIso_coset (x : V) : f.firstIso (f.ker.coset x) = f.toRange x := rfl

theorem firstIso_factor :
    f.range.inclusion.comp (f.firstIso.comp f.ker.projection) = f := rfl

theorem firstIso_surjective : Function.Surjective f.firstIso := by
  intro y
  obtain ⟨x, hx⟩ := f.toRange_surjective y
  exact ⟨f.ker.coset x, hx⟩

theorem firstIso_injective_iff : Function.Injective f.firstIso ↔ f.IsKNormal := by
  constructor
  · intro hi x y h
    exact (f.ker.coset_eq_iff_add x y).mp (hi (Subtype.ext h))
  · intro hn p q h
    obtain ⟨x, rfl⟩ := f.ker.projection_surjective p
    obtain ⟨y, rfl⟩ := f.ker.projection_surjective q
    exact (f.ker.coset_eq_iff_add x y).mpr (hn (congrArg f.range.inclusion h))

theorem first_isomorphism_of_kNormal (hn : f.IsKNormal) :
    Function.Injective f.firstIso ∧ Function.Surjective f.firstIso :=
  ⟨f.firstIso_injective_iff.mpr hn, f.firstIso_surjective⟩

end

variable [Semiring K] [AddCommGroup V] [AddCommMonoid W] [Module K V] [Module K W]
  (f : LinearMap K V W)

theorem isKNormal : f.IsKNormal := by
  intro x y h
  refine ⟨0,x + -y,f.ker.zero_mem,(f.map_eq_iff _ _).mp h,?_⟩
  rw [add_left_comm y, add_neg_cancel]

/-- First isomorphism theorem with additive inverses only in the domain. -/
theorem first_isomorphism :
    Function.Injective f.firstIso ∧ Function.Surjective f.firstIso :=
  f.first_isomorphism_of_kNormal f.isKNormal

theorem unique_coset (y : f.range.Space) : HasUnique (fun q => f.firstIso q = y) :=
  f.firstIso.unique_preimage_of_bijective f.first_isomorphism.1 f.first_isomorphism.2 y

def firstIsoInv (uc : UniqueChoice.{v}) : LinearMap K f.range.Space f.ker.Cosets :=
  f.firstIso.inverseOfBijective uc f.first_isomorphism.1 f.first_isomorphism.2

theorem firstIsoInv_firstIso (uc : UniqueChoice.{v}) (q : f.ker.Cosets) :
    f.firstIsoInv uc (f.firstIso q) = q :=
  f.firstIso.inverseOfBijective_apply uc f.first_isomorphism.1 f.first_isomorphism.2 q

theorem firstIso_firstIsoInv (uc : UniqueChoice.{v}) (y : f.range.Space) :
    f.firstIso (f.firstIsoInv uc y) = y :=
  f.firstIso.apply_inverseOfBijective uc f.first_isomorphism.1 f.first_isomorphism.2 y

end Tsumugi.LinearMap

namespace Tsumugi.Subspace
universe u v

theorem projection_isKNormal {K : Type u} {V : Type v}
    [Semiring K] [AddCommMonoid V] [Module K V] (S : Subspace K V) :
    S.projection.IsKNormal := by
  intro x y h
  obtain ⟨a, b, ha, hb, e⟩ := (S.coset_eq_iff_add x y).mp h
  exact ⟨a, b, S.le_projection_ker ha, S.le_projection_ker hb, e⟩

end Tsumugi.Subspace
