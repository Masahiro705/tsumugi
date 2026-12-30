import Tsumugi.Linear.Quotient.Basic

/-!
# First isomorphism theorem

The induced map from V / ker f to range f is linear and bijective.
Even without a way to extract data from existence in Prop, this map
is defined and each fibre has a unique element. An optional inverse
uses a unique selector on cosets, never a choice of representatives.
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

end

variable [CommRing K] [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
  (f : LinearMap K V W)

/-- The canonical linear map [x] ↦ f x, with the codomain restricted to the image. -/
def firstIso : LinearMap K f.ker.Cosets f.range.Space :=
  f.ker.descend f.toRange (fun {_} h => Subtype.ext h)

theorem firstIso_coset (x : V) : f.firstIso (f.ker.coset x) = f.toRange x := rfl

theorem firstIso_factor :
    f.range.inclusion.comp (f.firstIso.comp f.ker.projection) = f := rfl

/-- First isomorphism theorem, in arbitrary dimension over a commutative ring. -/
theorem first_isomorphism :
    Function.Injective f.firstIso ∧ Function.Surjective f.firstIso := by
  constructor
  · intro p q h
    obtain ⟨x, rfl⟩ := f.ker.projection_surjective p
    obtain ⟨y, rfl⟩ := f.ker.projection_surjective q
    apply (f.ker.coset_eq_iff x y).mpr
    exact (f.map_eq_iff x y).mp (congrArg f.range.inclusion h)
  · intro y
    obtain ⟨x, hx⟩ := f.toRange_surjective y
    exact ⟨f.ker.coset x, hx⟩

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
