import Tsumugi.Group.Basic
import Tsumugi.Data.UniqueDescription

/-! Left coset spaces for every subgroup. A group operation on the
quotient is installed only on the type indexed by a normality proof. -/

namespace Tsumugi
open Group
universe u v w
variable {G : Type u} {K : Type v} [Group G] [Group K]

namespace Subgroup
variable (H : Subgroup G)
def leftRel : Setoid G where
  r x y := x⁻¹*y ∈ H
  iseqv := by
    constructor
    · intro x; rw [inv_mul]; exact H.one_mem
    · intro x y h
      have e := H.inv_mem h
      rwa [inv_mul_rev,inv_inv] at e
    · intro x y z h k
      have e := H.mul_mem h k
      rwa [mul_assoc,mul_inv_cancel] at e

def Cosets := Quotient H.leftRel
def coset (x : G) : H.Cosets := Quotient.mk H.leftRel x
theorem coset_surj : Function.Surjective H.coset := fun q => Quotient.exists_rep q
theorem coset_eq {x y : G} : H.coset x = H.coset y ↔ x⁻¹*y ∈ H :=
  ⟨Quotient.exact,fun h => @Quotient.sound G H.leftRel x y h⟩
theorem coset_shift (g : G) {x y : G} (h : H.coset x = H.coset y) :
    H.coset (g*x) = H.coset (g*y) := by
  rw [coset_eq,inv_mul_rev,mul_assoc,inv_mul_cancel]
  exact H.coset_eq.mp h

variable {H}
theorem Normal.right_shift (h : H.Normal) (g : G) {x y : G} (e : H.coset x = H.coset y) :
    H.coset (x*g) = H.coset (y*g) := by
  have t := h g⁻¹ (H.coset_eq.mp e)
  rw [conj,inv_inv,mul_assoc,mul_assoc] at t
  rw [coset_eq,inv_mul_rev,mul_assoc]
  exact t

/-- Normality is also necessary for multiplication to descend. -/
theorem normal_iff_mul_congr : H.Normal ↔
    ∀ x y z w, H.coset x = H.coset y → H.coset z = H.coset w →
      H.coset (x*z) = H.coset (y*w) := by
  constructor
  · exact fun h _ y z _ a b => (h.right_shift z a).trans (H.coset_shift y b)
  · intro congr g x hx
    have e : H.coset 1 = H.coset x := H.coset_eq.mpr (by rw [inv_one,one_mul]; exact hx)
    have k := congr 1 x g⁻¹ g⁻¹ e rfl
    rw [one_mul,coset_eq,inv_inv,← mul_assoc] at k
    exact k

def Factor (H : Subgroup G) (_h : H.Normal) := H.Cosets
def classOf (h : H.Normal) (x : G) : H.Factor h := H.coset x
theorem mk_surj (h : H.Normal) : Function.Surjective (classOf h) := H.coset_surj
theorem mk_eq (h : H.Normal) {x y : G} : classOf h x = classOf h y ↔ x⁻¹*y ∈ H := H.coset_eq

instance factorGroup (h : H.Normal) : Group (H.Factor h) where
  one := classOf h 1
  mul := @Quotient.lift₂ G G _ H.leftRel H.leftRel (fun x y => classOf h (x*y)) (by
    intro a b c d hac hbd
    exact normal_iff_mul_congr.mp h a c b d (H.coset_eq.mpr hac) (H.coset_eq.mpr hbd))
  inv := @Quotient.lift G _ H.leftRel (fun x => classOf h x⁻¹) (by
    intro x y e
    have t := h x (H.inv_mem (show x⁻¹*y ∈ H from e))
    rw [conj,inv_mul_rev,inv_inv,mul_assoc,mul_assoc,mul_inv,mul_one] at t
    rw [mk_eq,inv_inv]; exact t)
  mul_assoc := by
    intro x y z
    obtain ⟨a,rfl⟩ := mk_surj h x
    obtain ⟨b,rfl⟩ := mk_surj h y
    obtain ⟨c,rfl⟩ := mk_surj h z
    exact congrArg (classOf h) (mul_assoc a b c)
  one_mul := by
    intro x
    obtain ⟨a,rfl⟩ := mk_surj h x
    exact congrArg (classOf h) (one_mul a)
  inv_mul := by
    intro x
    obtain ⟨a,rfl⟩ := mk_surj h x
    exact congrArg (classOf h) (inv_mul a)

def proj (h : H.Normal) : GroupHom G (H.Factor h) := ⟨classOf h,fun _ _ => rfl⟩
theorem proj_ker (h : H.Normal) : (proj h).ker = H := by
  apply ext
  intro x
  change classOf h x = classOf h 1 ↔ _
  rw [mk_eq,mul_one,inv_iff]

def lift (h : H.Normal) (f : GroupHom G K) (hf : H ≤ f.ker) :
    GroupHom (H.Factor h) K where
  toFun := @Quotient.lift G K H.leftRel f (fun _ _ k => f.ker_iff.mp (hf k))
  map_mul := by
    intro x y
    obtain ⟨a,rfl⟩ := mk_surj h x
    obtain ⟨b,rfl⟩ := mk_surj h y
    exact f.map_mul a b

theorem lift_mk (h : H.Normal) (f : GroupHom G K) (hf : H ≤ f.ker) (x : G) :
    lift h f hf (classOf h x) = f x := rfl
theorem lift_unique (h : H.Normal) (f : GroupHom G K) (hf : H ≤ f.ker)
    (g : GroupHom (H.Factor h) K) (hg : ∀ x, g (classOf h x) = f x) (q : H.Factor h) :
    g q = lift h f hf q := by
  obtain ⟨x,rfl⟩ := mk_surj h q
  exact hg x
end Subgroup

/-- A specified bijective homomorphism, with no inverse selector stored. -/
structure GroupIso (G : Type u) (K : Type v) [Group G] [Group K] extends GroupHom G K where
  injective : Function.Injective toFun
  surjective : Function.Surjective toFun

namespace GroupIso
instance : CoeFun (GroupIso G K) (fun _ => G → K) := ⟨fun e => e.toFun⟩
variable (e : GroupIso G K)
def id (G : Type u) [Group G] : GroupIso G G :=
  ⟨GroupHom.id G,fun _ _ h => h,fun x => ⟨x,rfl⟩⟩

def trans {L : Type w} [Group L] (d : GroupIso K L) : GroupIso G L where
  toGroupHom := d.toGroupHom.comp e.toGroupHom
  injective := fun _ _ h => e.injective (d.injective h)
  surjective := by
    intro z
    obtain ⟨y,rfl⟩ := d.surjective z
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,rfl⟩

theorem fiber (y : K) : HasUnique fun x => e x = y :=
  ⟨e.surjective y,fun {_ _} a b => e.injective (a.trans b.symm)⟩
/-- A section of the forward homomorphism suffices to compute its inverse. -/
def reverse (f : K → G) (hf : ∀ y, e (f y) = y) : GroupIso K G where
  toFun := f
  map_mul x y := e.injective (by rw [hf,e.map_mul,hf,hf])
  injective := fun {x y} h => (hf x).symm.trans ((congrArg e h).trans (hf y))
  surjective x := ⟨e x,e.injective (hf _)⟩

def inverse (d : UniqueDescription G) : GroupIso K G :=
  e.reverse (fun y => d.choose (e.fiber y)) (fun y => d.choose_spec (e.fiber y))
theorem apply_inverse (d : UniqueDescription G) (y : K) : e (e.inverse d y) = y :=
  d.choose_spec (e.fiber y)
theorem inverse_apply (d : UniqueDescription G) (x : G) : e.inverse d (e x) = x :=
  e.injective (e.apply_inverse d _)
end GroupIso

namespace GroupHom
open Subgroup
variable (f : GroupHom G K)
def factorIso {N : Subgroup G} (h : N.Normal) (ker : N = f.ker)
    (onto : Function.Surjective f) : GroupIso (N.Factor h) K where
  toGroupHom := lift h f (fun _ hx => ker ▸ hx)
  injective := by
    intro x y
    obtain ⟨a,rfl⟩ := mk_surj h x
    obtain ⟨b,rfl⟩ := mk_surj h y
    intro e
    exact (mk_eq h).mpr (show a⁻¹*b ∈ N by rw [ker]; exact f.ker_iff.mpr e)
  surjective y := by obtain ⟨x,e⟩ := onto y; exact ⟨classOf h x,e⟩

def firstIso : GroupIso (f.ker.Factor f.ker_normal) f.range.Elem :=
  f.ontoRange.factorIso f.ker_normal (Subgroup.ext fun _ =>
    ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩) f.surj_range
theorem firstIso_mk (x : G) : (f.firstIso (classOf f.ker_normal x)).val = f x := rfl
end GroupHom
end Tsumugi
