/-!
# Groups, subgroups and morphisms

Use the left identity and the left inverse laws. The right laws are derived.
The group operations live on the underlying type, with lemmas in `Group`
to avoid imposing any relation to ring multiplication.
-/
namespace Tsumugi
universe u v w
class Group (G : Type u) extends Mul G, One G, Inv G where
  mul_assoc (x y z : G) : x*y*z = x*(y*z)
  one_mul (x : G) : 1*x = x
  inv_mul (x : G) : x⁻¹*x = 1

namespace Group
variable {G : Type u} [Group G]
theorem inv_mul_cancel (x y : G) : x⁻¹*(x*y) = y := by
  rw [← mul_assoc,inv_mul,one_mul]

theorem cancel {x y z : G} (h : x*y = x*z) : y = z :=
  (inv_mul_cancel x y).symm.trans ((congrArg (x⁻¹ * ·) h).trans (inv_mul_cancel x z))

theorem mul_one (x : G) : x*1 = x := by
  apply cancel (x := x⁻¹)
  rw [inv_mul_cancel,inv_mul]

theorem mul_inv (x : G) : x*x⁻¹ = 1 := by
  apply cancel (x := x⁻¹)
  rw [inv_mul_cancel,mul_one]

theorem inv_inv (x : G) : x⁻¹⁻¹ = x := by
  apply cancel (x := x⁻¹)
  rw [inv_mul,mul_inv]

theorem inv_one : (1 : G)⁻¹ = 1 := (mul_one _).symm.trans (inv_mul 1)

theorem mul_inv_cancel (x y : G) : x*(x⁻¹*y) = y := by
  rw [← mul_assoc,mul_inv,one_mul]

theorem cancel_right {x y z : G} (h : y*x = z*x) : y = z := by
  have t := congrArg (· * x⁻¹) h
  rwa [mul_assoc,mul_assoc,mul_inv,mul_one,mul_one] at t

theorem inv_mul_rev (x y : G) : (x*y)⁻¹ = y⁻¹*x⁻¹ := by
  apply cancel (x := x*y)
  rw [mul_inv,mul_assoc,mul_inv_cancel,mul_inv]

theorem inv_mul_eq_one {x y : G} : x⁻¹*y = 1 ↔ x = y :=
  ⟨fun h => cancel ((inv_mul x).trans h.symm),fun e => e ▸ inv_mul _⟩

def conj (x y : G) := x*y*x⁻¹
theorem conj_one (x : G) : conj x 1 = 1 := by rw [conj,mul_one,mul_inv]
theorem one_conj (x : G) : conj 1 x = x := by rw [conj,one_mul,inv_one,mul_one]
theorem conj_mul (x y z : G) : conj x (y*z) = conj x y * conj x z := by
  unfold conj
  repeat rw [mul_assoc]
  rw [inv_mul_cancel]
theorem conj_inv (x y : G) : conj x y⁻¹ = (conj x y)⁻¹ := by
  unfold conj
  rw [inv_mul_rev,inv_mul_rev,inv_inv,mul_assoc]
theorem mul_conj (x y z : G) : conj (x*y) z = conj x (conj y z) := by
  unfold conj
  rw [inv_mul_rev]
  repeat rw [mul_assoc]
theorem conj_cancel (x y : G) : conj x⁻¹ (conj x y) = y := by
  rw [← mul_conj,inv_mul,one_conj]
theorem conj_cancel' (x y : G) : conj x (conj x⁻¹ y) = y := by
  rw [← mul_conj,mul_inv,one_conj]
theorem conj_eq_self {x y : G} : conj x y = y ↔ x*y = y*x := by
  constructor
  · intro h
    unfold conj at h
    rw [← mul_one (x*y),← inv_mul x,← mul_assoc,h]
  · intro h
    rw [conj,h,mul_assoc,mul_inv,mul_one]
end Group

open Group
structure Subgroup (G : Type u) [Group G] where
  carrier : G → Prop
  one_mem : carrier 1
  mul_mem {x y} : carrier x → carrier y → carrier (x*y)
  inv_mem {x} : carrier x → carrier x⁻¹

namespace Subgroup
variable {G : Type u} [Group G] {H K : Subgroup G} {x y : G}
instance : Membership G (Subgroup G) := ⟨carrier⟩
instance : LE (Subgroup G) := ⟨fun H K => ∀ ⦃x⦄, x ∈ H → x ∈ K⟩
theorem ext (h : ∀ x, x ∈ H ↔ x ∈ K) : H = K := by
  have e : H.carrier = K.carrier := funext fun x => propext (h x)
  cases H; cases K; cases e; rfl
theorem antisymm (h : H ≤ K) (k : K ≤ H) : H = K := ext fun _ => ⟨fun e => h e,fun e => k e⟩
theorem inv_iff : x⁻¹ ∈ H ↔ x ∈ H :=
  ⟨fun h => (inv_inv x) ▸ H.inv_mem h,H.inv_mem⟩
theorem mul_iff (h : x ∈ H) : x*y ∈ H ↔ y ∈ H :=
  ⟨fun k => (inv_mul_cancel x y) ▸ H.mul_mem (H.inv_mem h) k,H.mul_mem h⟩

def top (G : Type u) [Group G] : Subgroup G :=
  ⟨fun _ => True,trivial,fun _ _ => trivial,fun _ => trivial⟩
def bot (G : Type u) [Group G] : Subgroup G :=
  ⟨(· = 1),rfl,by rintro _ _ rfl rfl; exact one_mul _,by rintro _ rfl; exact inv_one⟩
def inter (H K : Subgroup G) : Subgroup G where
  carrier x := x ∈ H ∧ x ∈ K
  one_mem := ⟨H.one_mem,K.one_mem⟩
  mul_mem h k := ⟨H.mul_mem h.1 k.1,K.mul_mem h.2 k.2⟩
  inv_mem h := ⟨H.inv_mem h.1,K.inv_mem h.2⟩

abbrev Elem (H : Subgroup G) := {x : G // x ∈ H}
instance (H : Subgroup G) : Group H.Elem where
  mul x y := ⟨x.val*y.val,H.mul_mem x.property y.property⟩
  one := ⟨1,H.one_mem⟩
  inv x := ⟨x.val⁻¹,H.inv_mem x.property⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul _ := Subtype.ext (one_mul _)
  inv_mul _ := Subtype.ext (inv_mul _)

def Normalizes (H K : Subgroup G) : Prop :=
  ∀ ⦃x⦄, x ∈ H → ∀ ⦃y⦄, y ∈ K → conj x y ∈ K
def Normal (K : Subgroup G) : Prop := ∀ x, ∀ ⦃y⦄, y ∈ K → conj x y ∈ K
theorem Normal.normalizes (h : K.Normal) (H : Subgroup G) : H.Normalizes K :=
  fun _ _ => h _
theorem self_normalizes (H : Subgroup G) : H.Normalizes H :=
  fun _ hx _ hy => H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)
theorem Normalizes.iff_mem (h : H.Normalizes K) (hx : x ∈ H) :
    conj x y ∈ K ↔ y ∈ K :=
  ⟨fun hy => (conj_cancel x y) ▸ h (H.inv_mem hx) hy,fun hy => h hx hy⟩
end Subgroup

structure GroupHom (G : Type u) (K : Type v) [Group G] [Group K] where
  toFun : G → K
  map_mul (x y : G) : toFun (x*y) = toFun x * toFun y

namespace GroupHom
variable {G : Type u} {K : Type v} {L : Type w} [Group G] [Group K] [Group L]
instance : CoeFun (GroupHom G K) (fun _ => G → K) := ⟨toFun⟩
def id (G : Type u) [Group G] : GroupHom G G := ⟨fun x => x,fun _ _ => rfl⟩
def comp (g : GroupHom K L) (f : GroupHom G K) : GroupHom G L :=
  ⟨fun x => g (f x),fun x y => (congrArg g (f.map_mul x y)).trans (g.map_mul _ _)⟩
def incl (H : Subgroup G) : GroupHom H.Elem G := ⟨Subtype.val,fun _ _ => rfl⟩
variable (f : GroupHom G K)
theorem map_one : f 1 = 1 :=
  cancel (x := f 1) ((f.map_mul 1 1).symm.trans
    ((congrArg f (one_mul _)).trans (mul_one _).symm))
theorem map_inv (x : G) : f x⁻¹ = (f x)⁻¹ := by
  apply cancel (x := f x)
  rw [← f.map_mul,mul_inv,mul_inv,f.map_one]
theorem map_conj (x y : G) : f (conj x y) = conj (f x) (f y) := by
  rw [conj,conj,f.map_mul,f.map_mul,f.map_inv]
def ker : Subgroup G where
  carrier x := f x = 1
  one_mem := f.map_one
  mul_mem := by intro x y hx hy; rw [f.map_mul,hx,hy,one_mul]
  inv_mem := by intro x hx; rw [f.map_inv,hx,inv_one]
theorem ker_normal : f.ker.Normal := by
  intro x y hy
  change f y = 1 at hy
  change f (conj x y) = 1
  rw [f.map_conj,hy,conj_one]
theorem ker_iff {x y : G} : x⁻¹*y ∈ f.ker ↔ f x = f y := by
  change f (x⁻¹*y) = 1 ↔ _
  rw [f.map_mul,f.map_inv,inv_mul_eq_one]
def range : Subgroup K where
  carrier y := ∃ x, f x = y
  one_mem := ⟨1,f.map_one⟩
  mul_mem := by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩; exact ⟨_,f.map_mul x y⟩
  inv_mem := by rintro _ ⟨x,rfl⟩; exact ⟨_,f.map_inv x⟩
def ontoRange : GroupHom G f.range.Elem :=
  ⟨fun x => ⟨f x,x,rfl⟩,fun x y => Subtype.ext (f.map_mul x y)⟩
theorem surj_range : ∀ y : f.range.Elem, ∃ x, f.ontoRange x = y := by
  rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩
end GroupHom
end Tsumugi
