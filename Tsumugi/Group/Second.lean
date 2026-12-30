import Tsumugi.Group.Correspondence

/-! The second isomorphism requires only that H normalize N. -/
namespace Tsumugi.Subgroup
open Group
universe u
variable {G : Type u} [Group G] {H N : Subgroup G}

def inside (N H : Subgroup G) := (GroupHom.incl H).preimage N
theorem inside_normal (t : H.Normalizes N) : (N.inside H).Normal :=
  fun x _ hy => t x.property hy

namespace Normalizes
variable (t : H.Normalizes N)
include t in
theorem swap {x y : G} (hx : x ∈ H) (hy : y ∈ N) :
    ∃ z, z ∈ N ∧ y*x = x*z := by
  refine ⟨_,t (H.inv_mem hx) hy,?_⟩
  rw [conj,inv_inv,← mul_assoc x,← mul_assoc,mul_inv,one_mul]

/-- The elements of HN have a factorization. No choice of factors is stored. -/
def product (t : H.Normalizes N) : Subgroup G where
  carrier g := ∃ x, x ∈ H ∧ ∃ y, y ∈ N ∧ x*y = g
  one_mem := ⟨1,H.one_mem,1,N.one_mem,one_mul _⟩
  mul_mem := by
    rintro _ _ ⟨x,hx,y,hy,rfl⟩ ⟨z,hz,w,hw,rfl⟩
    obtain ⟨a,ha,e⟩ := t.swap hz hy
    refine ⟨_,H.mul_mem hx hz,_,N.mul_mem ha hw,?_⟩
    rw [mul_assoc,mul_assoc,← mul_assoc y,e,mul_assoc]
  inv_mem := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    obtain ⟨a,ha,e⟩ := t.swap (H.inv_mem hx) (N.inv_mem hy)
    exact ⟨_,H.inv_mem hx,a,ha,e.symm.trans (inv_mul_rev x y).symm⟩

theorem left_le : H ≤ t.product := fun x hx => ⟨x,hx,1,N.one_mem,mul_one x⟩
theorem right_le : N ≤ t.product := fun y hy => ⟨1,H.one_mem,y,hy,one_mul y⟩
theorem least {L : Subgroup G} (h : H ≤ L) (k : N ≤ L) : t.product ≤ L := by
  rintro _ ⟨_,hx,_,hy,rfl⟩; exact L.mul_mem (h hx) (k hy)
theorem normal_in_product : t.product.Normalizes N := by
  rintro _ ⟨x,hx,y,hy,rfl⟩ z hz
  rw [mul_conj]
  exact t hx (N.self_normalizes hy hz)

def intoProduct : GroupHom H.Elem t.product.Elem where
  toFun x := ⟨x.val,t.left_le x.property⟩
  map_mul _ _ := rfl
def toFactor : GroupHom H.Elem ((N.inside t.product).Factor (inside_normal t.normal_in_product)) :=
  (proj _).comp t.intoProduct
theorem toFactor_ker : N.inside H = t.toFactor.ker := by
  apply ext
  intro x
  change _ ↔ t.intoProduct x ∈ (proj (inside_normal t.normal_in_product)).ker
  rw [proj_ker]; exact Iff.rfl
theorem toFactor_surj : Function.Surjective t.toFactor := by
  intro q
  obtain ⟨⟨_,x,hx,y,hy,rfl⟩,rfl⟩ := mk_surj (inside_normal t.normal_in_product) q
  refine ⟨⟨x,hx⟩,(mk_eq _).mpr ?_⟩
  change x⁻¹*(x*y) ∈ N
  rwa [inv_mul_cancel]

def secondIso : GroupIso ((N.inside H).Factor (inside_normal t))
    ((N.inside t.product).Factor (inside_normal t.normal_in_product)) :=
  t.toFactor.factorIso _ t.toFactor_ker t.toFactor_surj
theorem secondIso_mk (x : H.Elem) :
    t.secondIso (classOf _ x) = classOf _ (t.intoProduct x) := rfl
end Normalizes
end Tsumugi.Subgroup
