import Tsumugi.Group.Quotient

/-! Subgroup correspondence for any surjective homomorphism. -/
namespace Tsumugi
open Group
universe u v
variable {G : Type u} {K : Type v} [Group G] [Group K]
namespace GroupHom
variable (f : GroupHom G K) (H : Subgroup G) (L : Subgroup K)
def image : Subgroup K where
  carrier y := ∃ x, x ∈ H ∧ f x = y
  one_mem := ⟨1,H.one_mem,f.map_one⟩
  mul_mem := by
    rintro _ _ ⟨x,h,rfl⟩ ⟨y,k,rfl⟩
    exact ⟨_,H.mul_mem h k,f.map_mul x y⟩
  inv_mem := by rintro _ ⟨x,h,rfl⟩; exact ⟨_,H.inv_mem h,f.map_inv x⟩

def preimage : Subgroup G where
  carrier x := f x ∈ L
  one_mem := by rw [f.map_one]; exact L.one_mem
  mul_mem := by intro x y h k; rw [f.map_mul]; exact L.mul_mem h k
  inv_mem := by intro x h; rw [f.map_inv]; exact L.inv_mem h

theorem image_le_iff : f.image H ≤ L ↔ H ≤ f.preimage L := by
  constructor
  · exact fun h x hx => h (show f x ∈ f.image H from ⟨x,hx,rfl⟩)
  · rintro h _ ⟨x,hx,rfl⟩; exact h hx

theorem ker_le : f.ker ≤ f.preimage L := by
  intro x h
  change f x ∈ L
  rw [show f x = 1 from h]; exact L.one_mem

theorem preimage_image (hk : f.ker ≤ H) : f.preimage (f.image H) = H := by
  apply Subgroup.ext
  intro x
  constructor
  · rintro ⟨y,hy,e⟩
    exact (Subgroup.mul_iff (H.inv_mem hy)).mp (hk (f.ker_iff.mpr e))
  · exact fun h => ⟨x,h,rfl⟩

theorem image_preimage (hf : Function.Surjective f) : f.image (f.preimage L) = L := by
  apply Subgroup.ext
  intro y
  constructor
  · rintro ⟨_,h,rfl⟩; exact h
  · intro h
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨x,h,rfl⟩

theorem normal_preimage (h : L.Normal) : (f.preimage L).Normal := by
  intro x y k
  change f (conj x y) ∈ L
  rw [f.map_conj]; exact h _ k
theorem normal_image (hf : Function.Surjective f) (h : H.Normal) : (f.image H).Normal := by
  rintro x _ ⟨y,hy,rfl⟩
  obtain ⟨g,rfl⟩ := hf x
  exact ⟨_,h g hy,f.map_conj _ _⟩
theorem normal_iff (hf : Function.Surjective f) : (f.preimage L).Normal ↔ L.Normal :=
  ⟨fun h => f.image_preimage L hf ▸ f.normal_image _ hf h,f.normal_preimage L⟩

/-- The full order correspondence. Its two inverse operations are image
and preimage, and normality is preserved and reflected. -/
theorem correspondence (hf : Function.Surjective f) :
    (∀ L : Subgroup K, f.ker ≤ f.preimage L ∧ f.image (f.preimage L) = L ∧
      ((f.preimage L).Normal ↔ L.Normal)) ∧
    (∀ H : Subgroup G, f.ker ≤ H → f.preimage (f.image H) = H) ∧
    (∀ L M : Subgroup K, f.preimage L ≤ f.preimage M ↔ L ≤ M) := by
  refine ⟨fun L => ⟨f.ker_le L,f.image_preimage L hf,f.normal_iff L hf⟩,f.preimage_image,?_⟩
  intro L M
  rw [← f.image_le_iff,f.image_preimage L hf]
end GroupHom

namespace Subgroup
variable {N M : Subgroup G}
theorem correspondence (h : N.Normal) :
    (∀ L : Subgroup (N.Factor h), N ≤ (proj h).preimage L ∧
      (proj h).image ((proj h).preimage L) = L ∧ (((proj h).preimage L).Normal ↔ L.Normal)) ∧
    (∀ H : Subgroup G, N ≤ H → (proj h).preimage ((proj h).image H) = H) ∧
    (∀ L M : Subgroup (N.Factor h), (proj h).preimage L ≤ (proj h).preimage M ↔ L ≤ M) := by
  have k := (proj h).correspondence (mk_surj h)
  rwa [proj_ker] at k

def between (h : N.Normal) (k : M.Normal) (le : N ≤ M) :
    GroupHom (N.Factor h) (M.Factor k) :=
  lift h (proj k) (by rw [proj_ker]; exact le)
theorem between_surj (h : N.Normal) (k : M.Normal) (le : N ≤ M) :
    Function.Surjective (between h k le) := by
  intro y
  obtain ⟨x,rfl⟩ := mk_surj k y
  exact ⟨classOf h x,rfl⟩
theorem between_ker (h : N.Normal) (k : M.Normal) (le : N ≤ M) :
    (proj h).image M = (between h k le).ker := by
  apply ext
  intro y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change x ∈ (proj k).ker
    rwa [proj_ker]
  · obtain ⟨x,rfl⟩ := mk_surj h y
    intro hx
    change x ∈ (proj k).ker at hx
    rw [proj_ker] at hx
    exact ⟨x,hx,rfl⟩

def thirdIso (h : N.Normal) (k : M.Normal) (le : N ≤ M) :
    GroupIso (((proj h).image M).Factor ((proj h).normal_image M (mk_surj h) k)) (M.Factor k) :=
  (between h k le).factorIso _ (between_ker h k le) (between_surj h k le)
theorem thirdIso_mk (h : N.Normal) (k : M.Normal) (le : N ≤ M) (x : G) :
    thirdIso h k le (classOf _ (classOf h x)) = classOf k x := rfl

/-- The reverse map also descends from G. Both directions have computation
rules on representatives and neither needs a representative selector. -/
def thirdInverse (h : N.Normal) (k : M.Normal) (le : N ≤ M) :
    GroupIso (M.Factor k) (((proj h).image M).Factor ((proj h).normal_image M (mk_surj h) k)) :=
  (thirdIso h k le).reverse
    (@Quotient.lift G _ M.leftRel (fun x => classOf _ (classOf h x))
      (fun _ _ e => (thirdIso h k le).injective ((mk_eq k).mpr e))) (by
        intro q
        obtain ⟨x,rfl⟩ := mk_surj k q
        rfl)

theorem thirdInverse_mk (h : N.Normal) (k : M.Normal) (le : N ≤ M) (x : G) :
    thirdInverse h k le (classOf k x) = classOf _ (classOf h x) := rfl

theorem third_left (h : N.Normal) (k : M.Normal) (le : N ≤ M) (q) :
    thirdInverse h k le (thirdIso h k le q) = q := by
  obtain ⟨y,rfl⟩ := mk_surj _ q
  obtain ⟨x,rfl⟩ := mk_surj h y
  rfl

theorem third_right (h : N.Normal) (k : M.Normal) (le : N ≤ M) (q) :
    thirdIso h k le (thirdInverse h k le q) = q := by
  obtain ⟨x,rfl⟩ := mk_surj k q
  rfl
end Subgroup
end Tsumugi
