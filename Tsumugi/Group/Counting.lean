import Tsumugi.Group.Action
import Tsumugi.Group.Subsets

/-! Uniform fibers, orbit–stabilizer and Lagrange, including a relative
index calculation inside two finite subgroups of an arbitrary group. -/

namespace Tsumugi
open Group
universe u v
variable {G : Type u} [Group G] {X : Type v} {H K : Subgroup G}
  {x : X} {s : X → Prop} {a b d n : Nat}
theorem HasOrder.positive (h : HasOrder G n) : 0 < n :=
  h.all.pos (x := 1) trivial

namespace Action
variable (A : Action G X)

theorem size_image (g : G) (h : HasSize s a) : HasSize (A.onSets.act g s) a :=
  (h.map (A.act g) (fun _ _ _ _ e => A.inj g e)).congr fun x => (A.mem_image g s x).symm

theorem size_fiber (st : HasSize (H.inter (A.stabilizer x)).carrier b)
    {y : X} (hy : A.orbitOn H x y) :
    HasSize (fun g => g ∈ H ∧ A.act g x = y) b := by
  obtain ⟨g,hg,rfl⟩ := hy
  refine (st.map (g * ·) (fun _ _ _ _ e => cancel e)).congr ?_
  intro t
  constructor
  · rintro ⟨k,hk,rfl⟩
    have e : A.act k x = x := hk.2
    exact ⟨H.mul_mem hg hk.1,by rw [A.mul,e]⟩
  · rintro ⟨ht,e⟩
    exact ⟨_,⟨H.mul_mem (H.inv_mem hg) ht,A.eq_act_iff.mp e.symm⟩,mul_inv_cancel g t⟩

theorem orbit_mul_stabilizer (h : HasSize H.carrier n) (o : HasSize (A.orbitOn H x) a)
    (st : HasSize (H.inter (A.stabilizer x)).carrier b) : n = a*b :=
  h.unique (o.fibers (fun g => A.act g x) (fun g hg => ⟨g,hg,rfl⟩)
    (fun _ hy => A.size_fiber st hy))

theorem card_orbit_stabilizer (h : HasOrder G n) (o : HasSize (A.orbit x) a)
    (st : HasSize (A.stabilizer x).carrier b) : n = a*b :=
  A.orbit_mul_stabilizer (H := .top G) h.all
    (o.congr fun _ => (A.orbit_top _ _).symm)
    (st.congr fun _ => ⟨fun k => ⟨trivial,k⟩,And.right⟩)

theorem orbit_count (h : HasSize H.carrier n) (k : HasSize s a)
    (iv : A.Invariant H s) (hx : s x) :
    ∃ r b, HasSize (A.orbitOn H x) r ∧ HasSize (H.inter (A.stabilizer x)).carrier b ∧
      n = r*b := by
  obtain ⟨r,o⟩ := h.image (fun g => A.act g x) (fun _ u _ v => k.eq_cases (iv u hx) (iv v hx))
  have orbt : HasSize (A.orbitOn H x) r := o
  obtain ⟨b,st⟩ := h.filter (H.inter (A.stabilizer x)).carrier (fun _ t => t.1) (by
    intro g hg
    exact (k.eq_cases (iv hg hx) hx).imp (fun e => ⟨hg,e⟩) (fun e t => e t.2))
  exact ⟨r,b,orbt,st,A.orbit_mul_stabilizer h orbt st⟩

theorem orbit_singleton (o : HasSize (A.orbitOn H x) 1) : A.Fixed H x := by
  have t := A.refl H x
  intro g hg
  exact (HasSize.single x).of_subset o (fun _ e => e.symm ▸ t) ⟨g,hg,rfl⟩

theorem orbit_mem_cases (h : HasSize H.carrier n) (k : HasSize s a)
    (iv : A.Invariant H s) (hx : s x) (y : X) (hy : s y) :
    A.orbitOn H x y ∨ ¬ A.orbitOn H x y := by
  rcases h.search (P := fun g => A.act g x = y)
      (fun g hg => k.eq_cases (iv hg hx) hy) with l | l
  · exact .inl l
  · exact .inr fun ⟨g,hg,e⟩ => l g hg e

end Action
namespace Subgroup

theorem eq_cases (g : HasOrder G n) (h : HasSize H.carrier a) (k : HasSize K.carrier a) :
    H = K ∨ H ≠ K :=
  ((g.subsets a).eq_cases h k).imp (fun e => ext fun x => iff_of_eq (congrFun e x))
    (fun t e => t (congrArg carrier e))

theorem eq_of_le (h : HasSize H.carrier a) (k : HasSize K.carrier a) (le : H ≤ K) :
    H = K := antisymm le (fun _ hx => h.of_subset k (fun _ u => le u) hx)

theorem order_top (h : HasOrder G n) : HasSize (top G).carrier n := h
theorem order_pos (h : HasSize H.carrier n) : 0 < n := h.pos H.one_mem
theorem coset_test (h : HasSize H.carrier b) (k : HasSize K.carrier n) (le : H ≤ K)
    {x y : G} (hx : x ∈ K) (hy : y ∈ K) :
    H.coset x = H.coset y ∨ H.coset x ≠ H.coset y :=
  (k.mem_cases h (fun _ t => le t) (K.mul_mem (K.inv_mem hx) hy)).imp H.coset_eq.mpr
    (fun l e => l (H.coset_eq.mp e))

theorem coset_fiber (h : HasSize H.carrier b) (le : H ≤ K)
    {x : G} (hx : x ∈ K) : HasSize (fun y => y ∈ K ∧ H.coset y = H.coset x) b := by
  refine (h.map (x * ·) (fun _ _ _ _ e => cancel e)).congr ?_
  intro y
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨K.mul_mem hx (le hz),H.coset_eq.mpr (by
      rw [inv_mul_rev,mul_assoc,inv_mul,mul_one]; exact H.inv_mem hz)⟩
  · exact fun k => ⟨_,H.coset_eq.mp k.2.symm,mul_inv_cancel x y⟩

theorem lagrange_relative (h : HasSize H.carrier b) (k : HasSize K.carrier n) (le : H ≤ K) :
    ∃ i, HasSize (fun c => ∃ x, x ∈ K ∧ H.coset x = c) i ∧ n = i*b := by
  obtain ⟨i,t⟩ := k.image H.coset (fun _ hx _ hy => coset_test h k le hx hy)
  refine ⟨i,t,k.unique (t.fibers H.coset (fun x hx => ⟨x,hx,rfl⟩) ?_)⟩
  rintro _ ⟨x,hx,rfl⟩
  exact coset_fiber h le hx

theorem lagrange (g : HasOrder G n) (h : HasSize H.carrier b) :
    ∃ i, HasOrder H.Cosets i ∧ n = i*b := by
  obtain ⟨i,c,e⟩ := lagrange_relative h (order_top g) (fun _ _ => trivial)
  exact ⟨i,c.congr (fun q => ⟨fun _ => trivial,fun _ => (H.coset_surj q).imp
    (fun _ l => ⟨trivial,l⟩)⟩),e⟩
theorem dvd_of_le (h : HasSize H.carrier b) (k : HasSize K.carrier n) (le : H ≤ K) : b ∣ n := by
  obtain ⟨i,_,e⟩ := lagrange_relative h k le
  exact ⟨i,e.trans (Nat.mul_comm i b)⟩
theorem order_dvd (g : HasOrder G n) (h : HasSize H.carrier b) : b ∣ n :=
  dvd_of_le h (order_top g) (fun _ _ => trivial)

theorem conjugate_size (g : G) (h : HasSize H.carrier n) : HasSize (conjugate g H).carrier n :=
  (Action.conjugation G).size_image g h

theorem conjugacy_class_size (h : HasOrder G n) (x : G) :
    ∃ a b, HasSize (conjClass x) a ∧ HasSize (centralizer x).carrier b ∧ n = a*b := by
  let A := Action.conjugation G
  obtain ⟨r,b,o,st,e⟩ := A.orbit_count (order_top h) h.all (fun _ _ _ _ => trivial)
    (x := x) trivial
  exact ⟨r,b,o.congr (A.orbit_top x),st.congr fun _ =>
    ⟨And.right,fun k => ⟨trivial,k⟩⟩,e⟩
end Subgroup
end Tsumugi
