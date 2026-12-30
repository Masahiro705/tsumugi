import Tsumugi.Group.ClassEquation

/-!
# Subgroups of every prime power order dividing the group order

For |G| = k m and k = p^a, let G act on k-element subsets. Their
number is not divisible by m p. One orbit therefore has size r not
divisible by m p. Its stabilizer acts freely on a k-element subset,
so k = b d where b is its order. Then r = m d, forcing d = 1.
This also proves the version with p dividing m.
-/
namespace Tsumugi
open Group
universe u
variable {G : Type u} [Group G] {H : Subgroup G} {p n a m b : Nat}

namespace Subgroup

theorem dvd_of_translation {s : G → Prop} (h : HasSize H.carrier b) (k : HasSize s n)
    (hs : (Action.regular G).Invariant H s) : b ∣ n := by
  obtain ⟨l,d,e⟩ := (Action.regular G).decompose h k hs
  have t (z : G × Nat) (hz : z ∈ l) : z.2 = b :=
    (d.sizes _ hz).2.unique (h.map (· * z.1) (fun _ _ _ _ a => cancel_right a))
  rw [e]
  clear e d
  induction l with
  | nil => exact Nat.dvd_zero _
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,t x List.mem_cons_self]
    exact Nat.dvd_add (Nat.dvd_refl _) (ih fun z hz => t z (List.mem_cons_of_mem _ hz))

theorem stabilizer_dvd {s : G → Prop} (h : HasSize H.carrier b) (k : HasSize s n)
    (st : H ≤ (Action.regular G).onSets.stabilizer s) : b ∣ n := by
  apply dvd_of_translation h k
  intro g hg x hx
  have e : (Action.regular G).onSets.act g s = s := st hg
  have t := ((Action.regular G).mem_image g s ((Action.regular G).act g x)).mpr ⟨x,hx,rfl⟩
  rwa [e] at t

theorem exists_prime_power (hp : Prime p) (g : HasOrder G (p^a*m)) :
    ∃ H : Subgroup G, HasSize H.carrier (p^a) := by
  have pm : 0 < m := Nat.pos_of_ne_zero (fun e => by
    have t := g.positive; rw [e,Nat.mul_zero] at t; exact Nat.lt_irrefl _ t)
  let A := Action.regular G
  have iv : A.onSets.Invariant (top G) (fun s => HasSize s (p^a)) :=
    fun x _ _ hx => A.size_image x hx
  obtain ⟨s,hs,r,b,_,st,e,t⟩ := A.onSets.exists_orbit_not_dvd (order_top g)
    (g.subsets (p^a)) iv (hp.not_dvd_scaled_choose a pm)
  let H := (top G).inter (A.onSets.stabilizer s)
  have hb : HasSize H.carrier b := st
  obtain ⟨d,hd⟩ := stabilizer_dvd hb hs (fun _ h => h.2)
  have rd : d*m = r := by
    rw [hd,Nat.mul_assoc,Nat.mul_comm r b] at e
    exact Nat.mul_left_cancel (order_pos hb) e
  have kd : d ∣ p^a := ⟨b,hd.trans (Nat.mul_comm _ _)⟩
  rcases hp.dvd_pow kd with l | l
  · rw [l,Nat.mul_one] at hd
    exact ⟨H,hd.symm ▸ hb⟩
  · rw [← rd,Nat.mul_comm d m] at t
    exact (t (Nat.mul_dvd_mul_left m l)).elim

theorem exists_of_pow_dvd (hp : Prime p) (g : HasOrder G n) (d : p^a ∣ n) :
    ∃ H : Subgroup G, HasSize H.carrier (p^a) := by
  obtain ⟨m,rfl⟩ := d
  exact exists_prime_power hp g

/-- The order-one case and the full p-part are both allowed. -/
def IsPGroup (p : Nat) (H : Subgroup G) : Prop :=
  Prime p ∧ ∃ a : Nat, HasSize H.carrier (p^a)

/-- A finite Sylow subgroup. The cofactor, exponent and order are witnesses,
not choices. Primality is part of the assertion. -/
structure IsSylow (p : Nat) (H : Subgroup G) : Prop where
  prime : Prime p
  size : ∃ a m : Nat, HasOrder G (p^a*m) ∧ HasSize H.carrier (p^a) ∧ ¬ p ∣ m

theorem sylow_exists (hp : Prime p) (g : HasOrder G n) :
    ∃ H : Subgroup G, H.IsSylow p := by
  obtain ⟨a,m,rfl,t⟩ := hp.factor g.positive
  obtain ⟨H,h⟩ := exists_prime_power hp g
  exact ⟨H,hp,a,m,g,h,t⟩
theorem IsSylow.pGroup (h : H.IsSylow p) : H.IsPGroup p := by
  obtain ⟨a,_,_,k,_⟩ := h.size
  exact ⟨h.prime,a,k⟩

theorem IsSylow.order (h : H.IsSylow p)
    (g : HasOrder G (p^a*m)) (t : ¬ p ∣ m) : HasSize H.carrier (p^a) := by
  obtain ⟨j,d,g',k,l⟩ := h.size
  have e := g.all.unique g'.all
  have q := h.prime.pow_dvd (n := a) (a := p^j) (e ▸ Nat.dvd_mul_right (p^a) m) l
  have r := h.prime.pow_dvd (n := j) (a := p^a) (e.symm ▸ Nat.dvd_mul_right (p^j) d) t
  exact (Nat.dvd_antisymm r q) ▸ k

theorem IsSylow.conjugate (h : H.IsSylow p) (g : G) :
    (Subgroup.conjugate g H).IsSylow p := by
  obtain ⟨a,m,s,k,t⟩ := h.size
  exact ⟨h.prime,a,m,s,conjugate_size g k,t⟩
end Subgroup
end Tsumugi
