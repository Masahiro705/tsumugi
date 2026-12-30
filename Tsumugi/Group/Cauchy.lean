import Tsumugi.Group.Element
import Tsumugi.Group.SylowExistence

/-! Cauchy's theorem, including an explicit specification of the order. -/
namespace Tsumugi
open Group
universe u
variable {G : Type u} [Group G] {H : Subgroup G} {x : G} {p n : Nat}

theorem Subgroup.prime_order_cyclic (hp : Prime p) (h : HasSize H.carrier p)
    (hx : x ∈ H) (hn : x ≠ 1) : HasPeriod x p ∧ H = Subgroup.cyclic x := by
  obtain ⟨d,t⟩ := period_in h hx
  rcases hp.divisors d (t.dvd_order h hx) with rfl | rfl
  · exact (hn ((pow_one x).symm.trans t.eq)).elim
  · exact ⟨t,(Subgroup.eq_of_le t.cyclic_size h (Subgroup.cyclic_le hx)).symm⟩

theorem Group.cauchy (hp : Prime p) (g : HasOrder G n) (dvd : p ∣ n) :
    ∃ x : G, x ≠ 1 ∧ HasPeriod x p := by
  obtain ⟨H,h⟩ := Subgroup.exists_of_pow_dvd (a := 1) hp g (by rwa [Nat.pow_one])
  rw [Nat.pow_one] at h
  rcases h.search (P := fun x => x ≠ 1)
    (fun x hx => (h.eq_cases hx H.one_mem).elim
      (fun e => .inr (fun l => l e)) Or.inl) with ⟨x,hx,hn⟩ | all
  · exact ⟨x,hn,(Subgroup.prime_order_cyclic hp h hx hn).1⟩
  · exact (Nat.not_le_of_lt hp.gt (h.le (HasSize.single (1 : G))
      (fun x hx => (h.eq_cases hx H.one_mem).resolve_right (all x hx)))).elim
end Tsumugi
