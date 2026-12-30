import Tsumugi.Group.Period

/-! Natural prime powers and the single binomial nondivisibility result
used by the subset proof of Sylow's existence theorem. -/
namespace Tsumugi
structure Prime (p : Nat) : Prop where
  gt : 1 < p
  divisors : ∀ d, d ∣ p → d = 1 ∨ d = p

/-- A bounded check using exactly the divisor criterion. -/
def primeTest (p : Nat) : Bool :=
  decide (1 < p) && (List.range (p+1)).all (fun d => decide (d ∣ p → d = 1 ∨ d = p))

theorem primeTest_iff (p : Nat) : primeTest p = true ↔ Prime p := by
  simp only [primeTest,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨h,k⟩
    exact ⟨h,fun d hd => k d (Nat.lt_succ_of_le
      (Nat.le_of_dvd (Nat.lt_trans (by decide) h) hd)) hd⟩
  · exact fun h => ⟨h.gt,fun d _ => h.divisors d⟩

instance (p : Nat) : Decidable (Prime p) :=
  decidable_of_iff _ (primeTest_iff p)

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n (k+1) + choose n k

theorem choose_pointed (n k : Nat) :
    (k+1) * choose (n+1) (k+1) = (n+1) * choose n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [choose]
  | succ n ih =>
    rw [choose.eq_3 (n+1) k,Nat.mul_add,ih k,Nat.succ_mul (n+1)]
    cases k with
    | zero => simp [choose]
    | succ k =>
      rw [Nat.succ_mul (k+1),ih k,choose.eq_3 n k,Nat.mul_add]
      exact (Nat.add_assoc _ _ _).symm

namespace Prime
variable {p a b m n : Nat}
theorem pos (hp : Prime p) : 0 < p := Nat.lt_trans (by decide) hp.gt

/-- Euclid's lemma from the least positive period of multiplication by
a modulo p. Neither gcd recursion nor a choice of Bezout coefficients
is needed. -/
theorem dvd_mul (hp : Prime p) (h : p ∣ a*b) : p ∣ a ∨ p ∣ b := by
  let P := fun i => p ∣ a*i
  rcases Period.first (P := P) (fun _ => Decidable.em _) p with ⟨d,hd,k,u⟩ | bad
  · have step (i : Nat) (hi : P (i+d)) : P i := by
      unfold P at hi
      rw [Nat.mul_add] at hi
      exact (Nat.dvd_add_iff_left k).mpr hi
    have l := Period.divides hd u step (n := p) (Nat.dvd_mul_left p a)
    rcases hp.divisors d l with rfl | rfl
    · left; unfold P at k; rwa [Nat.mul_one] at k
    · exact .inr (Period.divides hd u step h)
  · exact (bad p hp.pos (Nat.le_refl p) (Nat.dvd_mul_left p a)).elim

theorem pow_dvd (hp : Prime p) (h : p^n ∣ a*b) (k : ¬ p ∣ b) : p^n ∣ a := by
  induction n generalizing a with
  | zero => rw [Nat.pow_zero]; exact Nat.one_dvd _
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm (p^n)] at h ⊢
    obtain ⟨t,rfl⟩ := (hp.dvd_mul (Nat.dvd_trans (Nat.dvd_mul_right _ _) h)).resolve_right k
    rw [Nat.mul_assoc] at h
    exact Nat.mul_dvd_mul_left p (ih (Nat.dvd_of_mul_dvd_mul_left hp.pos h))

theorem dvd_pow (hp : Prime p) (h : a ∣ p^n) : a = 1 ∨ p ∣ a := by
  induction n with
  | zero => exact .inl (Nat.eq_one_of_dvd_one h)
  | succ n ih =>
    obtain ⟨b,e⟩ := h
    rw [Nat.pow_succ] at e
    have t : p ∣ a*b := ⟨p^n,e.symm.trans (Nat.mul_comm _ _)⟩
    rcases hp.dvd_mul t with v | ⟨z,rfl⟩
    · exact .inr v
    · rw [Nat.mul_comm p z,← Nat.mul_assoc] at e
      exact ih ⟨z,Nat.mul_right_cancel hp.pos e⟩

theorem factor (hp : Prime p) (h : 0 < m) : ∃ n r, m = p^n*r ∧ ¬ p ∣ r := by
  induction m using natStrongInduction with
  | ind m ih =>
    by_cases d : p ∣ m
    · obtain ⟨r,rfl⟩ := d
      have hr : 0 < r := Nat.pos_of_ne_zero (fun e => by rw [e,Nat.mul_zero] at h; exact Nat.lt_irrefl _ h)
      have l := Nat.mul_lt_mul_of_pos_right hp.gt hr
      rw [Nat.one_mul] at l
      obtain ⟨n,k,e,hk⟩ := ih r l hr
      exact ⟨n+1,k,by rw [e,Nat.pow_succ,Nat.mul_comm (p^n) p,Nat.mul_assoc],hk⟩
    · exact ⟨0,m,by simp,d⟩

/-- For 0 < j < p^n, the adjacent coefficients at row N−1 have sum
divisible by p. Indeed j times that sum is divisible by p^n. -/
theorem row_before (hp : Prime p) (h : p^n ∣ m+1) {j : Nat} (hj : j < p^n) :
    ¬ p ∣ choose m j := by
  induction j with
  | zero =>
    rw [choose]
    intro bad
    exact (Nat.not_le_of_lt hp.gt) (Nat.le_of_dvd (by decide) bad)
  | succ j ih =>
    have k : p^n ∣ (j+1) * (choose m (j+1) + choose m j) := by
      rw [← show choose (m+1) (j+1) = _ from choose.eq_3 m j,choose_pointed]
      exact Nat.dvd_trans h (Nat.dvd_mul_right _ _)
    have a : p ∣ choose m (j+1) + choose m j := by
      by_cases e : p ∣ choose m (j+1) + choose m j
      · exact e
      · exact (Nat.not_le_of_lt hj (Nat.le_of_dvd (Nat.succ_pos _) (hp.pow_dvd k e))).elim
    intro e
    exact ih (Nat.lt_of_succ_lt hj) ((Nat.dvd_add_iff_right e).mpr a)

/-- The orbit proof works even when the cofactor m is divisible by p. -/
theorem not_dvd_scaled_choose (hp : Prime p) (n : Nat) (pm : 0 < m) :
    ¬ m*p ∣ choose (p^n*m) (p^n) := by
  have pos : 0 < p^n := Nat.pow_pos hp.pos
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.mul_pos pos pm))
  change p^n = j+1 at hj
  change p^n*m = r+1 at hr
  have k := choose_pointed r j
  rw [← hr,← hj,Nat.mul_assoc] at k
  have d : p^n ∣ r+1 := hr ▸ Nat.dvd_mul_right _ _
  rw [Nat.mul_left_cancel pos k]
  intro bad
  exact hp.row_before d (show j < p^n by rw [hj]; exact Nat.lt_succ_self _) (Nat.dvd_of_mul_dvd_mul_left pm bad)

end Prime
end Tsumugi
