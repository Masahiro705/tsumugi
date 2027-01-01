import Tsumugi.RCLike.FiniteRigid

/-! The modulus must be positive. The scoped instance uses ordinary Fin arithmetic. -/
namespace Tsumugi.RCLike.RealPartRigid

scoped instance residueRing (n : Nat) [NeZero n] : CommRing (Fin n) where
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (- ·)
  add_assoc := Lean.Grind.Fin.add_assoc
  add_comm := Lean.Grind.Fin.add_comm
  zero_add := Fin.zero_add
  neg_add_cancel := Lean.Grind.Fin.neg_add_cancel
  mul_assoc := Fin.mul_assoc
  mul_comm := Fin.mul_comm
  mul_add := Lean.Grind.Fin.left_distrib
  add_mul a b c := by rw [Fin.mul_comm, Lean.Grind.Fin.left_distrib, Fin.mul_comm c, Fin.mul_comm c]
  one_mul := Fin.one_mul
  mul_one := Fin.mul_one
  zero_mul := Fin.zero_mul
  mul_zero := Fin.mul_zero

variable {n : Nat} [NeZero n]

theorem double_zero_cases (a : Fin n) (ha : a+a = 0) :
    a = 0 ∨ 2*a.val = n := by
  have t : (2*a.val) % n = 0 := by
    rw [Nat.two_mul]
    exact congrArg Fin.val ha
  rcases Nat.lt_or_ge (2*a.val) n with l | l
  · left
    rw [Nat.mod_eq_of_lt l,Nat.two_mul] at t
    exact Fin.ext (Nat.eq_zero_of_add_eq_zero_right t)
  · right
    have lt : 2*a.val < n+n := by rw [Nat.two_mul]; exact Nat.add_lt_add a.isLt a.isLt
    have lt' : 2*a.val-n < n := Nat.sub_lt_left_of_lt_add l lt
    rw [Nat.mod_eq_sub_mod l,Nat.mod_eq_of_lt lt'] at t
    exact Nat.le_antisymm (Nat.le_of_sub_eq_zero t) l

theorem residue_iff (n : Nat) [NeZero n] : RealPartRigid (Fin n) ↔ ¬ 4 ∣ n := by
  rw [iff_idempotent (HasOrder.fin n)]
  constructor
  · intro h d
    obtain ⟨k,hk⟩ := d
    have l : 2*k < n := by
      rw [hk]
      exact Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pos_of_ne_zero
        (fun z => NeZero.ne n (by rw [hk,z,Nat.mul_zero])))
    let a : Fin n := ⟨2*k,l⟩
    have ha : a+a = 0 := by
      apply Fin.ext
      change (2*k+2*k)%n = 0
      rw [← Nat.add_mul,show 2+2=4 from rfl,← hk,Nat.mod_self]
    have sq : a*a = 0 := by
      apply Fin.ext
      change (2*k*(2*k))%n = 0
      rw [Nat.mul_mul_mul_comm,show 2*2=4 from rfl,← Nat.mul_assoc,← hk,Nat.mul_mod_right]
    have z : 2*k = 0 := congrArg Fin.val ((h a ha).symm.trans sq)
    exact NeZero.ne n (by rw [hk,show 4=2*2 from rfl,Nat.mul_assoc,z,Nat.mul_zero])
  · intro nd a ha
    rcases double_zero_cases a ha with z | t
    · rw [z,zero_mul]
    have odd : a.val % 2 = 1 := by
      apply Nat.mod_two_ne_zero.mp
      intro eq
      obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero eq
      exact nd ⟨k,by rw [← t,hk,← Nat.mul_assoc]⟩
    have dec := Nat.mod_add_div a.val 2
    rw [odd] at dec
    have e : a.val*a.val = a.val + n*(a.val/2) := by
      calc
        _ = (1+2*(a.val/2))*a.val := congrArg (· * a.val) dec.symm
        _ = _ := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm 2,t]
    apply Fin.ext
    rw [Fin.val_mul,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a.isLt]

end Tsumugi.RCLike.RealPartRigid
