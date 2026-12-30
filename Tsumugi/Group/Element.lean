import Tsumugi.Group.Counting

/-!
# Generated subgroups and finite element order

Infinite-order elements have no positive period. No number stands for
infinity. All arguments work inside any given finite subgroup.
-/
namespace Tsumugi
universe u
variable {G : Type u} [Group G] {x : G} {d n : Nat}
namespace Subgroup
def generated (s : G → Prop) : Subgroup G where
  carrier x := ∀ H : Subgroup G, (∀ y, s y → y ∈ H) → x ∈ H
  one_mem H _ := H.one_mem
  mul_mem h k H u := H.mul_mem (h H u) (k H u)
  inv_mem h H u := H.inv_mem (h H u)

theorem generated_le {s : G → Prop} {H : Subgroup G} :
    generated s ≤ H ↔ ∀ y, s y → y ∈ H :=
  ⟨fun h y hy => h (show y ∈ generated s from fun _ k => k y hy),
   fun h _ hy => hy H h⟩

def cyclic (x : G) := generated (· = x)
theorem mem_cyclic (x : G) : x ∈ cyclic x := fun _ h => h x rfl
theorem cyclic_le {H : Subgroup G} (h : x ∈ H) : cyclic x ≤ H :=
  generated_le.mpr fun _ e => e.symm ▸ h
end Subgroup

namespace Group
def pow (x : G) : Nat → G
  | 0 => 1
  | n+1 => pow x n * x

theorem pow_one (x : G) : pow x 1 = x := one_mul _
theorem pow_add (x : G) (a b : Nat) : pow x (a+b) = pow x a * pow x b := by
  induction b with
  | zero => exact (mul_one _).symm
  | succ b ih => rw [Nat.add_succ,pow,ih,pow.eq_2 x b,mul_assoc]

theorem pow_mem {H : Subgroup G} (h : x ∈ H) (n : Nat) : pow x n ∈ H := by
  induction n with
  | zero => exact H.one_mem
  | succ _ ih => exact H.mul_mem ih h

structure HasPeriod (x : G) (d : Nat) : Prop where
  pos : 0 < d
  eq : pow x d = 1
  least : ∀ j, 0 < j → pow x j = 1 → d ≤ j

theorem HasPeriod.unique (h : HasPeriod x d) (k : HasPeriod x n) : d = n :=
  Nat.le_antisymm (h.least _ k.pos k.eq) (k.least _ h.pos h.eq)

theorem HasPeriod.iff_dvd (h : HasPeriod x d) (n : Nat) : pow x n = 1 ↔ d ∣ n := by
  constructor
  · apply Period.divides (P := fun i => pow x i = 1) h.pos h.least
    intro i e
    rwa [pow_add,h.eq,mul_one] at e
  · rintro ⟨r,rfl⟩
    induction r with
    | zero => rfl
    | succ r ih => rw [Nat.mul_succ,pow_add,ih,h.eq,one_mul]

private theorem segment (n : Nat) : HasSize (fun i => i < n) n := by
  induction n with
  | zero => exact HasSize.empty fun _ => Nat.not_lt_zero _
  | succ n ih =>
    refine (ih.insert (x := n) (Nat.lt_irrefl n)).congr fun i => ?_
    exact ⟨fun h => Nat.lt_succ_iff.mpr
      (h.elim Nat.le_of_eq Nat.le_of_lt),fun h => Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp h)⟩

private theorem powers_injective (x : G) (n : Nat)
    (h : ∀ k, 0 < k → k < n → pow x k ≠ 1) :
    ∀ i, i < n → ∀ j, j < n → pow x i = pow x j → i = j := by
  have test {a b : Nat} (hb : b < n) (e : pow x a = pow x b) : b ≤ a := by
    apply Nat.le_of_not_gt
    intro l
    refine h (b-a) (Nat.sub_pos_of_lt l) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb) ?_
    apply cancel (x := pow x a)
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt l),mul_one,e]
  exact fun _ hi _ hj e => Nat.le_antisymm (test hi e.symm) (test hj e)

theorem period_in {H : Subgroup G} (size : HasSize H.carrier n) (hx : x ∈ H) :
    ∃ d, HasPeriod x d := by
  rcases Period.first (P := fun i => pow x i = 1)
      (fun i => size.eq_cases (pow_mem hx i) H.one_mem) n with ⟨d,t⟩ | no
  · exact ⟨d,t.1,t.2.1,t.2.2⟩
  · have k := (segment (n+1)).map (pow x)
      (powers_injective x _ (fun _ a b => no _ a (Nat.le_of_lt_succ b)))
    have bad := k.le size (by rintro _ ⟨i,_,rfl⟩; exact pow_mem hx i)
    exact (Nat.not_succ_le_self n bad).elim

private def positivePowers (h : HasPeriod x d) : Subgroup G where
  carrier y := ∃ k, pow x k = y
  one_mem := ⟨0,rfl⟩
  mul_mem := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨_,pow_add x a b⟩
  inv_mem := by
    rintro _ ⟨k,rfl⟩
    have l := Nat.le_mul_of_pos_left k h.pos
    refine ⟨d*k-k,?_⟩
    apply cancel (x := pow x k)
    rw [← pow_add,Nat.add_sub_of_le l,mul_inv]
    exact (h.iff_dvd _).mpr (Nat.dvd_mul_right _ _)

theorem HasPeriod.cyclic_size (h : HasPeriod x d) : HasSize (Subgroup.cyclic x).carrier d := by
  have k := (segment d).map (pow x) (powers_injective x d
    (fun i hi l e => Nat.not_le_of_lt l (h.least i hi e)))
  refine k.congr ?_
  intro y
  constructor
  · rintro ⟨i,_,rfl⟩
    exact pow_mem (Subgroup.mem_cyclic _) i
  · intro hy
    have l := Subgroup.cyclic_le (H := positivePowers h) (x := x) ⟨1,pow_one _⟩ hy
    obtain ⟨i,rfl⟩ := l
    refine ⟨i % d,Nat.mod_lt _ h.pos,?_⟩
    have e := pow_add x (i % d) (d*(i/d))
    rw [Nat.mod_add_div,(h.iff_dvd _).mpr (Nat.dvd_mul_right _ _),mul_one] at e
    exact e.symm

theorem HasPeriod.dvd_order (h : HasPeriod x d) {H : Subgroup G}
    (k : HasSize H.carrier n) (hx : x ∈ H) : d ∣ n :=
  Subgroup.dvd_of_le h.cyclic_size k (Subgroup.cyclic_le hx)

theorem pow_order (g : HasOrder G n) (x : G) : pow x n = 1 := by
  obtain ⟨d,h⟩ := period_in (Subgroup.order_top g) (x := x) trivial
  exact (h.iff_dvd _).mpr (Subgroup.order_dvd g h.cyclic_size)
end Group
end Tsumugi
