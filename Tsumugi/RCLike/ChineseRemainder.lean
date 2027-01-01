import Tsumugi.RCLike.Scalar

/-! Finite families of quotient maps. Pairwise comaximality means that
one can lift (1,0) for each ordered pair. The simultaneous lift is unique
when the intersection of the kernels is zero. -/
namespace Tsumugi.RCLike.ScalarMap

universe u v w
variable {R : Type u} [CommRing R] {n : Nat} {S : Fin n → Type v}
    [∀ i, CommRing (S i)]

private theorem separate {A : Type w} [CommRing A] (g : ScalarMap R A)
    (f : ∀ i, ScalarMap R (S i)) (sep : ∀ i, ∃ x, g x = 1 ∧ f i x = 0) :
    ∃ x, g x = 1 ∧ ∀ i, f i x = 0 := by
  induction n with
  | zero => exact ⟨1,g.map_one,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,ha,za⟩ := sep 0
    obtain ⟨b,hb,zb⟩ := ih (S := fun i => S i.succ) (fun i => f i.succ) (fun i => sep i.succ)
    refine ⟨a*b,by rw [g.map_mul,ha,hb,one_mul],Fin.forall_fin_succ.mpr ⟨?_,?_⟩⟩
    · rw [(f 0).map_mul,za,zero_mul]
    · intro i
      rw [(f i.succ).map_mul,zb,mul_zero]

theorem chineseRemainder (f : ∀ i, ScalarMap R (S i))
    (onto : ∀ i, Function.Surjective (f i))
    (sep : ∀ i j, i ≠ j → ∃ x, f i x = 1 ∧ f j x = 0)
    (y : ∀ i, S i) : ∃ x, ∀ i, f i x = y i := by
  induction n with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih (S := fun i => S i.succ) (fun i => f i.succ) (fun i => onto i.succ)
      (fun i j ne => sep i.succ j.succ (fun e => ne (Fin.succ_inj.mp e))) (fun i => y i.succ)
    obtain ⟨b,hb⟩ := onto 0 (y 0 + -(f 0 a))
    obtain ⟨c,hc,hz⟩ := separate (S := fun i : Fin n => S i.succ) (f 0)
      (fun i => f i.succ) (fun i => sep 0 i.succ (fun e => i.succ_ne_zero e.symm))
    refine ⟨c*b+a,Fin.forall_fin_succ.mpr ⟨?_,?_⟩⟩
    · rw [(f 0).map_add,(f 0).map_mul,hc,hb,one_mul,add_assoc,neg_add_cancel,add_zero]
    · intro i
      rw [(f i.succ).map_add,(f i.succ).map_mul,hz,zero_mul,zero_add,ha]

theorem chineseRemainder_unique (f : ∀ i, ScalarMap R (S i))
    (onto : ∀ i, Function.Surjective (f i))
    (sep : ∀ i j, i ≠ j → ∃ x, f i x = 1 ∧ f j x = 0)
    (ker : ∀ x, (∀ i, f i x = 0) → x = 0)
    (y : ∀ i, S i) : HasUnique (fun x => ∀ i, f i x = y i) := by
  refine ⟨chineseRemainder f onto sep y,?_⟩
  intro x z hx hz
  apply (add_neg_eq_zero_iff x z).mp
  apply ker
  intro i
  rw [(f i).map_add,(f i).map_neg,hx,hz,add_neg_cancel]

end Tsumugi.RCLike.ScalarMap
