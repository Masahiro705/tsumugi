import Tsumugi.Order.WellFounded

/-! Least positive periods with propositional tests. This induction stays
in Prop and works both for divisibility and for powers of a group element. -/
namespace Tsumugi
@[elab_as_elim]
theorem natStrongInduction {motive : Nat → Prop} (n : Nat)
    (ind : ∀ n, (∀ i, i < n → motive i) → motive n) : motive n :=
  WellFounded.inductionProp Nat.lt_wfRel.wf n ind

namespace Period
variable {P : Nat → Prop} {n d : Nat}

theorem first (test : ∀ i, P i ∨ ¬ P i) (n : Nat) :
    (∃ d, 0 < d ∧ P d ∧ ∀ j, 0 < j → P j → d ≤ j) ∨
    ∀ i, 0 < i → i ≤ n → ¬ P i := by
  induction n with
  | zero => exact .inr fun i h k => (Nat.not_le_of_lt h k).elim
  | succ n ih =>
    rcases ih with h | k
    · exact .inl h
    rcases test (n+1) with a | a
    · exact .inl ⟨n+1,Nat.succ_pos _,a,fun i hi t =>
        Nat.lt_of_not_ge (fun l => k i hi l t)⟩
    · refine .inr fun i hi t v => ?_
      rcases Nat.eq_or_lt_of_le t with rfl | h
      · exact a v
      · exact k _ hi (Nat.le_of_lt_succ h) v

theorem divides (hd : 0 < d) (least : ∀ i, 0 < i → P i → d ≤ i)
    (step : ∀ i, P (i+d) → P i) (hn : P n) : d ∣ n := by
  induction n using natStrongInduction with
  | ind n ih =>
    cases n with
    | zero => exact Nat.dvd_zero _
    | succ n =>
      have le := least _ (Nat.succ_pos _) hn
      have e := Nat.sub_add_cancel le
      have k := ih _ (Nat.sub_lt (Nat.succ_pos _) hd) (step _ (e.symm ▸ hn))
      have v := Nat.dvd_add k (Nat.dvd_refl _)
      rwa [e] at v

end Period
end Tsumugi
