import Tsumugi.Analysis.RealInverse

/-! Closed intervals, clamping and one-sided approaches on the real line. -/

namespace Tsumugi.Real
open RealCut.LocatedCut

def Icc (a b x : Real) : Prop := a ≤ x ∧ x ≤ b

variable {a b x : Real}

theorem Icc.convex (a b : Real) : ∀ u, Icc a b u → ∀ v, Icc a b v →
    ∀ t, u ≤ t → t ≤ v → Icc a b t :=
  fun _ hu _ hv _ l r => ⟨le_trans hu.1 l,le_trans r hv.2⟩

def clamp (a b x : Real) : Real := sup2 a (-sup2 (-b) (-x))

theorem clamp_mem (hab : a ≤ b) (x : Real) : Icc a b (clamp a b x) := by
  refine ⟨le_sup2_left _ _,sup2_le hab ?_⟩
  have k := neg_antitone (le_sup2_left (-b) (-x))
  rwa [neg_neg] at k

theorem clamp_eq (hx : Icc a b x) : clamp a b x = x := by
  have k := le_antisymm (sup2_le (neg_antitone hx.2) (le_refl _))
    (le_sup2_right (-b) (-x))
  rw [clamp,k,neg_neg]
  exact le_antisymm (sup2_le hx.1 (le_refl _)) (le_sup2_right _ _)

theorem regularApproach_left (x : Real) : RegularApproach (fun y => y < x) x := by
  intro p hp
  have h := ContinuousNeg.neg (x := -x)
    (show (nhds (- -x)).eventually (fun y => (y < x ∧
      Function.Injective (fun z => (y + -x) * z)) → p y) by
      rw [neg_neg]
      exact hp)
  obtain ⟨y,hy,lt,c⟩ := RegularApproach.exists_mem (regularApproach_right (-x)) h
  have u := (add_lt_add_left x).mpr lt
  rw [add_neg_cancel] at u
  have l := (add_lt_add_right (-y)).mpr u
  rw [zero_add,add_assoc,add_neg_cancel,add_zero] at l
  refine ⟨-y,hy ⟨l,?_⟩⟩
  intro r s e
  apply c
  have t := congrArg Neg.neg e
  dsimp only at t
  rw [← neg_mul,← neg_mul,neg_add,neg_neg] at t
  exact t

theorem regularApproach_Icc (hab : a < b) (hx : Icc a b x) : RegularApproach (Icc a b) x := by
  intro p hp
  have h := Filter.eventually_within.mp hp
  rcases lt_cotransitive hab x with ax | xb
  · have ha := eventually_lt (tendsto_const (nhds x) a) (tendsto_id (nhds x)) ax
    obtain ⟨y,⟨k,l⟩,hy,c⟩ := RegularApproach.exists_mem (regularApproach_left x) ((nhds x).inter h ha)
    exact ⟨y,k ⟨⟨le_of_lt l,le_trans (le_of_lt hy) hx.2⟩,c⟩⟩
  · have hb := eventually_lt (tendsto_id (nhds x)) (tendsto_const (nhds x) b) xb
    obtain ⟨y,⟨k,l⟩,hy,c⟩ := RegularApproach.exists_mem (regularApproach_right x) ((nhds x).inter h hb)
    exact ⟨y,k ⟨⟨le_trans hx.1 (le_of_lt hy),le_of_lt l⟩,c⟩⟩

end Tsumugi.Real
