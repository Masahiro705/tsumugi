import Tsumugi.Analysis.Complex
import Tsumugi.Analysis.Primitive

/-! A continuous function with incompatible one-sided derivatives. -/

namespace Tsumugi.Real
open RealCut.LocatedCut

theorem abs_zero : abs 0 = 0 := abs_of_nonneg (le_refl _)

theorem abs_of_nonpos {x : Real} (h : x ≤ 0) : abs x = -x := by
  have t := neg_antitone h
  rw [neg_zero] at t
  rw [← abs_neg x,abs_of_nonneg t]

theorem abs_close {x y : Real} {e : Rational} (h : Close e x y) : Close e (abs x) (abs y) := by
  have k {a b : Real} (t : Close e a b) : abs a ≤ abs b + ofRat e := by
    have l := le_trans (abs_add_le b (a + -b)) (add_mono (le_refl _) (close_iff_abs.mp t))
    rwa [add_left_comm b,add_neg_cancel,add_zero] at l
  exact ⟨k h,k h.symm⟩

theorem uniformContinuousOn_abs (s : Real → Prop) : UniformContinuousOn abs s :=
  fun e he => ⟨e,he,fun _ _ _ _ h => abs_close h⟩

theorem continuousAt_abs (x : Real) : ContinuousAt abs x :=
  tendsto_iff.mpr fun _ he => (nhds x).mono (fun _ h => abs_close h) (eventually_close x he)

theorem hasDerivWithinAt_abs_right :
    HasDerivWithinAt abs 1 (fun y => 0 < y) 0 :=
  (hasDerivWithinAt_id _ _).congr abs_zero.symm
    ((nhds (0 : Real)).mono (fun _ _ h => (abs_of_nonneg (le_of_lt h)).symm) (nhds _).univ)

theorem hasDerivWithinAt_abs_left :
    HasDerivWithinAt abs (-1) (fun y => y < 0) 0 :=
  (hasDerivWithinAt_id _ _).neg.congr (neg_zero.trans abs_zero.symm)
    ((nhds (0 : Real)).mono (fun _ _ h => (abs_of_nonpos (le_of_lt h)).symm) (nhds _).univ)

theorem not_hasDerivAt_abs_zero (d : Real) : ¬ HasDerivAt abs d 0 := by
  intro h
  have r := hasDerivWithinAt_abs_right.unique (h.within _) (regularApproach_right 0)
  have l := hasDerivWithinAt_abs_left.unique (h.within _) (regularApproach_left 0)
  have t := (add_lt_add_left (1 : Real)).mpr zero_lt_one
  rw [add_zero,show (1 : Real) + 1 = 0 from
    (congrArg ((1 : Real) + ·) (r.trans l.symm)).trans (add_neg_cancel _)] at t
  exact lt_irrefl _ (lt_trans t zero_lt_one)

theorem deriv_abs_undefined : ¬ (deriv abs).Defined 0 :=
  fun h => not_hasDerivAt_abs_zero _ (deriv_graph.mp ((deriv abs).graph_eval 0 h))

end Tsumugi.Real
