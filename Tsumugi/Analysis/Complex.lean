import Tsumugi.Analysis.RealInverse
import Tsumugi.Analysis.Complete
import Tsumugi.Analysis.Modulus

/-!
# The complete complex plane

Product neighborhoods agree with the modulus criterion. Complex derivatives
test every direction. In particular conjugation is nowhere differentiable.
-/

namespace Tsumugi

namespace Real
export RealCut.LocatedCut (Close eventually_iff tendsto_iff converges_iff regularApproach
  Cauchy cauchy_atTop_iff cauchy_iff limitAlong limitAlong_graph)

def deriv (f : Real → Real) := derivWithin f (fun _ => True) description

theorem deriv_graph {f : Real → Real} {x d : Real} :
    (deriv f).Graph x d ↔ HasDerivAt f d x :=
  derivWithin_graph_iff description (regularApproach x)

end Real

namespace Complex
open RealCut.LocatedCut

theorem regularApproach (z : Complex) : RegularApproach (fun _ => True) z :=
  AdjoinI.regularApproach z (Real.regularApproach z.re)

def deriv (f : Complex → Complex) := derivWithin f (fun _ => True) description

theorem deriv_graph {f : Complex → Complex} {z d : Complex} :
    (deriv f).Graph z d ↔ HasDerivAt f d z :=
  derivWithin_graph_iff description (regularApproach z)

theorem not_hasDerivAt_conj (z d : Complex) : ¬ HasDerivAt AdjoinI.conj d z := by
  apply AdjoinI.not_hasDerivAt_conj z d (Real.regularApproach _) (Real.regularApproach _)
  intro h
  have k := (add_lt_add_left (1 : Real)).mpr zero_lt_one
  rw [add_zero, show (1 : Real) + 1 = 0 from
    (congrArg ((1 : Real) + ·) h).trans (add_neg_cancel _)] at k
  exact lt_irrefl _ (lt_trans k zero_lt_one)

theorem conj_undefined (z : Complex) : ¬ (deriv AdjoinI.conj).Defined z :=
  fun h => not_hasDerivAt_conj z _ (deriv_graph.mp ((deriv AdjoinI.conj).graph_eval z h))

theorem abs_re_le (z : Complex) : Real.abs z.re ≤ abs z := by
  apply le_of_sq_le (abs_nonneg _)
  rw [Real.abs_sq,abs_sq]
  have h := add_mono (le_refl (z.re*z.re)) (sq_nonneg z.im)
  rwa [add_zero] at h

theorem abs_im_le (z : Complex) : Real.abs z.im ≤ abs z := by
  apply le_of_sq_le (abs_nonneg _)
  rw [Real.abs_sq,abs_sq]
  have h := add_mono (sq_nonneg z.re) (le_refl (z.im*z.im))
  rwa [zero_add] at h

theorem abs_le_add (z : Complex) : abs z ≤ Real.abs z.re + Real.abs z.im := by
  have k := add_mono (Real.abs_nonneg z.re) (Real.abs_nonneg z.im)
  rw [zero_add] at k
  apply le_of_sq_le k
  rw [abs_sq,add_mul,mul_add,mul_add,Real.abs_sq,Real.abs_sq]
  have l := add_mono (le_refl (z.re*z.re))
    (mul_nonneg (Real.abs_nonneg z.re) (Real.abs_nonneg z.im))
  have r := add_mono (mul_nonneg (Real.abs_nonneg z.im) (Real.abs_nonneg z.re))
    (le_refl (z.im*z.im))
  rw [add_zero] at l
  rw [zero_add] at r
  exact add_mono l r

universe u
variable {ι : Type u} {f : ι → Complex} {F : Filter ι} {z : Complex}

theorem tendsto_iff_abs : Tendsto f F (nhds z) ↔
    ∀ e : Rational, 0 < e → F.eventually (fun i => abs (f i + -z) ≤ ofRat e) := by
  rw [AdjoinI.tendsto_iff, Real.tendsto_iff, Real.tendsto_iff]
  constructor
  · rintro ⟨h,k⟩ e he
    obtain ⟨d,hd,rfl⟩ := Rational.half_exists he
    refine F.mono ?_ (F.inter (h d hd) (k d hd))
    intro i t
    rw [ofRat_add]
    exact le_trans (abs_le_add (f i + -z)) (add_mono (Real.close_iff_abs.mp t.1)
      (Real.close_iff_abs.mp t.2))
  · intro h
    exact ⟨fun _ he => F.mono (fun i hi => Real.close_iff_abs.mpr
      (le_trans (abs_re_le (f i + -z)) hi)) (h _ he),
      fun _ he => F.mono (fun i hi => Real.close_iff_abs.mpr
      (le_trans (abs_im_le (f i + -z)) hi)) (h _ he)⟩

theorem continuousAt_abs (z : Complex) : ContinuousAt abs z := by
  apply Real.tendsto_iff.mpr
  intro e he
  refine (nhds z).mono ?_ (tendsto_iff_abs.mp (tendsto_id (nhds z)) e he)
  intro w hw
  have a := le_trans (abs_add_le z (w + -z)) (add_mono (le_refl _) hw)
  rw [add_left_comm z,add_neg_cancel,add_zero] at a
  have b := abs_add_le w (-(w + -z))
  have t (v : Complex) : abs (-v) = abs v := by
    apply sq_injective (abs_nonneg _) (abs_nonneg _)
    rw [abs_sq,abs_sq]
    change (-v.re)*(-v.re) + (-v.im)*(-v.im) = v.re*v.re + v.im*v.im
    rw [neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,neg_neg]
  rw [t,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add] at b
  exact ⟨a,le_trans b (add_mono (le_refl _) hw)⟩

def Cauchy (f : ι → Complex) (F : Filter ι) : Prop :=
  Real.Cauchy (fun i => (f i).re) F ∧ Real.Cauchy (fun i => (f i).im) F

def Cauchy.limit (h : Cauchy f F) (hF : F.NeBot) : Complex :=
  ⟨h.1.limit hF,h.2.limit hF⟩

theorem Cauchy.tendsto (h : Cauchy f F) (hF : F.NeBot) :
    Tendsto f F (nhds (h.limit hF)) :=
  AdjoinI.tendsto_iff.mpr ⟨h.1.tendsto hF,h.2.tendsto hF⟩

theorem cauchy_iff (hF : F.NeBot) : Cauchy f F ↔ ∃ z, Tendsto f F (nhds z) :=
  ⟨fun h => ⟨_,h.tendsto hF⟩,fun ⟨_,h⟩ =>
    ⟨cauchy_of_tendsto (AdjoinI.tendsto_iff.mp h).1,cauchy_of_tendsto (AdjoinI.tendsto_iff.mp h).2⟩⟩

end Complex
end Tsumugi

namespace Tsumugi.Complex

theorem continuousAt_reciprocal {z : Complex} (h : Apart z) : reciprocal.ContinuousAt z h := by
  intro p hp
  change (nhds (z.conj * ofReal (RealCut.LocatedCut.inv z.normSq (.inl h)))).eventually p at hp
  obtain ⟨_,_,hu,hv,k⟩ := ContinuousMul.mul hp
  have m := AdjoinI.continuousAt_ofScalar (RealCut.LocatedCut.inv z.normSq (.inl h)) hv
  have n := AdjoinI.continuousAt_normSq z
    (Real.continuousAt_reciprocal (x := z.normSq) (.inl h) m)
  refine (nhds z).mono ?_ ((nhds z).inter (AdjoinI.continuousAt_conj z hu) n)
  rintro w ⟨hw,ha,ht⟩
  have ha' : Apart w :=
    Or.resolve_right ha fun e => Real.lt_irrefl _ (RealCut.LocatedCut.lt_of_le_of_lt (normSq_nonneg w) e)
  exact ⟨ha',k _ _ hw ht⟩

theorem hasDerivAt_reciprocal {z : Complex} (h : Apart z) :
    reciprocal.HasDerivAt (-(inv z h * inv z h)) z h :=
  (continuousAt_reciprocal h).hasDerivAt_reciprocal mul_inv

end Tsumugi.Complex
