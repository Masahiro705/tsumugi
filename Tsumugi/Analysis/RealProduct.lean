import Tsumugi.Analysis.RealTopology
import Tsumugi.Algebra.RealCuts.Product
import Tsumugi.Analysis.CalculusBasic

/-!
# Joint continuity of multiplication

Control the two terms in the difference of products by a rational
bound on the factors. Stability of ≤ lets us prove the estimate for
both signs without deciding the sign of a real.
-/

namespace Tsumugi.RealCut.LocatedCut
variable {x y z : Real} {e r : Rational}

theorem close_zero_iff : Close r z 0 ↔ z ≤ ofRat r ∧ -z ≤ ofRat r := by
  unfold Close
  rw [zero_add, ← add_le_add_left (-z) (x := 0), add_zero, neg_add_cancel_left]

theorem exists_bound (x : Real) : ∃ r : Rational, 0 < r ∧ Close r x 0 := by
  obtain ⟨r,hr⟩ := (sup2 (sup2 x (-x)) 1).val.proper
  have h := le_ofRat.mpr hr
  have hx := le_trans (le_sup2_left _ _) h
  have ho := ofRat_le.mp (le_trans (le_sup2_right _ _) h)
  exact ⟨r,Rational.lt_of_lt_of_le (by decide : (0 : Rational) < 1) ho,
    close_zero_iff.mpr ⟨le_trans (le_sup2_left _ _) hx,le_trans (le_sup2_right _ _) hx⟩⟩

private theorem mul_bound_pos (hx : x ≤ y + ofRat e) (he : 0 ≤ e)
    (hz : 0 ≤ z) (hr : z ≤ ofRat r) : z*x ≤ z*y + ofRat (e*r) := by
  have h := mul_le_mul_of_nonneg_left hx hz
  rw [mul_add, mul_comm z (ofRat e)] at h
  rw [ofRat_mul]
  exact le_trans h (add_mono (le_refl _) (mul_le_mul_of_nonneg_left hr (ofRat_le.mpr he)))

private theorem mul_bound (h : Close e x y) (he : 0 ≤ e) (k : Close r z 0) :
    z*x ≤ z*y + ofRat (e*r) := by
  apply le_of_not_lt
  intro bad
  have hn : z ≤ 0 := le_of_not_lt fun hp => lt_irrefl _ (lt_of_lt_of_le bad
    (mul_bound_pos h.1 he (le_of_lt hp) (close_zero_iff.mp k).1))
  have hu := neg_antitone hn
  rw [neg_zero] at hu
  have t := mul_bound_pos h.neg.1 he hu (close_zero_iff.mp k).2
  rw [neg_mul, mul_neg, neg_neg, neg_mul, mul_neg, neg_neg] at t
  exact lt_irrefl _ (lt_of_lt_of_le bad t)

theorem Close.mul_left (h : Close e x y) (he : 0 ≤ e) (k : Close r z 0) :
    Close (e*r) (z*x) (z*y) := ⟨mul_bound h he k,mul_bound h.symm he k⟩

theorem exists_scale (he : 0 < e) (hr : 0 < r) :
    ∃ d : Rational, 0 < d ∧ d*r = e := by
  let d := quotient e r (Ne.symm (Rational.lt_iff.mp hr).2)
  have t : d*r = e := quotient_mul _ _ _
  refine ⟨d,?_,t⟩
  intro k
  have h := Rational.mul_le_mul_of_nonneg_left k (Rational.lt_iff.mp hr).1
  rw [mul_zero, mul_comm, t] at h
  exact he h

instance : ContinuousMul Real where
  mul := by
    rintro x y p ⟨e,he,hp⟩
    obtain ⟨d,hd,rfl⟩ := Rational.half_exists he
    obtain ⟨r,hr,hx⟩ := exists_bound x
    obtain ⟨s,hs,hy⟩ := exists_bound y
    have hsp := (Rational.add_lt_add_left (1 : Rational)).mpr hs
    rw [add_zero] at hsp
    obtain ⟨u,hu,eu⟩ := exists_scale hd
      (Rational.lt_trans (by decide : (0 : Rational) < 1) hsp)
    obtain ⟨v,hv,ev⟩ := exists_scale hd hr
    refine ⟨_,_,eventually_close x hu,
      (nhds y).inter (eventually_close y hv) (eventually_close y (by decide : (0 : Rational) < 1)),
      ?_⟩
    rintro a b ha ⟨hb,hb'⟩
    have p₁ := ha.mul_left (Rational.lt_iff.mp hu).1 (hb'.trans hy)
    have p₂ := hb.mul_left (Rational.lt_iff.mp hv).1 hx
    rw [eu, mul_comm b a, mul_comm b x] at p₁
    rw [ev] at p₂
    exact hp _ (p₁.trans p₂)

/-- A rational increment suffices. No global field structure is needed. -/
theorem regularApproach_right (x : Real) : RegularApproach (fun y => x < y) x := by
  intro p hp
  obtain ⟨e,he,h⟩ := eventually_iff.mp hp
  have hpos : x < x + ofRat e := by
    have t := (add_lt_add_left x).mpr (ofRat_lt.mpr he)
    rwa [ofRat_zero, add_zero] at t
  have k := le_of_lt hpos
  refine ⟨x + ofRat e,h _ ⟨le_refl _, le_trans k
    (le_trans (le_refl _) ((add_le_add_right _).mpr k))⟩ ⟨hpos,?_⟩⟩
  rw [add_comm x, add_assoc, add_neg_cancel, add_zero]
  have t : ofRat (Field.inv e (Ne.symm (Rational.lt_iff.mp he).2)) * ofRat e = 1 := by
    rw [← ofRat_mul, inv_mul_cancel, ofRat_one]
  intro a b hab
  have eq := congrArg (fun r => ofRat (Field.inv e (Ne.symm (Rational.lt_iff.mp he).2))*r) hab
  dsimp only at eq
  rwa [← mul_assoc, ← mul_assoc, t, one_mul, one_mul] at eq

theorem regularApproach (x : Real) : RegularApproach (fun _ => True) x := by
  intro p hp
  exact regularApproach_right x ((nhds x).mono (fun _ h k => h ⟨trivial,k.2⟩) hp)

end Tsumugi.RealCut.LocatedCut
