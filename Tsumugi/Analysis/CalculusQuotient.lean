import Tsumugi.Analysis.CalculusRules

/-!
# Difference quotients and reciprocal functions

A difference quotient is only evaluated when its denominator is nonzero.
Our reverse implication uses a local case split at the base point.
The forward implication needs no such test.

The reciprocal rule below uses a continuous local inverse *at the given
point*. It does not posit a total inversion function or prescribe a value
at zero.
-/

namespace Tsumugi
universe u

section Quotient
variable {K : Type u} [Field K] [Neighborhood K] {f : K → K} {a x : K} {s : K → Prop}

/-- The puncture is a proof argument to the quotient. -/
def HasSlopeLimitWithinAt (f : K → K) (a : K) (s : K → Prop) (x : K) : Prop :=
  ∀ ⦃p : K → Prop⦄, (nhds a).eventually p →
    ((nhds x).within s).eventually fun y => ∀ h : y + -x ≠ 0,
      p (quotient (f y + -f x) (y + -x) h)

theorem HasDerivWithinAt.slopeLimit (hf : HasDerivWithinAt f a s x) :
    HasSlopeLimitWithinAt f a s x := by
  intro p hp
  refine ((nhds x).within s).mono ?_ (hf hp)
  rintro y ⟨m,hm,e⟩ h
  have eq : quotient (f y + -f x) (y + -x) h = m :=
    (quotient_eq_iff _ _ h _).mpr (by rw [e, add_comm (f x), add_assoc, add_neg_cancel, add_zero])
  rw [eq]
  exact hm

theorem HasSlopeLimitWithinAt.hasDerivWithinAt (hf : HasSlopeLimitWithinAt f a s x)
    (splitAt : ((nhds x).within s).eventually fun y => y = x ∨ y ≠ x) :
    HasDerivWithinAt f a s x := by
  intro p hp
  refine ((nhds x).within s).mono ?_ (((nhds x).within s).inter (hf hp) splitAt)
  rintro y ⟨h, rfl | hne⟩
  · exact ⟨a, Neighborhood.pure hp, by rw [add_neg_cancel, zero_mul, add_zero]⟩
  · have hd : y + -x ≠ 0 := fun e => hne ((add_neg_eq_zero_iff y x).mp e)
    refine ⟨_, h hd, ?_⟩
    rw [(quotient_eq_iff _ _ hd _).mp rfl, add_left_comm (f x), add_neg_cancel, add_zero]

theorem hasDerivWithinAt_iff_slopeLimit [ZeroCases K] :
    HasDerivWithinAt f a s x ↔ HasSlopeLimitWithinAt f a s x := by
  refine ⟨HasDerivWithinAt.slopeLimit, fun h => h.hasDerivWithinAt ?_⟩
  refine ((nhds x).within s).mono ?_ (Filter.univ _)
  intro y _
  exact (ZeroCases.cases_zero (y + -x)).imp (add_neg_eq_zero_iff y x).mp
    (fun hn e => hn ((add_neg_eq_zero_iff y x).mpr e))

/-- With a local equality test we can actually produce the factor. Its
value at the base point is specified separately from every quotient. -/
def slopeExtension (f : K → K) (a x : K) (test : ∀ y, Decidable (y = x)) (y : K) : K :=
  letI := test y
  if h : y = x then a else
    quotient (f y + -f x) (y + -x) (fun e => h ((add_neg_eq_zero_iff y x).mp e))

omit [Neighborhood K] in
theorem slopeExtension_self (test : ∀ y, Decidable (y = x)) :
    slopeExtension f a x test x = a := by
  unfold slopeExtension
  rw [dite_eq_left rfl]

omit [Neighborhood K] in
theorem slopeExtension_factor (test : ∀ y, Decidable (y = x)) (y : K) :
    f y = f x + (y + -x) * slopeExtension f a x test y := by
  letI := test y
  by_cases h : y = x
  · rw [h, add_neg_cancel, zero_mul, add_zero]
  · unfold slopeExtension
    rw [dite_eq_right h, (quotient_eq_iff _ _ _ _).mp rfl, add_left_comm (f x), add_neg_cancel, add_zero]

theorem HasDerivWithinAt.continuous_slopeExtension (hf : HasDerivWithinAt f a s x)
    (test : ∀ y, Decidable (y = x)) : ContinuousWithinAt (slopeExtension f a x test) s x := by
  intro p hp
  rw [slopeExtension_self] at hp
  refine ((nhds x).within s).mono ?_ (hf.slopeLimit hp)
  intro y hy
  letI := test y
  by_cases h : y = x
  · rw [h, slopeExtension_self]
    exact Neighborhood.pure hp
  · unfold slopeExtension
    rw [dite_eq_right h]
    exact hy _

/-- Standard continuous factorization on a field. The test compares only
against x, and the witness is explicit. The reverse direction works over
any commutative ring by `HasDerivWithinAt.of_factor`. -/
theorem hasDerivWithinAt_iff_factor (test : ∀ y, Decidable (y = x)) :
    HasDerivWithinAt f a s x ↔
      ∃ m : K → K, m x = a ∧ ContinuousWithinAt m s x ∧
        ∀ y, f y = f x + (y + -x) * m y := by
  constructor
  · intro h
    exact ⟨slopeExtension f a x test, slopeExtension_self test,
      h.continuous_slopeExtension test, slopeExtension_factor test⟩
  · rintro ⟨m,rfl,h,k⟩
    exact HasDerivWithinAt.of_factor h (Filter.mono _ (fun y _ => k y) (Filter.univ _))

end Quotient

section Reciprocal
variable {R : Type u} [CommRing R]

theorem reciprocal_increment {u v r t d m : R} (e : v = u+d*m)
    (h : u*r = 1) (k : v*t = 1) :
    t = r + d * (-(m*t*r)) := by
  have eq : t + d*(m*t*r) = r := by
    calc
      t + d*(m*t*r) = (u*r)*t + d*(m*t*r) := by rw [h, one_mul]
      _ = ((u+d*m)*t)*r := by
        rw [add_mul, add_mul, mul_assoc u, mul_comm r t, mul_assoc u,
          mul_assoc d, mul_assoc d]
      _ = r := by rw [← e, k, one_mul]
  rw [mul_neg]
  apply add_right_cancel (a := d*(m*t*r))
  rw [eq, add_assoc, neg_add_cancel, add_zero]

variable [Neighborhood R] [ContinuousMul R] [ContinuousNeg R]
  {f g : R → R} {a x : R} {s : R → Prop}

/-- Differentiate a continuous reciprocal on its actual domain. Its value at
the base point must also be a reciprocal, even at a boundary point. -/
theorem HasDerivWithinAt.reciprocal (hf : HasDerivWithinAt f a s x)
    (hg : ContinuousWithinAt g s x) (h : f x * g x = 1)
    (k : ((nhds x).within s).eventually fun y => f y * g y = 1) :
    HasDerivWithinAt g (-(a*g x*g x)) s x := by
  intro p hp
  obtain ⟨_,_,ht,hr,hout⟩ := ContinuousMul.mul (ContinuousNeg.neg hp)
  obtain ⟨_,_,ha,hg₀,hin⟩ := ContinuousMul.mul ht
  let F := (nhds x).within s
  refine F.mono ?_ (F.inter (hf ha) (F.inter (hg hg₀) k))
  rintro y ⟨⟨m,hm,e⟩,hy,hk⟩
  exact ⟨-(m*g y*g x), hout _ _ (hin _ _ hm hy) (Neighborhood.pure hr), reciprocal_increment e h hk⟩

end Reciprocal
end Tsumugi
