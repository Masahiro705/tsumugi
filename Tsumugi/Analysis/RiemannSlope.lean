import Tsumugi.Analysis.RiemannReal

/-!
# Recovering a slope when the increment might vanish

For an integral primitive, division by y−x works when x and y are
apart. If they are equal, use f(x). A located real need not come
with that case split. Instead construct one cut from bounds valid in
all three cases, and use continuity to show the cut is located.
-/

namespace Tsumugi.RealCut.LocatedCut

/-- A real agreeing with every possible witness exists provided
the specification is doubly negated inhabited and has arbitrarily tight
enclosures. This alone does not prove that the real satisfies P. -/
theorem of_enclosures {P : Real → Prop} (hne : ¬¬ ∃ w, P w)
    (h : ∀ ε : Rational, 0 < ε → ∃ c, ∀ w, P w → Close ε w c) :
    ∃ x : Real, ∀ w, P w → x = w := by
  let L : Rational → Prop := fun p => ∃ q, p < q ∧ ∀ w, P w → q ∈ w.val
  have lower {p : Rational} {ε : Rational} {c : Real}
      (hc : ∀ w, P w → Close ε w c) (k : ofRat p < c + -ofRat ε) : L p := by
    obtain ⟨q,hq,hq'⟩ := exists_rat_between k
    refine ⟨q,ofRat_lt.mp hq,fun w hw => ofRat_lt_iff_mem.mp (lt_of_lt_of_le hq' ?_)⟩
    have t := add_mono (hc w hw).2 (le_refl (-ofRat ε))
    rwa [add_assoc, add_neg_cancel, add_zero] at t
  have upper {p : Rational} {ε : Rational} {c : Real}
      (hc : ∀ w, P w → Close ε w c) (k : c + ofRat ε ≤ ofRat p) : ¬ L p := by
    rintro ⟨q,hq,hw⟩
    apply hne
    rintro ⟨w,pw⟩
    exact le_ofRat.mp (le_trans (hc w pw).1 k) (w.val.downward hq (hw w pw))
  obtain ⟨c,hc⟩ := h 1 (by decide)
  let cut : RealCut := {
    lower := L
    inhabited := by
      obtain ⟨p,hp⟩ := (c + -ofRat 1).val.inhabited
      exact ⟨p,lower hc (ofRat_lt_iff_mem.mpr hp)⟩
    proper := by
      obtain ⟨p,hp⟩ := (c + ofRat 1).val.proper
      exact ⟨p, upper hc (le_ofRat.mpr hp)⟩
    downward := fun k ⟨q,hq,t⟩ => ⟨q,Rational.lt_trans k hq,t⟩
    rounded := by
      rintro p ⟨q,hq,t⟩
      obtain ⟨r,hr,hr'⟩ := Rational.exists_between hq
      exact ⟨r,⟨q,hr',t⟩,hr⟩
  }
  have located : cut.Located := by
    intro p q hpq
    have gap := (Rational.add_lt_add_right (-p)).mpr hpq
    rw [add_neg_cancel] at gap
    obtain ⟨d,hd,hgap⟩ := Rational.exists_between gap
    obtain ⟨e,he,rfl⟩ := Rational.half_exists hd
    obtain ⟨z,hz⟩ := h e he
    have k := (Rational.add_lt_add_right p).mpr hgap
    rw [add_assoc q, neg_add_cancel, add_zero, add_comm (e+e), ← add_assoc] at k
    have k' : p+e < q + -e := by
      rw [← Rational.add_lt_add_right e, add_assoc q, neg_add_cancel, add_zero]
      exact k
    rcases z.2 _ _ k' with lo | hi
    · left
      apply lower hz
      have t := (ofRat_lt_iff_mem (x := z)).mpr lo
      rw [ofRat_add] at t
      rw [← add_lt_add_right (ofRat e), add_assoc, neg_add_cancel, add_zero]
      exact t
    · right
      apply upper hz
      have t := (le_ofRat (x := z)).mpr hi
      rw [ofRat_add,ofRat_neg] at t
      have l := add_mono t (le_refl (ofRat e))
      rwa [add_assoc,neg_add_cancel,add_zero] at l
  have unique {w z} (hw : P w) (hz : P z) : w = z := by
    apply eq_of_close
    intro ε he
    obtain ⟨d,hd,rfl⟩ := Rational.half_exists he
    obtain ⟨t,ht⟩ := h d hd
    exact (ht w hw).trans (ht z hz).symm
  refine ⟨⟨cut,located⟩,fun w hw => ext (RealCut.ext ?_)⟩
  intro p
  constructor
  · rintro ⟨q,hq,k⟩
    exact w.val.downward hq (k w hw)
  · intro hp
    obtain ⟨q,hq,k⟩ := w.val.rounded hp
    exact ⟨q,k,fun z hz => (unique hw hz) ▸ hq⟩

end Tsumugi.RealCut.LocatedCut

namespace Tsumugi

open RealCut.LocatedCut

variable {x y : Real} {F f : Real → Real} {s : Real → Prop}

/-- Each difference over an ordered pair is represented by a tagged
integral. Values outside s impose no restriction on the primitive. -/
def HasRiemannPrimitiveOn (F f : Real → Real) (s : Real → Prop) : Prop :=
  ∀ u, s u → ∀ v, s v → u ≤ v → HasRiemannIntegral f u v (F v + -F u)

namespace Riemann

private theorem byOrder {p : Prop} (lo : x < y → p) (hi : y < x → p) (eq : x = y → p) :
    ¬¬ p :=
  fun h => h (eq (le_antisymm (le_of_not_lt (fun k => h (hi k)))
    (le_of_not_lt (fun k => h (lo k)))))

private theorem stable_le (h : ¬¬ x ≤ y) : x ≤ y :=
  le_of_not_lt (fun k => h (fun e => lt_irrefl _ (lt_of_le_of_lt e k)))

private theorem stable_close {e : Rational} (h : ¬¬ Close e x y) : Close e x y :=
  ⟨stable_le (fun k => h (fun t => k t.1)),stable_le (fun k => h (fun t => k t.2))⟩

private theorem lt_or_near {δ : Rational} (x y : Real) (hd : 0 < δ) :
    x < y ∨ y ≤ x + ofRat δ := by
  rcases (y + -x).2 _ _ hd with lo | hi
  · left
    have h : 0 < y + -x := ofRat_lt_iff_mem.mpr lo
    rwa [← add_lt_add_right x, add_assoc, neg_add_cancel, add_zero, zero_add] at h
  · right
    have h : y + -x ≤ ofRat δ := le_ofRat.mpr hi
    rwa [← add_le_add_right x, add_assoc, neg_add_cancel, add_zero, add_comm] at h

/-- A secant with its prescribed value at a zero increment. -/
private def Slope (F f : Real → Real) (x y m : Real) : Prop :=
  F y + -F x = (y + -x)*m ∧ (x = y → m = f x)

private theorem apart_slope (F f : Real → Real) (h : Apart (y + -x)) :
    ∃ c, Slope F f x y c ∧ ∀ m, Slope F f x y m → m = c := by
  let d := y + -x
  let c := inv d h * (F y + -F x)
  refine ⟨c, ⟨?_, ?_⟩, ?_⟩
  · change _ = d * (inv d h * _)
    rw [← mul_assoc, mul_inv, one_mul]
  · intro e
    exact False.elim (h.ne_zero ((add_neg_eq_zero_iff _ _).mpr e.symm))
  · intro m hm
    unfold c
    rw [hm.1, ← mul_assoc, mul_comm (inv d h), mul_inv, one_mul]

private theorem slope_close (h : HasRiemannPrimitiveOn F f s) (hx : s x) (hy : s y)
    {m : Real} (hm : Slope F f x y m) {ε : Rational} (he : 0 < ε)
    (k : ∀ t, (x ≤ t ∧ t ≤ y) ∨ (y ≤ t ∧ t ≤ x) → Close ε (f t) (f x)) :
    Close ε m (f x) := by
  apply stable_close
  apply byOrder (x := x) (y := y)
  · intro hxy
    have e := h x hx y hy (le_of_lt hxy)
    rw [hm.1] at e
    exact e.average hxy (fun t l u => k t (.inl ⟨l,u⟩))
  · intro hyx
    have e := h y hy x hx (le_of_lt hyx)
    have eq := congrArg Neg.neg hm.1
    rw [neg_add, neg_neg, add_comm, ← neg_mul, neg_add, neg_neg, add_comm (-y)] at eq
    rw [eq] at e
    exact e.average hyx (fun t l u => k t (.inr ⟨l,u⟩))
  · intro eq
    rw [hm.2 eq]
    exact Close.refl _ (Rational.lt_iff.mp he).1

/-- The local condition needed in both directions is control of f on
each short segment with one endpoint x. -/
private def LocalControl (f : Real → Real) (s : Real → Prop) (x : Real) : Prop :=
  ∀ ε : Rational, 0 < ε → ∃ δ : Rational, 0 < δ ∧ ∀ y, Close δ y x → s y →
    ∀ t, (x ≤ t ∧ t ≤ y) ∨ (y ≤ t ∧ t ≤ x) → Close ε (f t) (f x)

private theorem exists_slope (h : HasRiemannPrimitiveOn F f s)
    (hx : s x) (hy : s y) (k : LocalControl f s x) : ∃ m, Slope F f x y m := by
  let P := Slope F f x y
  have pos (hxy : x < y) : 0 < y + -x := by
    have e := (add_lt_add_right (-x)).mpr hxy
    rwa [add_neg_cancel] at e
  have neg (hyx : y < x) : y + -x < 0 := by
    have e := (add_lt_add_right (-x)).mpr hyx
    rwa [add_neg_cancel] at e
  have ne : ¬¬ ∃ m, P m := by
    apply byOrder (x := x) (y := y)
    · exact fun e => (apart_slope F f (.inl (pos e))).imp fun _ t => t.1
    · exact fun e => (apart_slope F f (.inr (neg e))).imp fun _ t => t.1
    · rintro rfl
      exact ⟨f x, by rw [add_neg_cancel, add_neg_cancel, zero_mul], fun _ => rfl⟩
  have enclose (ε : Rational) (he : 0 < ε) : ∃ c, ∀ m, P m → Close ε m c := by
    have far (u : Apart (y + -x)) : ∃ c, ∀ m, P m → Close ε m c := by
      obtain ⟨c,_,eq⟩ := apart_slope F f u
      exact ⟨c, fun m hm => by rw [eq m hm]; exact Close.refl _ (Rational.lt_iff.mp he).1⟩
    obtain ⟨δ,hd,l⟩ := k ε he
    rcases lt_or_near x y hd with lt | lo
    · exact far (.inl (pos lt))
    rcases lt_or_near y x hd with lt | hi
    · exact far (.inr (neg lt))
    exact ⟨f x, fun _ hm => slope_close h hx hy hm he (l y ⟨lo,hi⟩ hy)⟩
  obtain ⟨m,hm⟩ := of_enclosures ne enclose
  have equal {u v : Real} (t : ∀ z, P z → m = z → u = v) : u = v := by
    apply le_antisymm
    · exact stable_le (fun bad => ne (fun ⟨z,hz⟩ => bad (by rw [t z hz (hm z hz)]; exact le_refl _)))
    · exact stable_le (fun bad => ne (fun ⟨z,hz⟩ => bad (by rw [t z hz (hm z hz)]; exact le_refl _)))
  refine ⟨m, equal ?_, fun e => equal ?_⟩
  · exact fun z hz eq => by rw [eq]; exact hz.1
  · exact fun z hz eq => eq.trans (hz.2 e)

private theorem segment_control
    (hs : ∀ a, s a → ∀ b, s b → ∀ t, a ≤ t → t ≤ b → s t)
    (hx : s x) {δ ε : Rational} (hd : 0 < δ)
    (l : ∀ t, Close δ t x → s t → Close ε (f t) (f x))
    (hy : Close δ y x) (sy : s y) :
    ∀ t, (x ≤ t ∧ t ≤ y) ∨ (y ≤ t ∧ t ≤ x) → Close ε (f t) (f x) := by
  have refl := Close.refl x (Rational.lt_iff.mp hd).1
  rintro t (⟨xt,ty⟩ | ⟨yt,tx⟩)
  · exact l t ⟨le_trans ty hy.1,le_trans refl.2 (add_mono xt (le_refl _))⟩
      (hs x hx y sy t xt ty)
  · exact l t ⟨le_trans tx refl.1,le_trans hy.2 (add_mono yt (le_refl _))⟩
      (hs y sy x hx t yt tx)

private theorem local_of_continuous
    (hs : ∀ a, s a → ∀ b, s b → ∀ t, a ≤ t → t ≤ b → s t)
    (hx : s x) (hc : ContinuousWithinAt f s x) : LocalControl f s x := by
  intro ε he
  obtain ⟨δ,hd,l⟩ := eventually_iff.mp (hc (eventually_close (f x) he))
  exact ⟨δ,hd,fun _ hy sy => segment_control hs hx hd l hy sy⟩

end Riemann

open Riemann

/-- The same input radius that controls oscillation of the integrand
controls the derivative estimate of its primitive. -/
theorem HasRiemannPrimitiveOn.uniformDerivativeOn (h : HasRiemannPrimitiveOn F f s)
    (hs : ∀ a, s a → ∀ b, s b → ∀ t, a ≤ t → t ≤ b → s t)
    (hc : UniformContinuousOn f s) : UniformDerivativeOn F f s := by
  intro ε he
  obtain ⟨δ,hd,l⟩ := hc ε he
  refine ⟨δ,hd,?_⟩
  intro x hx y hy d
  obtain ⟨m,hm⟩ := exists_slope h hx hy
    (local_of_continuous hs hx (hc.continuousWithinAt hx))
  have bound := segment_control hs hx hd (fun t ht st => l t st x hx ht) (y := y) d hy
  refine ⟨m,slope_close h hx hy hm he bound,?_⟩
  rw [← hm.1,add_left_comm,add_neg_cancel,add_zero]

/-- The differentiation direction of the fundamental theorem on an
order-convex set. The conclusion uses relative neighborhoods, and
therefore covers one-sided derivatives at the endpoints. -/
theorem HasRiemannPrimitiveOn.hasDerivWithinAt (h : HasRiemannPrimitiveOn F f s)
    (hs : ∀ a, s a → ∀ b, s b → ∀ t, a ≤ t → t ≤ b → s t)
    (hx : s x) (hc : ContinuousWithinAt f s x) : HasDerivWithinAt F (f x) s x := by
  have k := local_of_continuous hs hx hc
  intro p hp
  obtain ⟨ε,he,u⟩ := eventually_iff.mp hp
  obtain ⟨δ,hd,l⟩ := k ε he
  apply eventually_iff.mpr
  refine ⟨δ,hd,?_⟩
  intro y hy sy
  obtain ⟨m,hm⟩ := exists_slope h hx sy k
  refine ⟨m,u m (slope_close h hx sy hm he (l y hy sy)),?_⟩
  rw [← hm.1, add_left_comm, add_neg_cancel, add_zero]

theorem HasRiemannPrimitiveOn.hasDerivAt
    (h : HasRiemannPrimitiveOn F f (fun _ => True))
    (hc : ContinuousAt f x) : HasDerivAt F (f x) x := by
  exact h.hasDerivWithinAt (fun _ _ _ _ _ _ _ => trivial) trivial
    (fun {_} hp => (nhds x).mono (fun _ h _ => h) (hc hp))

/-- Integrals from a common left endpoint determine all increments.
Subinterval integrability is a conclusion of the prefix argument. -/
theorem hasRiemannPrimitiveOn_of_accumulation {a : Real}
    (h : ∀ t, s t → HasRiemannIntegral f a t (F t)) :
    HasRiemannPrimitiveOn F f s :=
  fun u hu v hv hle => (h v hv).sub_left (h u hu) hle

end Tsumugi
