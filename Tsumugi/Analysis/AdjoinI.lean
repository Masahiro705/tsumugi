import Tsumugi.Analysis.CalculusBasic
import Tsumugi.Algebra.Numbers.AdjoinI

/-!
# Coordinate limits and differentiation after adjoining i

The product neighborhoods are determined by the two coordinate filters.
No choice of a norm or of square roots is needed. Conjugation is continuous,
but its derivatives along the two coordinate lines disagree when 1 ≠ −1.
-/

namespace Tsumugi
universe u v

namespace AdjoinI
variable {R : Type u} [Neighborhood R] {α : Type v}

instance : Neighborhood (AdjoinI R) where
  nhds z := ((nhds z.re).prod (nhds z.im)).map fun p => ⟨p.1,p.2⟩
  pure := by
    rintro z p ⟨_,_,hu,hv,h⟩
    exact h _ _ (Neighborhood.pure hu) (Neighborhood.pure hv)

theorem continuousAt_re (z : AdjoinI R) : ContinuousAt re z :=
  fun {_} hp => ⟨_,_,hp,(nhds z.im).univ,fun _ _ h _ => h⟩

theorem continuousAt_im (z : AdjoinI R) : ContinuousAt im z :=
  fun {_} hp => ⟨_,_,(nhds z.re).univ,hp,fun _ _ _ h => h⟩

theorem tendsto_iff {f : α → AdjoinI R} {F : Filter α} {z : AdjoinI R} :
    Tendsto f F (nhds z) ↔
      Tendsto (fun x => (f x).re) F (nhds z.re) ∧ Tendsto (fun x => (f x).im) F (nhds z.im) := by
  constructor
  · intro h
    exact ⟨Tendsto.comp (continuousAt_re z) h, Tendsto.comp (continuousAt_im z) h⟩
  · rintro ⟨hr,hi⟩ p ⟨_,_,hu,hv,h⟩
    exact F.mono (fun _ k => h _ _ k.1 k.2) (F.inter (hr hu) (hi hv))

theorem converges_iff {f : Nat → AdjoinI R} {z : AdjoinI R} :
    Converges f z ↔ Converges (fun n => (f n).re) z.re ∧ Converges (fun n => (f n).im) z.im :=
  tendsto_iff

instance [Separated R] : Separated (AdjoinI R) where
  neighborhoods_inter := by
    intro z w h
    apply ext
    · apply Separated.neighborhoods_inter
      intro u v hu hv
      obtain ⟨m,k⟩ := h _ _ (continuousAt_re z hu) (continuousAt_re w hv)
      exact ⟨m.re,k⟩
    · apply Separated.neighborhoods_inter
      intro u v hu hv
      obtain ⟨m,k⟩ := h _ _ (continuousAt_im z hu) (continuousAt_im w hv)
      exact ⟨m.im,k⟩

variable [CommRing R]

theorem continuousAt_ofScalar (x : R) : ContinuousAt ofScalar x :=
  (tendsto_iff (f := ofScalar) (F := nhds x) (z := ofScalar x)).mpr
    ⟨tendsto_id _, tendsto_const _ _⟩

theorem continuousAt_conj [ContinuousNeg R] (z : AdjoinI R) : ContinuousAt conj z :=
  (tendsto_iff (f := conj) (F := nhds z) (z := z.conj)).mpr
    ⟨continuousAt_re z, Tendsto.neg (continuousAt_im z)⟩

theorem continuousAt_normSq [ContinuousMul R] [ContinuousAdd R] (z : AdjoinI R) :
    ContinuousAt normSq z :=
  Tendsto.add (Tendsto.mul (continuousAt_re z) (continuousAt_re z))
    (Tendsto.mul (continuousAt_im z) (continuousAt_im z))

instance [ContinuousNeg R] : ContinuousNeg (AdjoinI R) where
  neg := by
    intro z p hp
    have h : ContinuousAt (fun w : AdjoinI R => -w) z :=
      tendsto_iff.mpr ⟨Tendsto.neg (continuousAt_re z), Tendsto.neg (continuousAt_im z)⟩
    exact h hp

instance [ContinuousAdd R] : ContinuousAdd (AdjoinI R) where
  add := by
    intro z w p hp
    obtain ⟨hr,hi⟩ := tendsto_iff.mp (Filter.tendsto_fst (nhds z) (nhds w))
    obtain ⟨kr,ki⟩ := tendsto_iff.mp (Filter.tendsto_snd (nhds z) (nhds w))
    have h : Tendsto (fun t => t.1+t.2) ((nhds z).prod (nhds w)) (nhds (z+w)) :=
      tendsto_iff.mpr ⟨hr.add kr, hi.add ki⟩
    exact h hp

instance [ContinuousAdd R] [ContinuousMul R] [ContinuousNeg R] : ContinuousMul (AdjoinI R) where
  mul := by
    intro z w p hp
    obtain ⟨hr,hi⟩ := tendsto_iff.mp (Filter.tendsto_fst (nhds z) (nhds w))
    obtain ⟨kr,ki⟩ := tendsto_iff.mp (Filter.tendsto_snd (nhds z) (nhds w))
    have h : Tendsto (fun t => t.1*t.2) ((nhds z).prod (nhds w)) (nhds (z*w)) :=
      tendsto_iff.mpr ⟨Tendsto.add (hr.mul kr) (Tendsto.neg (hi.mul ki)),
        Tendsto.add (hr.mul ki) (hi.mul kr)⟩
    exact h hp

/-- The line through z obtained by varying the first coordinate. -/
def horizontal (z w : AdjoinI R) : Prop := w.im = z.im

/-- The line through z obtained by varying the second coordinate. -/
def vertical (z w : AdjoinI R) : Prop := w.re = z.re

theorem regularApproach_horizontal (z : AdjoinI R)
    (h : RegularApproach (fun _ => True) z.re) : RegularApproach (horizontal z) z := by
  rintro p ⟨_,_,hu,hv,he⟩
  obtain ⟨r,hr,_,hc⟩ := h.exists_mem hu
  refine ⟨⟨r,z.im⟩, he _ _ hr (Neighborhood.pure hv) ⟨rfl, ?_⟩⟩
  intro a b e
  have k : (⟨r + -z.re, z.im + -z.im⟩ : AdjoinI R) * a =
      (⟨r + -z.re, z.im + -z.im⟩ : AdjoinI R) * b := e
  rw [add_neg_cancel] at k
  apply ext
  · apply hc
    have l := congrArg re k
    change (r + -z.re)*a.re + -(0*a.im) = (r + -z.re)*b.re + -(0*b.im) at l
    rwa [zero_mul, zero_mul, neg_zero, add_zero, add_zero] at l
  · apply hc
    have l := congrArg im k
    change (r + -z.re)*a.im + 0*a.re = (r + -z.re)*b.im + 0*b.re at l
    rwa [zero_mul, zero_mul, add_zero, add_zero] at l

theorem regularApproach_vertical (z : AdjoinI R)
    (h : RegularApproach (fun _ => True) z.im) : RegularApproach (vertical z) z := by
  rintro p ⟨_,_,hu,hv,he⟩
  obtain ⟨r,hr,_,hc⟩ := h.exists_mem hv
  refine ⟨⟨z.re,r⟩, he _ _ (Neighborhood.pure hu) hr ⟨rfl, ?_⟩⟩
  intro a b e
  have k : (⟨z.re + -z.re, r + -z.im⟩ : AdjoinI R) * a =
      (⟨z.re + -z.re, r + -z.im⟩ : AdjoinI R) * b := e
  rw [add_neg_cancel] at k
  apply ext
  · apply hc
    have l := congrArg im k
    change 0*a.im + (r + -z.im)*a.re = 0*b.im + (r + -z.im)*b.re at l
    rwa [zero_mul, zero_mul, zero_add, zero_add] at l
  · apply hc
    have l := congrArg (fun w => -w.re) k
    change -(0*a.re + -((r + -z.im)*a.im)) = -(0*b.re + -((r + -z.im)*b.im)) at l
    rwa [zero_mul, zero_mul, zero_add, zero_add, neg_neg, neg_neg] at l

/-- One coordinate with cancellable increments already suffices for uniqueness. -/
theorem regularApproach (z : AdjoinI R) (h : RegularApproach (fun _ => True) z.re) :
    RegularApproach (fun _ => True) z :=
  RegularApproach.mono (regularApproach_horizontal z h) (fun _ _ => trivial)

theorem hasDerivWithinAt_conj_horizontal (z : AdjoinI R) :
    HasDerivWithinAt conj 1 (horizontal z) z := by
  intro p hp
  apply Filter.eventually_within.mpr
  refine (nhds z).mono ?_ (nhds z).univ
  intro w _ hw
  refine ⟨1, Neighborhood.pure hp, ?_⟩
  rw [mul_one]
  apply ext
  · change w.re = z.re + (w.re + -z.re)
    rw [add_left_comm, add_neg_cancel, add_zero]
  · change -w.im = -z.im + (w.im + -z.im)
    rw [show w.im = z.im from hw, add_neg_cancel, add_zero]

theorem hasDerivWithinAt_conj_vertical (z : AdjoinI R) :
    HasDerivWithinAt conj (-1) (vertical z) z := by
  intro p hp
  apply Filter.eventually_within.mpr
  refine (nhds z).mono ?_ (nhds z).univ
  intro w _ hw
  refine ⟨-1, Neighborhood.pure hp, ?_⟩
  rw [mul_neg, mul_one]
  apply ext
  · change w.re = z.re + -(w.re + -z.re)
    rw [show w.re = z.re from hw, add_neg_cancel, neg_zero, add_zero]
  · change -w.im = -z.im + -(w.im + -z.im)
    rw [neg_add, neg_neg, add_left_comm, neg_add_cancel, add_zero]

/-- The two axis restrictions force incompatible derivatives, without any
field assumption, equality test, or choice of witness sequences. -/
theorem not_hasDerivAt_conj [Separated R] (z d : AdjoinI R)
    (hr : RegularApproach (fun _ => True) z.re) (hi : RegularApproach (fun _ => True) z.im)
    (hne : (1 : R) ≠ -1) : ¬ HasDerivAt conj d z := by
  intro h
  have er := (hasDerivWithinAt_conj_horizontal z).unique (h.within _)
    (regularApproach_horizontal z hr)
  have ei := (hasDerivWithinAt_conj_vertical z).unique (h.within _)
    (regularApproach_vertical z hi)
  exact hne (congrArg re (er.trans ei.symm))

section Coordinates

variable {f : AdjoinI R → AdjoinI R} {z d : AdjoinI R}

private theorem restrict_axis {line : R → AdjoinI R} {coord read : AdjoinI R → R} {t : R}
    (h : HasDerivAt f d (line t)) (hl : ContinuousAt line t) (hr : ContinuousAt read d)
    (factor : ∀ y v m, coord (v + (line y + -line t)*m) = coord v + (y + -t)*read m) :
    HasDerivAt (fun y => coord (f (line y))) (read d) t := by
  intro p hp
  have k := hl (Filter.eventually_within.mp (h (hr hp)))
  apply Filter.eventually_within.mpr
  refine (nhds t).mono ?_ k
  intro y hy _
  obtain ⟨m,hm,e⟩ := hy trivial
  refine ⟨read m,hm,?_⟩
  dsimp only
  rw [e, factor]

/-- Along the real axis the slope is the pair (Re d, Im d). -/
theorem hasDerivAt_horizontal (h : HasDerivAt f d z) :
    HasDerivAt (fun x => (f ⟨x,z.im⟩).re) d.re z.re ∧
    HasDerivAt (fun x => (f ⟨x,z.im⟩).im) d.im z.re := by
  have hl : ContinuousAt (fun x => (⟨x,z.im⟩ : AdjoinI R)) z.re := by
    apply tendsto_iff.mpr
    exact ⟨tendsto_id _, tendsto_const _ _⟩
  constructor
  · refine restrict_axis (coord := re) h hl (continuousAt_re d) ?_
    intro x v m
    change v.re + ((x + -z.re)*m.re + -((z.im + -z.im)*m.im)) = _
    rw [add_neg_cancel, zero_mul, neg_zero, add_zero]
  · refine restrict_axis (coord := im) h hl (continuousAt_im d) ?_
    intro x v m
    change v.im + ((x + -z.re)*m.im + (z.im + -z.im)*m.re) = _
    rw [add_neg_cancel, zero_mul, add_zero]

/-- Along the imaginary axis the slope is the pair (−Im d, Re d). -/
theorem hasDerivAt_vertical [ContinuousNeg R] (h : HasDerivAt f d z) :
    HasDerivAt (fun y => (f ⟨z.re,y⟩).re) (-d.im) z.im ∧
    HasDerivAt (fun y => (f ⟨z.re,y⟩).im) d.re z.im := by
  have hl : ContinuousAt (fun y => (⟨z.re,y⟩ : AdjoinI R)) z.im := by
    apply tendsto_iff.mpr
    exact ⟨tendsto_const _ _, tendsto_id _⟩
  constructor
  · have hr : ContinuousAt (fun m : AdjoinI R => -m.im) d := Tendsto.neg (continuousAt_im d)
    refine restrict_axis (coord := re) (read := fun m => -m.im) h hl hr ?_
    intro y v m
    change v.re + ((z.re + -z.re)*m.re + -((y + -z.im)*m.im)) =
      v.re + (y + -z.im)* -m.im
    rw [add_neg_cancel, zero_mul, zero_add, mul_neg]
  · refine restrict_axis (coord := im) h hl (continuousAt_re d) ?_
    intro y v m
    change v.im + ((z.re + -z.re)*m.im + (y + -z.im)*m.re) = _
    rw [add_neg_cancel, zero_mul, zero_add]

/-- Necessary Cauchy–Riemann equations for four separately supplied partial
derivatives. No continuity of the partial derivatives is required. -/
theorem cauchyRiemann [Separated R] [ContinuousNeg R] {ux uy vx vy : R}
    (h : HasDerivAt f d z) (hx : RegularApproach (fun _ => True) z.re)
    (hy : RegularApproach (fun _ => True) z.im)
    (hux : HasDerivAt (fun x => (f ⟨x,z.im⟩).re) ux z.re)
    (huy : HasDerivAt (fun y => (f ⟨z.re,y⟩).re) uy z.im)
    (hvx : HasDerivAt (fun x => (f ⟨x,z.im⟩).im) vx z.re)
    (hvy : HasDerivAt (fun y => (f ⟨z.re,y⟩).im) vy z.im) :
    ux = vy ∧ uy = -vx := by
  obtain ⟨hu,hv⟩ := hasDerivAt_horizontal h
  obtain ⟨ku,kv⟩ := hasDerivAt_vertical h
  exact ⟨(hux.unique hu hx).trans (kv.unique hvy hy),
    (huy.unique ku hy).trans (congrArg Neg.neg (hv.unique hvx hx))⟩

end Coordinates
end AdjoinI
end Tsumugi
