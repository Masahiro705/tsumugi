import Tsumugi.Analysis

/-! Regression examples at the boundaries of the analytic operations. -/

namespace TsumugiTest.Analysis
open Tsumugi

-- The real embedding preserves multiplication across zero.
example (p q : Rational) : Real.ofRat (p*q) = Real.ofRat p * Real.ofRat q :=
  Real.ofRat_mul p q

example {P : Real → Prop} (h : HasUnique P) : P (Real.description.choose h) :=
  Real.description.choose_spec h

example {P : Complex → Prop} (h : HasUnique P) : P (Complex.description.choose h) :=
  Complex.description.choose_spec h

example (em : EM) : letI := Real.field em; IsField Real :=
  letI := Real.field em
  inferInstance

example (em : EM) : letI := Complex.field em; IsField Complex :=
  letI := Complex.field em
  inferInstance

example : Complex.I * Complex.I = -1 := Complex.I_sq
example (z : Complex) : Complex.abs z * Complex.abs z = z.normSq := Complex.abs_sq z

example : Real.squareRoot.Graph 0 0 :=
  Real.squareRoot_graph.mpr ⟨Real.le_refl _,zero_mul _⟩

example : ¬ Real.squareRoot.Defined (-1) := by
  intro h
  have k := RealCut.LocatedCut.add_mono (Real.le_refl 1) (show 0 ≤ -(1 : Real) from h)
  rw [add_zero,add_neg_cancel] at k
  exact Real.lt_irrefl _ (RealCut.LocatedCut.lt_of_lt_of_le Real.zero_lt_one k)

example : ¬ Real.reciprocal.Defined 0 := fun h => RealCut.LocatedCut.Apart.ne_zero h rfl
example : ¬ Complex.reciprocal.Defined 0 := by
  intro h
  have t := Complex.reciprocal_graph.mp (Complex.reciprocal.graph_eval 0 h)
  rw [zero_mul] at t
  exact zero_ne_one t

example (x : Real) : ¬ (Real.divide (fun y => y) (fun y => y + -x)).Defined x :=
  Real.divide_zero_undefined _ _ (add_neg_cancel x)

example (s : Nat → Real) (h : Real.Cauchy s Filter.atTop) :
    Converges s (h.limit Filter.atTop_neBot) := h.tendsto Filter.atTop_neBot

example (s : Nat → Complex) (h : Complex.Cauchy s Filter.atTop) :
    Converges s (h.limit Filter.atTop_neBot) := h.tendsto Filter.atTop_neBot

example : Real.series.Graph (fun n => Real.invSucc n * Real.invSucc (n+1)) 1 :=
  Real.series_graph.mpr Real.hasSeries_invSucc_mul

example : ¬ Real.series.Defined (fun _ => 1) := by
  intro h
  have k := Real.series_graph.mp (Real.series.graph_eval _ h)
  exact one_ne_zero (Converges.unique (tendsto_const Filter.atTop (1 : Real)) k.term_tendsto_zero)

example (z : Complex) :
    (Complex.deriv (fun t => t*t)).Graph z (z+z) :=
  Complex.deriv_graph.mpr (hasDerivAt_square z)

example (cs : List Real) (x : Real) :
    (Real.deriv (Horner.eval cs)).Graph x (Horner.evalDeriv cs x).2 :=
  Real.deriv_graph.mpr (Horner.hasDerivAt cs x)

example : (Real.deriv (fun x => x*x)).Graph 0 0 := by
  have h := hasDerivAt_square (0 : Real)
  rw [zero_add] at h
  exact Real.deriv_graph.mpr h

example : ¬ (Real.deriv Real.abs).Defined 0 := Real.deriv_abs_undefined
example (z : Complex) : ¬ (Complex.deriv AdjoinI.conj).Defined z := Complex.conj_undefined z

example (x : Real) (f : Real → Real) :
    ¬ (derivWithin f (fun y => y = x) Real.description).Defined x :=
  derivWithin_singleton_undefined f _ x

example (f : Real → Real) (a : Real) :
    (realRiemannIntegral a a).Graph f 0 :=
  (realRiemannIntegral_graph ..).mpr (hasRiemannIntegral_same f a)

example (f : Real → Real) : ¬ (realRiemannIntegral 1 0).Defined f := by
  rintro ⟨_,h⟩
  exact Real.lt_irrefl _ (RealCut.LocatedCut.lt_of_lt_of_le Real.zero_lt_one h.1)

example : HasRiemannIntegral (fun t : Real => t+t) 0 1 1 := by
  have h := hasRiemannIntegral_double (Real.le_of_lt Real.zero_lt_one)
  rwa [one_mul,zero_mul,neg_zero,add_zero] at h

example (a b : Real) (hab : a ≤ b) : RiemannIntegrable Real.abs a b :=
  riemannIntegrable_of_uniformContinuousOn hab (Real.uniformContinuousOn_abs _)

-- At the right endpoint this is a left derivative, even if f b ≠ 0.
example (f : Real → Real) (a b : Real) (hab : a < b)
    (h : UniformContinuousOn f (Real.Icc a b)) :
    (derivWithin (Real.primitive f a b (Real.le_of_lt hab) h)
      (Real.Icc a b) Real.description).Graph b (f b) :=
  Real.primitive_derivWithin hab h ⟨Real.le_of_lt hab, Real.le_refl _⟩

-- The intermediate value theorem recovers a unique square root on the
-- unit interval independently of the definition of Real.sqrt.
example (c : Real) (hc : Real.Icc 0 1 c) :
    HasUnique (fun x => Real.Icc 0 1 x ∧ x*x = c) := by
  have mono : Real.StrictMonoOn (fun x => x*x) (Real.Icc 0 1) :=
    fun _ _ hx _ h => RealCut.LocatedCut.sq_lt_sq hx.1 h
  exact mono.intermediateValue (Real.le_of_lt Real.zero_lt_one)
    (fun x _ => ((continuousAt_id x).mul (continuousAt_id x)).within _)
    (by rw [zero_mul]; exact hc.1) (by rw [one_mul]; exact hc.2)

example : Complex.series.Graph
    (fun n => ⟨Real.invSucc n * Real.invSucc (n+1), Real.invSucc n * Real.invSucc (n+1)⟩)
    ⟨1,1⟩ :=
  Complex.series_graph.mpr (Complex.hasSeries_iff.mpr
    ⟨Real.hasSeries_invSucc_mul,Real.hasSeries_invSucc_mul⟩)

example : (Complex.integral 0 1).Graph (fun t => ⟨t+t,1⟩) ⟨1,1⟩ := by
  have h := Real.le_of_lt Real.zero_lt_one
  have u := hasRiemannIntegral_double h
  rw [one_mul,zero_mul,neg_zero,add_zero] at u
  have v := hasRiemannIntegral_const (1 : Real) h
  rw [neg_zero,add_zero,one_smul] at v
  exact Complex.integral_graph.mpr (Complex.hasRiemannIntegral_iff.mpr ⟨u,v⟩)

end TsumugiTest.Analysis
