import Tsumugi.Analysis.RiemannBasic
import Tsumugi.Analysis.CalculusBasic

/-!
# A constructive fundamental theorem for uniformly differentiable functions

At each tag t split the cell [x,y] into [x,t] and [t,y]. Apply the
derivative estimate twice at t. The errors sum to at most ε times the
cell width. Over the whole division the endpoint terms telescope and
the widths add to b−a.

There is no mean value theorem, extremum, modulus selector, or division
by an increment. This proves the evaluation direction of the fundamental
theorem under a uniform estimate, not for every pointwise derivative.
-/

namespace Tsumugi

universe u

namespace Riemann
section Additive

variable {K : Type u} [LE K] [AddCommGroup K] [Axis K] {x y z t r s : K}

def ErrorLE (e x y : K) : Prop := x ≤ y+e ∧ y ≤ x+e

omit [Axis K] in
theorem ErrorLE.symm (h : ErrorLE r x y) : ErrorLE r y x := ⟨h.2, h.1⟩

theorem ErrorLE.mono (h : ErrorLE r x y) (k : r ≤ s) : ErrorLE s x y :=
  ⟨Axis.trans h.1 (Axis.add (Axis.refl y) k), Axis.trans h.2 (Axis.add (Axis.refl x) k)⟩

theorem ErrorLE.add (h : ErrorLE r x y) (k : ErrorLE s z t) :
    ErrorLE (r+s) (x+z) (y+t) := by
  constructor
  · rw [add_add_add_comm y]
    exact Axis.add h.1 k.1
  · rw [add_add_add_comm x]
    exact Axis.add h.2 k.2

theorem nonneg_width (h : x ≤ y) : 0 ≤ y + -x := by
  have k := Axis.add h (Axis.refl (-x))
  rwa [add_neg_cancel] at k

theorem error_of_width (h : x ≤ y) (k : y + -x ≤ r) : ErrorLE r y x := by
  have hr := Axis.trans (nonneg_width h) k
  have hh := Axis.add (Axis.refl y) hr
  rw [add_zero] at hh
  have hk := Axis.add k (Axis.refl x)
  rw [add_assoc, neg_add_cancel, add_zero, add_comm r] at hk
  exact ⟨hk, Axis.trans h hh⟩

/-- The mesh calibration agrees with the two-sided neighborhood tests. -/
class Balls (K : Type u) [LE K] [AddCommGroup K] [Axis K] [Neighborhood K] : Prop where
  basis {x : K} {p : K → Prop} : (nhds x).eventually p ↔
    ∃ ε : Rational, 0 < ε ∧ ∀ y, ErrorLE (mark ε) y x → p y

end Additive

class NonnegMul (K : Type u) [LE K] [CommRing K] : Prop where
  nonneg {x y : K} : 0 ≤ x → 0 ≤ y → 0 ≤ x*y

instance : NonnegMul Rational := ⟨Rational.mul_nonneg⟩

section Multiplicative

variable {K : Type u} [LE K] [CommRing K] [Axis K] [NonnegMul K] {x y z r : K}

theorem mul_mono (h : 0 ≤ z) (k : x ≤ y) : z*x ≤ z*y := by
  have e := NonnegMul.nonneg h (nonneg_width k)
  rw [mul_add, mul_neg] at e
  have p := Axis.add e (Axis.refl (z*x))
  rwa [zero_add, add_assoc, neg_add_cancel, add_zero] at p

theorem ErrorLE.mul (h : ErrorLE r x y) (k : 0 ≤ z) : ErrorLE (z*r) (z*x) (z*y) := by
  unfold ErrorLE
  rw [← mul_add, ← mul_add]
  exact ⟨mul_mono k h.1, mul_mono k h.2⟩

end Multiplicative

end Riemann

open Riemann

variable {K : Type u} [LE K] [CommRing K] [Axis K]
  {F f : K → K} {s : K → Prop} {a b : K}

/-- One mesh bound for every base point in s. A witnessing slope may
vary with the increment and tolerance, including at a zero increment. -/
def UniformDerivativeOn (F f : K → K) (s : K → Prop) : Prop :=
  ∀ ε : Rational, 0 < ε → ∃ δ : Rational, 0 < δ ∧
    ∀ x, s x → ∀ y, s y → ErrorLE (mark δ) y x →
      ∃ m, ErrorLE (mark ε) m (f x) ∧ F y = F x + (y + -x)*m

theorem UniformDerivativeOn.hasDerivWithinAt [Neighborhood K] [Balls K]
    (h : UniformDerivativeOn F f s) (ha : s a) : HasDerivWithinAt F (f a) s a := by
  intro p hp
  obtain ⟨ε, he, k⟩ := Balls.basis.mp hp
  obtain ⟨δ, hd, hk⟩ := h ε he
  apply Balls.basis.mpr
  refine ⟨δ, hd, ?_⟩
  intro y hy hys
  obtain ⟨m, hm, e⟩ := hk a ha y hys hy
  exact ⟨m, k m hm, e⟩

theorem uniformDerivativeOn_square (s : K → Prop) :
    UniformDerivativeOn (fun x => x*x) (fun x => x+x) s := by
  intro ε he
  refine ⟨ε, he, ?_⟩
  intro x _ y _ h
  refine ⟨x+y, ?_, ?_⟩
  · unfold ErrorLE
    rw [add_assoc, add_assoc]
    exact ⟨Axis.add (Axis.refl x) h.1, Axis.add (Axis.refl x) h.2⟩
  · change y*y = x*x + (y + -x)*(x+y)
    rw [add_mul, mul_add, neg_mul, mul_add, mul_comm y x, neg_add,
      add_add_add_comm (x*y), add_comm (x*y), ← add_assoc, ← add_assoc (x*x) (-(x*x)), add_neg_cancel,
      zero_add, add_left_comm, add_neg_cancel, add_zero]

namespace Riemann

omit [LE K] [Axis K] in
private theorem delta_add (a b c : K) : a + -b + (c + -a) = c + -b := by
  rw [add_comm (a + -b), add_assoc, neg_add_cancel_left]

omit [LE K] [Axis K] in
private theorem delta_mul {x y z m : K} (h : x = y + z*m) : x + -y = z*m := by
  rw [h, add_comm y, add_assoc, add_neg_cancel, add_zero]

omit [LE K] [Axis K] in
private theorem delta_flip {x y z t m : K} (h : x = y + (z + -t)*m) :
    y + -x = (t + -z)*m := by
  have k := congrArg Neg.neg (delta_mul h)
  rw [neg_add, neg_neg, add_comm, ← neg_mul, neg_add, neg_neg, add_comm (-z)] at k
  exact k

/-- The quantitative content of the evaluation theorem. The error
bound is independent of the number of cells and the choice of tags. -/
theorem sum_error [NonnegMul K] {δ ε : Rational}
    (h : ∀ x, s x → ∀ y, s y → ErrorLE (mark δ) y x →
      ∃ m, ErrorLE (mark ε) m (f x) ∧ F y = F x + (y + -x)*m)
    (r : Partition a b) (hr : r.Fine δ) (hs : ∀ x, a ≤ x → x ≤ b → s x) :
    ErrorLE ((b + -a)*mark ε) (r.sum f) (F b + -F a) := by
  induction r with
  | nil =>
    rw [Partition.sum, add_neg_cancel, add_neg_cancel, zero_mul, ErrorLE, zero_add]
    exact ⟨Axis.refl _, Axis.refl _⟩
  | @cell x y z t ht hu tail ih =>
    have htz := Axis.trans hu tail.ordered
    have hxy := Axis.trans ht hu
    have st := hs t ht htz
    have hxt : t + -x ≤ mark δ := Axis.trans (Axis.add hu (Axis.refl _)) hr.1
    have hty : y + -t ≤ mark δ := by
      have hn := Axis.add (Axis.refl (-t)) ht
      rw [neg_add_cancel] at hn
      have e := Axis.add hn (Axis.refl (-x))
      rw [add_assoc, add_neg_cancel, add_zero, zero_add] at e
      exact Axis.trans (Axis.add (Axis.refl y) e) hr.1
    obtain ⟨m, hm, em⟩ := h t st x (hs x (Axis.refl _) (Axis.trans ht htz))
      (error_of_width ht hxt).symm
    obtain ⟨n, hn, en⟩ := h t st y (hs y hxy tail.ordered) (error_of_width hu hty)
    have left := hm.symm.mul (nonneg_width ht)
    have right := hn.symm.mul (nonneg_width hu)
    rw [← delta_flip em] at left
    rw [← delta_mul en] at right
    have cell := left.add right
    rw [← add_mul, ← add_mul, delta_add, delta_add] at cell
    have total := cell.add (ih hr.2 (fun w hw => hs w (Axis.trans hxy hw)))
    rw [← add_mul, delta_add, delta_add] at total
    exact total

end Riemann

section Evaluation

variable [Neighborhood K] [Balls K] [ContinuousMul K]

theorem Riemann.small_multiple (w : K) {ε : Rational} (he : 0 < ε) :
    ∃ η : Rational, 0 < η ∧ w * mark η ≤ mark ε := by
  have c : Tendsto (fun x => w*x) (nhds (0 : K)) (nhds 0) := by
    have k : Tendsto (fun x => w*x) (nhds 0) (nhds (w*0)) :=
      Tendsto.mul (tendsto_const (nhds (0 : K)) w) (tendsto_id (nhds (0 : K)))
    rwa [mul_zero] at k
  have u : (nhds (0 : K)).eventually (fun z => z ≤ mark ε) := by
    apply Balls.basis.mpr
    exact ⟨ε, he, fun z h => by rw [← zero_add (mark ε : K)]; exact h.1⟩
  obtain ⟨η, hk, p⟩ := Balls.basis.mp (c u)
  refine ⟨η, hk, p (mark η) ?_⟩
  have pos : (0 : K) ≤ mark η := by
    rw [← Axis.mark_zero]
    exact Axis.mono (Rational.lt_iff.mp hk).1
  have h := Axis.add pos pos
  rw [zero_add] at h
  exact ⟨by rw [zero_add]; exact Axis.refl _, h⟩

variable [NonnegMul K]

/-- Integrate a uniform derivative on an ordered closed interval.
The ambient set may be just the interval, so endpoints cause no problem. -/
theorem UniformDerivativeOn.hasRiemannIntegral (h : UniformDerivativeOn F f s)
    (hab : a ≤ b) (hs : ∀ x, a ≤ x → x ≤ b → s x) :
    HasRiemannIntegral f a b (F b + -F a) := by
  refine ⟨hab, ?_⟩
  intro p hp
  obtain ⟨ε, he, test⟩ := Balls.basis.mp hp
  obtain ⟨η, hk, hw⟩ := small_multiple (b + -a) he
  obtain ⟨δ, hd, k⟩ := h η hk
  exact ⟨δ, hd, fun r hr => test _ ((sum_error k r hr hs).mono hw)⟩

theorem hasRiemannIntegral_double (hab : a ≤ b) :
    HasRiemannIntegral (fun x => x+x) a b (b*b + -(a*a)) :=
  (uniformDerivativeOn_square (fun _ => True)).hasRiemannIntegral hab (fun _ _ _ => trivial)

/-- A supplied half is enough. Neither a field nor a division operator
is needed. -/
theorem hasRiemannIntegral_id (hab : a ≤ b) {half : K} (hh : half + half = 1) :
    HasRiemannIntegral (fun x => x) a b (half * (b*b + -(a*a))) := by
  apply ((hasRiemannIntegral_double hab).const_mul half).congr
  intro x _ _
  rw [mul_add, ← add_mul, hh, one_mul]

theorem hasRiemannIntegral_affine (hab : a ≤ b) {half : K} (hh : half + half = 1)
    (m c : K) [ContinuousAdd K] : HasRiemannIntegral (fun x => m*x + c) a b
      (m * (half * (b*b + -(a*a))) + (b + -a)*c) :=
  ((hasRiemannIntegral_id hab hh).const_mul m).add (hasRiemannIntegral_const c hab)

end Evaluation
end Tsumugi
