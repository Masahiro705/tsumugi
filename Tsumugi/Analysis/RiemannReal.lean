import Tsumugi.Analysis.RiemannPrimitive
import Tsumugi.Analysis.RealProduct
import Tsumugi.Analysis.Complete
import Tsumugi.Algebra.RealCuts.ProductInverse

/-! Located reals admit arbitrarily fine tagged divisions constructively. -/

namespace Tsumugi.Riemann

open RealCut.LocatedCut

instance realAxis : Axis Real where
  refl := le_refl
  trans := le_trans
  antisymm := le_antisymm
  add := add_mono
  mark := ofRat
  mark_add := ofRat_add
  mono := ofRat_le.mpr
  bound x := by
    obtain ⟨q,hq⟩ := x.val.proper
    exact ⟨q, le_ofRat.mpr hq⟩
  locate x p q h := (x.2 p q h).imp
    (fun hp => le_of_lt (ofRat_lt_iff_mem.mpr hp)) (fun hq => le_ofRat.mpr hq)

instance : Balls Real := ⟨eventually_iff⟩
instance : NonnegMul Real := ⟨mul_nonneg⟩

end Tsumugi.Riemann

namespace Tsumugi
open Riemann RealCut.LocatedCut

/-- Uniform continuity on a set of located reals. A common input
radius exists for each tolerance. No modulus function is chosen. -/
def UniformContinuousOn (f : Real → Real) (s : Real → Prop) : Prop :=
  ∀ ε : Rational, 0 < ε → ∃ δ : Rational, 0 < δ ∧
    ∀ x, s x → ∀ y, s y → Close δ x y → Close ε (f x) (f y)

theorem UniformContinuousOn.continuousWithinAt {f : Real → Real} {s : Real → Prop}
    {a : Real} (h : UniformContinuousOn f s) (ha : s a) : ContinuousWithinAt f s a := by
  intro p hp
  obtain ⟨ε,he,l⟩ := eventually_iff.mp hp
  obtain ⟨δ,hd,k⟩ := h ε he
  exact ⟨δ,hd,fun x hx hs => l _ (k x hs a ha hx)⟩

variable {a b I J : Real} {f g : Real → Real}

theorem hasRiemannIntegral_id_real (hab : a ≤ b) :
    HasRiemannIntegral (fun x => x) a b (ofRat (Rational.frac 1 2 (by decide)) * (b*b + -(a*a))) :=
  hasRiemannIntegral_id hab (by rw [← ofRat_add, show Rational.frac 1 2 (by decide) +
    Rational.frac 1 2 (by decide) = 1 by decide, ofRat_one])

theorem Riemann.Partition.sum_mono (r : Partition a b) (h : ∀ x, a ≤ x → x ≤ b → f x ≤ g x) :
    r.sum f ≤ r.sum g := by
  induction r with
  | nil => exact le_refl _
  | cell t h₁ h₂ s ih =>
    rw [Partition.sum, Partition.sum, smul_eq_mul, smul_eq_mul]
    exact add_mono (mul_le_mul_of_nonneg_left (h _ h₁ (le_trans h₂ s.ordered))
      (nonneg_width (le_trans h₁ h₂)))
      (ih (fun x l u => h x (le_trans h₁ (le_trans h₂ l)) u))

theorem HasRiemannIntegral.mono (hf : HasRiemannIntegral f a b I)
    (hg : HasRiemannIntegral g a b J) (h : ∀ x, a ≤ x → x ≤ b → f x ≤ g x) : I ≤ J := by
  apply le_of_forall_error
  intro ε he
  obtain ⟨d,hd,rfl⟩ := Rational.half_exists he
  obtain ⟨r, hu, hv⟩ := mesh_neBot_iff.mpr hf.1 ((mesh a b).inter
    (hf.2 (eventually_close I hd)) (hg.2 (eventually_close J hd)))
  have k := le_trans hu.2 (add_mono (le_trans (r.sum_mono h) hv.1) (le_refl _))
  rwa [add_assoc, ← ofRat_add] at k

/-- The integral average on a positive length interval stays within
the same tolerance as the integrand. -/
theorem HasRiemannIntegral.average {m c : Real} {ε : Rational}
    (h : HasRiemannIntegral f a b ((b + -a)*m)) (hab : a < b)
    (k : ∀ x, a ≤ x → x ≤ b → Close ε (f x) c) : Close ε m c := by
  have pos := (add_lt_add_right (-a)).mpr hab
  rw [add_neg_cancel] at pos
  have cancel {x y : Real} (l : (b + -a)*x ≤ (b + -a)*y) : x ≤ y :=
    le_of_not_lt (fun bad => lt_irrefl _ (lt_of_le_of_lt l (mul_lt_mul_of_pos_left bad pos)))
  constructor
  · exact cancel (h.mono (hasRiemannIntegral_const _ h.1) (fun x l u => (k x l u).1))
  · apply cancel
    have e := h.add (hasRiemannIntegral_const (ofRat ε) h.1)
    have l := (hasRiemannIntegral_const c h.1).mono e (fun x l u => (k x l u).2)
    rw [mul_add]
    exact l

/-- On the real line the Cauchy criterion suffices, even though the
test object is a filter of tagged divisions rather than a sequence. -/
theorem riemannIntegrable_iff_cauchy (f : Real → Real) (hab : a ≤ b) :
    RiemannIntegrable f a b ↔ Cauchy (fun r : Partition a b => r.sum f) (mesh a b) := by
  rw [cauchy_iff (mesh_neBot_iff.mpr hab)]
  exact ⟨fun ⟨I,h⟩ => ⟨I,h.2⟩,fun ⟨I,h⟩ => ⟨I,hab,h⟩⟩

/-- Real-valued integration needs no selector. Build the limit cut
directly from the Cauchy proof for the Riemann sums. -/
def realRiemannIntegral (a b : Real) : PartialMap (Real → Real) Real where
  Defined f := RiemannIntegrable f a b
  eval f h :=
    let hab := h.elim fun _ k => k.1
    Cauchy.limit ((riemannIntegrable_iff_cauchy f hab).mp h) (mesh_neBot_iff.mpr hab)

theorem realRiemannIntegral_graph (f : Real → Real) (a b I : Real) :
    (realRiemannIntegral a b).Graph f I ↔ HasRiemannIntegral f a b I := by
  have eval (h : RiemannIntegrable f a b) :
      HasRiemannIntegral f a b ((realRiemannIntegral a b).eval f h) := by
    have hab := h.elim fun _ k => k.1
    exact ⟨hab, Cauchy.tendsto ((riemannIntegrable_iff_cauchy f hab).mp h) (mesh_neBot_iff.mpr hab)⟩
  constructor
  · rintro ⟨h,rfl⟩
    exact eval h
  · intro h
    exact ⟨⟨I,h⟩,(eval ⟨I,h⟩).unique h⟩

end Tsumugi
