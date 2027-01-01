import Tsumugi.RCLike.Orientation
import Tsumugi.Algebra.Quadratic.Field

/-!
# All changes of complex coordinates

A new generator is not necessarily the old one or its negative.
Over a commutative base ring, the coordinate change needs only an inverse
of its imaginary coefficient. Invariance of real coordinates has a
strictly different boundary from uniqueness of the trace equation.
-/

namespace Tsumugi.RCLike

universe u v
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K]
  {s : ScalarMap R K} {i j : K}

/-- Inverse substitution, given actual inverse data c for p.im. -/
def changeCoordinates (p : AdjoinI R) (c : R) (_inverse : p.im*c = 1) (q : AdjoinI R) : AdjoinI R :=
  ⟨q.re + -(q.im*c*p.re), q.im*c⟩

theorem eval_changeCoordinates (p : AdjoinI R) {c : R} (hc : p.im*c = 1)
    (q : AdjoinI R) : (extension R).eval p (changeCoordinates p c hc q) = q := by
  rw [eval_change_coords]
  apply AdjoinI.ext
  · change q.re + -(q.im*c*p.re) + q.im*c*p.re = q.re
    rw [add_assoc, neg_add_cancel, add_zero]
  · change q.im*c*p.im = q.im
    rw [mul_assoc, mul_comm c, hc, mul_one]

theorem changeCoordinates_eval (p : AdjoinI R) {c : R} (hc : p.im*c = 1)
    (q : AdjoinI R) : changeCoordinates p c hc ((extension R).eval p q) = q := by
  rw [eval_change_coords]
  have h : q.im*p.im*c = q.im := by rw [mul_assoc, hc, mul_one]
  apply AdjoinI.ext
  · change q.re + q.im*p.re + -(q.im*p.im*c*p.re) = q.re
    rw [h, add_assoc, add_neg_cancel, add_zero]
  · exact h

/-- Necessary and sufficient conditions for a second complex generator.
This is a proposition; an inverse is supplied as data only for computation. -/
theorem IsComplex.generator_iff (hi : IsComplex s i) (p : AdjoinI R) :
    IsComplex s (s.eval i p) ↔
      Quadratic.IsUnit p.im ∧ p.re+p.re = 0 ∧ p.im*p.im = 1+p.re*p.re := by
  constructor
  · intro hj
    obtain ⟨c,hc⟩ := hi.generator_inverse hj rfl
    have hs : p*p = AdjoinI.ofScalar (-1) := by
      apply hi.eval_injective
      rw [s.eval_mul hi.1, hj.1, s.eval_ofScalar, s.map_neg, s.map_one]
    exact ⟨⟨c,hc⟩,(square_coefficients p hc).mp hs⟩
  · rintro ⟨⟨c,hc⟩,ha,hb⟩
    have hs := (square_coefficients p hc).mpr ⟨ha,hb⟩
    constructor
    · rw [← s.eval_mul hi.1, hs, s.eval_ofScalar, s.map_neg, s.map_one]
    · intro x
      obtain ⟨q,hq⟩ := (hi.2 x).exists_witness
      refine ⟨⟨changeCoordinates p c hc q, ?_⟩, ?_⟩
      · change s.eval (s.eval i p) (changeCoordinates p c hc q) = x
        change s.eval i q = x at hq
        rw [← s.eval_change hi.1 rfl, eval_changeCoordinates p hc, hq]
      · intro a b h₁ h₂
        have e : (extension R).eval p a = (extension R).eval p b :=
          hi.eval_injective ((s.eval_change hi.1 rfl a).trans (h₁.trans
            (h₂.symm.trans (s.eval_change hi.1 rfl b).symm)))
        exact (changeCoordinates_eval p hc a).symm.trans
          ((congrArg (changeCoordinates p c hc) e).trans (changeCoordinates_eval p hc b))

/-- The weakening of doubling cancellation which governs real-coordinate
independence, not uniqueness of the trace equation. -/
def RealPartRigid (R : Type u) [CommRing R] : Prop :=
  ∀ a : R, a+a = 0 → Quadratic.IsUnit (1+a) → a = 0

theorem realPartRigid_of_cancelDouble (two : CancelDouble R) : RealPartRigid R :=
  fun a h _ => (cancelDouble_iff.mp two) a h

private theorem add_one_square {a : R} (ha : a+a = 0) : (1+a)*(1+a) = 1+a*a := by
  rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, add_assoc,
    ← add_assoc a a, ha, zero_add]

private theorem unit_add_one {a b : R} (ha : a+a = 0)
    (hb : b*b = 1+a*a) (hu : Quadratic.IsUnit b) : Quadratic.IsUnit (1+a) := by
  obtain ⟨c,hc⟩ := hu
  refine ⟨(1+a)*(c*c), ?_⟩
  rw [← mul_assoc, add_one_square ha, ← hb, mul_mul_mul_comm b b c c, hc, one_mul]

namespace Frame
variable (F : Frame s)

/-- Construction of the new frame from the old frame and a scalar inverse.
The reader never chooses an inverse from a proposition. -/
def rebase (hi : IsComplex s F.I) (p : AdjoinI R) (c : R)
    (hc : p.im*c = 1) (ha : p.re+p.re = 0) (hb : p.im*p.im = 1+p.re*p.re) :
    Frame s :=
  .complex (s.eval F.I p) ((hi.generator_iff p).mpr ⟨⟨c,hc⟩,ha,hb⟩).1
    (fun x => changeCoordinates p c hc (F.coords x))
    (fun x => by rw [← s.eval_change hi.1 rfl, eval_changeCoordinates p hc, F.build])
    (fun q => by
      rw [← s.eval_change hi.1 rfl]
      have h : F.coords (s.eval F.I ((extension R).eval p q)) = (extension R).eval p q :=
        hi.eval_injective (F.build _)
      rw [h,changeCoordinates_eval p hc])

theorem rebase_coords (hi : IsComplex s F.I) (p : AdjoinI R) (c : R)
    (hc : p.im*c = 1) (ha : p.re+p.re = 0) (hb : p.im*p.im = 1+p.re*p.re)
    (x : K) : (F.rebase hi p c hc ha hb).coords x = changeCoordinates p c hc (F.coords x) := rfl

/-- Compare two arbitrary frames exactly; no cancellation assumption. -/
theorem re_agree_iff (G : Frame s) :
    (∀ x, F.re x = G.re x) ↔ F.re G.I = 0 :=
  ⟨fun h => (h G.I).trans G.re_I, fun h => F.re_of_axis G h⟩

/-- Given a complex model, all frames have the same real coordinates
exactly when the base is real-part rigid. A real model alone has no
such extra condition. -/
theorem re_independent_iff (hi : IsComplex s F.I) :
    (∀ (G : Frame s) (x : K), F.re x = G.re x) ↔ RealPartRigid R := by
  constructor
  · intro h a ha hu
    obtain ⟨c,hc⟩ := hu
    let p : AdjoinI R := ⟨a,1+a⟩
    let G := F.rebase hi p c hc ha (add_one_square ha)
    have e : F.coords G.I = p := hi.eval_injective (F.build _)
    exact (congrArg AdjoinI.re e).symm.trans ((h G G.I).trans G.re_I)
  · intro h G
    apply (F.re_agree_iff G).mpr
    cases G with
    | real read b r => exact congrArg AdjoinI.re F.coords_zero
    | complex j sq read b r =>
      let p := F.coords j
      have hj := Frame.complex_model (s := s) sq read b r
      have he : IsComplex s (s.eval F.I p) := F.build j ▸ hj
      obtain ⟨hu,ha,hb⟩ := (hi.generator_iff p).mp he
      exact h p.re ha (unit_add_one ha hb hu)

/-- In the rank-one real model there is no extra ring hypothesis. -/
theorem re_independent_of_real (G : Frame s) (h : IsReal s) (x : K) :
    F.re x = G.re x := by
  obtain ⟨a,rfl⟩ := (h x).exists_witness
  exact (F.re_scalar a).trans (G.re_scalar a).symm

/-- Rigidity is sufficient for arbitrary frames, with no extra complex tag. -/
theorem re_independent_of_rigid (G : Frame s) (rigid : RealPartRigid R)
    (x : K) : F.re x = G.re x := by
  cases F with
  | real read b r => exact (Frame.real read b r).re_independent_of_real G (real_model read b r) x
  | complex i sq read b r =>
    exact ((Frame.complex i sq read b r).re_independent_iff (complex_model sq read b r)).mpr rigid G x

end Frame
end Tsumugi.RCLike
