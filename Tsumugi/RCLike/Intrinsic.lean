import Tsumugi.RCLike.Generators
import Tsumugi.RCLike.Model

/-!
# Intrinsic conjugation and quadratic norm

A coordinate change may be more general than changing a sign over a ring
with zero divisors. If j = a + b i is a second generator, b has an inverse
and 2ab = 0. Thus a = −a, exactly what conjugation needs. We do not cancel
2 until asserting uniqueness of the real part from the trace.
-/

namespace Tsumugi.RCLike

universe u v
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K]
  {s : ScalarMap R K} {i j x y z : K}

def extension (R : Type u) [CommRing R] : ScalarMap R (AdjoinI R) where
  toFun := AdjoinI.ofScalar
  map_add := AdjoinI.ofScalar_add
  map_mul := AdjoinI.ofScalar_mul
  map_one := rfl

theorem extension_eval (p : AdjoinI R) : (extension R).eval AdjoinI.i p = p :=
  (AdjoinI.decompose p).symm

theorem base_model (R : Type u) [CommRing R] : IsReal (ScalarMap.identity R) :=
  fun x => ⟨⟨x,rfl⟩, fun a b => a.trans b.symm⟩

theorem extension_model (R : Type u) [CommRing R] : IsComplex (extension R) AdjoinI.i :=
  ⟨AdjoinI.i_mul_i, fun x => ⟨⟨x,extension_eval x⟩, fun {p q} a b =>
    (extension_eval p).symm.trans (a.trans (b.symm.trans (extension_eval q)))⟩⟩

/-- Substitution needs the square relation, not a basis or coordinate reader. -/
theorem ScalarMap.eval_change (s : ScalarMap R K) (hi : i*i = -1)
    {p : AdjoinI R} (hp : s.eval i p = j)
    (q : AdjoinI R) : s.eval i ((extension R).eval p q) = s.eval j q := by
  change s.eval i (AdjoinI.ofScalar q.re + AdjoinI.ofScalar q.im * p) = _
  rw [s.eval_add, s.eval_mul hi, s.eval_ofScalar, s.eval_ofScalar, hp]
  rfl

/-- Substitute a new generator p into the old complex coordinates. -/
theorem eval_change_coords (p q : AdjoinI R) :
    (extension R).eval p q = ⟨q.re + q.im*p.re, q.im*p.im⟩ := by
  apply AdjoinI.ext
  · change q.re + (q.im*p.re + -(0*p.im)) = _
    rw [zero_mul, neg_zero, add_zero]
  · change 0 + (q.im*p.im + 0*p.re) = _
    rw [zero_mul, add_zero, zero_add]

/-- The equation p² = -1 amounts to two scalar conditions once the
imaginary coefficient has an inverse. -/
theorem square_coefficients (p : AdjoinI R) {c : R} (hc : p.im*c = 1) :
    p*p = AdjoinI.ofScalar (-1) ↔
      p.re+p.re = 0 ∧ p.im*p.im = 1+p.re*p.re := by
  constructor
  · intro h
    have him : (p.re+p.re)*p.im = 0 := by
      have e : p.re*p.im + p.im*p.re = 0 := congrArg AdjoinI.im h
      rw [mul_comm p.im p.re, ← add_mul] at e
      exact e
    have ha := congrArg (fun a => a*c) him
    rw [mul_assoc, hc, mul_one, zero_mul] at ha
    have hre : p.re*p.re + -(p.im*p.im) = -1 := congrArg AdjoinI.re h
    have e := congrArg (fun a => a+p.im*p.im) hre
    rw [add_assoc, neg_add_cancel, add_zero] at e
    have e' := congrArg (fun a => 1+a) e
    rw [← add_assoc, add_neg_cancel, zero_add] at e'
    exact ⟨ha,e'.symm⟩
  · rintro ⟨ha,hb⟩
    apply AdjoinI.ext
    · change p.re*p.re + -(p.im*p.im) = -1
      rw [hb, neg_add, add_left_comm, add_neg_cancel, add_zero]
    · change p.re*p.im + p.im*p.re = 0
      rw [mul_comm p.im p.re, ← add_mul, ha, zero_mul]

/-- The imaginary coefficient of any other complex generator is invertible. -/
theorem IsComplex.generator_inverse_of_repr (hi : IsComplex s i)
    {p : AdjoinI R} (hp : s.eval i p = j) (repr : ∃ q, s.eval j q = i) :
    ∃ c : R, p.im * c = 1 := by
  obtain ⟨q,hq⟩ := repr
  have e : (extension R).eval p q = AdjoinI.i :=
    hi.eval_injective ((s.eval_change hi.1 hp q).trans (hq.trans (s.eval_i _).symm))
  rw [eval_change_coords] at e
  exact ⟨q.im, (mul_comm _ _).trans (congrArg AdjoinI.im e)⟩

theorem IsComplex.generator_inverse (hi : IsComplex s i) (hj : IsComplex s j)
    {p : AdjoinI R} (hp : s.eval i p = j) : ∃ c : R, p.im * c = 1 :=
  hi.generator_inverse_of_repr hp (hj.2 i).exists_witness

theorem IsComplex.generator_conj (hi : IsComplex s i) (hj : IsComplex s j)
    {p : AdjoinI R} (hp : s.eval i p = j) : p.conj = -p := by
  obtain ⟨c,unit⟩ := hi.generator_inverse hj hp
  have sq : p*p = AdjoinI.ofScalar (-1) := by
    apply hi.eval_injective
    rw [s.eval_mul hi.1, hp, hj.1, s.eval_ofScalar, s.map_neg, s.map_one]
  have ha := ((square_coefficients p unit).mp sq).1
  exact AdjoinI.ext (neg_eq_of_add_eq_zero ha).symm rfl

private theorem change_conj {p : AdjoinI R} (h : p.conj = -p) (q : AdjoinI R) :
    ((extension R).eval p q).conj = (extension R).eval p q.conj := by
  have e : p.re = -p.re := congrArg AdjoinI.re h
  apply AdjoinI.ext
  · change q.re + (q.im * p.re + -(0 * p.im)) = q.re + (-q.im * p.re + -(0 * p.im))
    rw [neg_mul, ← mul_neg q.im p.re, ← e]
  · change -((extension R).eval p q).im = _
    rw [eval_change_coords, eval_change_coords]
    exact (neg_mul _ _).symm

/-- This relation mentions neither an external conjugation nor a preferred root. -/
def ConjAt (s : ScalarMap R K) (x y : K) : Prop :=
  (IsReal s ∧ x = y) ∨
  ∃ j, IsComplex s j ∧ ∃ p, s.eval j p = x ∧ s.eval j p.conj = y

theorem ConjAt.scalar (h : ConjAt s x y) {a : R} (e : s a = x) : x = y := by
  rcases h with ⟨_,he⟩ | ⟨k,hk,p,hp,rfl⟩
  · exact he
  have ep : p = AdjoinI.ofScalar a :=
    hk.eval_injective (hp.trans (e.symm.trans (s.eval_ofScalar k a).symm))
  have he : p.conj = p := by rw [ep]; exact AdjoinI.ext rfl neg_zero
  rw [he, hp]

theorem ConjAt.unique (h : ConjAt s x y) (k : ConjAt s x z) : y = z := by
  rcases h with ⟨hr,rfl⟩ | ⟨i,hi,p,hp,rfl⟩
  · obtain ⟨_,ha⟩ := (hr x).exists_witness
    exact k.scalar ha
  rcases k with ⟨hr,rfl⟩ | ⟨j,hj,q,hq,rfl⟩
  · obtain ⟨_,ha⟩ := (hr x).exists_witness
    exact (ConjAt.scalar (.inr ⟨i,hi,p,hp,rfl⟩) ha).symm
  obtain ⟨t,ht⟩ := (hi.2 j).exists_witness
  have e : p = (extension R).eval t q :=
    hi.eval_injective (hp.trans (hq.symm.trans (s.eval_change hi.1 ht q).symm))
  rw [e, change_conj (hi.generator_conj hj ht), s.eval_change hi.1 ht]

/-- In any admissible basis conjugation negates the entire imaginary
summand. This description is valid even when doubling has a kernel. -/
theorem ScalarMap.HasBasis.conjAt {ds : List K} (hb : s.HasBasis ds)
    (sq : ∀ e ∈ ds, e*e = -1) (mixed : ds.Pairwise (fun e v => ∃ a, s a = v*e))
    (a : R) {v : K} (hv : letI := s.module; v ∈ Subspace.span R ds) :
    ConjAt s (s a + v) (s a + -v) := by
  cases ds with
  | nil =>
    have e : v = 0 := hv
    exact .inl ⟨ScalarMap.hasBasis_nil_iff.mp hb, by rw [e, neg_zero]⟩
  | cons i ds =>
    have hi := sq i (.head _)
    have reduced := hb.reduce hi (List.pairwise_cons.mp mixed).1
    have hc : IsComplex s i := ⟨hi,ScalarMap.hasBasis_singleton_iff.mp reduced⟩
    letI := s.module
    obtain ⟨b,he⟩ := s.imaginary_product sq mixed hv (Subspace.mem_span R (.head _))
    have ev := s.direction_eq hi he
    refine .inr ⟨i,hc,⟨a,-b⟩,?_,?_⟩
    · exact congrArg (s a + ·) ev.symm
    · change s a + s (- -b) * i = _
      rw [s.map_neg, neg_mul, ← ev]

/-- A single decomposition gives the conjugate, the trace and the
quadratic norm simultaneously. No case split on the scalar model. -/
theorem IsRCLike.values (h : IsRCLike s) (x : K) :
    ∃ y, ConjAt s x y ∧ (∃ a, s (a+a) = x+y) ∧ (∃ q, s q = x*y) := by
  obtain ⟨ds,hb,sq,mixed⟩ := h
  obtain ⟨a,v,hv,rfl⟩ := s.decompose_of_mem_span (hb.2 x)
  obtain ⟨b,he⟩ := s.imaginary_product sq mixed hv hv
  refine ⟨_,hb.conjAt sq mixed a hv, ⟨a,?_⟩, ⟨a*a + -b,?_⟩⟩
  · rw [s.map_add, add_add_add_comm (s a) v, add_neg_cancel, add_zero]
  · rw [s.map_add, s.map_mul, s.map_neg, he, add_mul, mul_add, mul_add, mul_neg, mul_neg,
      mul_comm v (s a), add_assoc, ← add_assoc (-(s a * v)), neg_add_cancel, zero_add]

theorem IsRCLike.conj_unique (h : IsRCLike s) (x : K) : HasUnique (ConjAt s x) := by
  obtain ⟨y,hy,_⟩ := h.values x
  exact ⟨⟨y,hy⟩, fun a b => a.unique b⟩

/-- Intrinsic squared norm, even if no coordinate functions have been supplied. -/
def NormSqAt (s : ScalarMap R K) (x : K) (a : R) : Prop :=
  ∃ y, ConjAt s x y ∧ s a = x * y

def ReAt (s : ScalarMap R K) (x : K) (a : R) : Prop :=
  ∃ y, ConjAt s x y ∧ s (a+a) = x + y

theorem IsRCLike.normSq_unique (h : IsRCLike s) (x : K) : HasUnique (NormSqAt s x) := by
  obtain ⟨y,hy,_,a,ha⟩ := h.values x
  refine ⟨⟨a,y,hy,ha⟩, ?_⟩
  rintro b d ⟨w,hw,hb⟩ ⟨z,hz,hd⟩
  apply h.injective
  rw [hb, hd, hw.unique hz]

/-- Existence of a real part is independent of cancellation of doubling. -/
theorem IsRCLike.re_exists (h : IsRCLike s) (x : K) : ∃ a, ReAt s x a := by
  obtain ⟨y,hy,⟨a,ha⟩,_⟩ := h.values x
  exact ⟨a,y,hy,ha⟩

theorem IsRCLike.re_unique (h : IsRCLike s) (two : CancelDouble R) (x : K) :
    HasUnique (ReAt s x) := by
  refine ⟨h.re_exists x, ?_⟩
  rintro a b ⟨y,hy,ha⟩ ⟨z,hz,hb⟩
  apply two
  apply h.injective
  rw [ha, hb, hy.unique hz]

/-- The trace equation has a unique solution everywhere exactly when it
has a unique solution at zero. This criterion concerns the trace graph,
independently of other ways to compute real coordinates. -/
theorem IsRCLike.re_unique_zero_iff (h : IsRCLike s) :
    HasUnique (ReAt s 0) ↔ CancelDouble R := by
  refine ⟨fun hu => cancelDouble_iff.mpr ?_, fun two => h.re_unique two 0⟩
  intro a e
  obtain ⟨y,hy⟩ := (h.conj_unique 0).exists_witness
  have he := hy.scalar s.map_zero
  refine hu.unique ⟨y,hy,?_⟩ ⟨y,hy,?_⟩
  · rw [e, s.map_zero, zero_add, he]
  · rw [add_zero, s.map_zero, zero_add, he]

end Tsumugi.RCLike
