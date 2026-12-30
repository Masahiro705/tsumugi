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

private theorem change_eval (hi : IsComplex s i) {p : AdjoinI R} (hp : s.eval i p = j)
    (q : AdjoinI R) : s.eval i ((extension R).eval p q) = s.eval j q := by
  change s.eval i (AdjoinI.ofScalar q.re + AdjoinI.ofScalar q.im * p) = _
  rw [s.eval_add, s.eval_mul hi.1, s.eval_ofScalar, s.eval_ofScalar, hp]
  rfl

private theorem change_im (p q : AdjoinI R) :
    ((extension R).eval p q).im = q.im * p.im := by
  change 0 + (q.im * p.im + 0 * p.re) = _
  rw [zero_mul, add_zero, zero_add]

theorem IsComplex.generator_conj (hi : IsComplex s i) (hj : IsComplex s j)
    {p : AdjoinI R} (hp : s.eval i p = j) : p.conj = -p := by
  obtain ⟨q,hq⟩ := (hj.2 i).exists_witness
  have e : (extension R).eval p q = AdjoinI.i :=
    hi.eval_injective ((change_eval hi hp q).trans (hq.trans (s.eval_i _).symm))
  have unit : p.im * q.im = 1 :=
    (mul_comm _ _).trans ((change_im p q).symm.trans (congrArg AdjoinI.im e))
  have sq : p*p = AdjoinI.ofScalar (-1) := by
    apply hi.eval_injective
    rw [s.eval_mul hi.1, hp, hj.1, s.eval_ofScalar, s.map_neg, s.map_one]
  have h : p.re * p.im + p.im * p.re = 0 := congrArg AdjoinI.im sq
  rw [mul_comm p.im p.re, ← add_mul] at h
  have ha : p.re + p.re = 0 := by
    have k := congrArg (fun a => a * q.im) h
    change (p.re + p.re) * p.im * q.im = 0 * q.im at k
    rwa [mul_assoc, unit, mul_one, zero_mul] at k
  exact AdjoinI.ext (neg_eq_of_add_eq_zero ha).symm rfl

private theorem change_conj {p : AdjoinI R} (h : p.conj = -p) (q : AdjoinI R) :
    ((extension R).eval p q).conj = (extension R).eval p q.conj := by
  have e : p.re = -p.re := congrArg AdjoinI.re h
  apply AdjoinI.ext
  · change q.re + (q.im * p.re + -(0 * p.im)) = q.re + (-q.im * p.re + -(0 * p.im))
    rw [neg_mul, ← mul_neg q.im p.re, ← e]
  · change -((extension R).eval p q).im = _
    rw [change_im, change_im]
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
    hi.eval_injective (hp.trans (hq.symm.trans (change_eval hi ht q).symm))
  rw [e, change_conj (hi.generator_conj hj ht), change_eval hi ht]

theorem IsRCLike.conj_unique (h : IsRCLike s) (x : K) : HasUnique (ConjAt s x) := by
  refine ⟨?_, fun a b => a.unique b⟩
  rcases h with hr | ⟨k,hk⟩
  · exact ⟨x,.inl ⟨hr,rfl⟩⟩
  obtain ⟨p,hp⟩ := (hk.2 x).exists_witness
  exact ⟨_,.inr ⟨k,hk,p,hp,rfl⟩⟩

/-- Intrinsic squared norm, even if no coordinate functions have been supplied. -/
def NormSqAt (s : ScalarMap R K) (x : K) (a : R) : Prop :=
  ∃ y, ConjAt s x y ∧ s a = x * y

def ReAt (s : ScalarMap R K) (x : K) (a : R) : Prop :=
  ∃ y, ConjAt s x y ∧ s (a+a) = x + y

theorem IsRCLike.normSq_unique (h : IsRCLike s) (x : K) : HasUnique (NormSqAt s x) := by
  constructor
  · rcases h with hr | ⟨k,hk⟩
    · obtain ⟨a,rfl⟩ := (hr x).exists_witness
      exact ⟨a*a,_,.inl ⟨hr,rfl⟩,s.map_mul a a⟩
    obtain ⟨p,hp⟩ := (hk.2 x).exists_witness
    refine ⟨p.normSq,_,.inr ⟨k,hk,p,hp,rfl⟩,?_⟩
    change s.eval k p = x at hp
    rw [← hp, ← s.eval_mul hk.1, AdjoinI.mul_conj, s.eval_ofScalar]
  · rintro a b ⟨y,hy,ha⟩ ⟨z,hz,hb⟩
    apply h.injective
    rw [ha, hb, hy.unique hz]

theorem IsRCLike.re_unique (h : IsRCLike s) (two : CancelDouble R) (x : K) :
    HasUnique (ReAt s x) := by
  constructor
  · rcases h with hr | ⟨k,hk⟩
    · obtain ⟨a,rfl⟩ := (hr x).exists_witness
      exact ⟨a,_,.inl ⟨hr,rfl⟩,s.map_add a a⟩
    obtain ⟨p,hp⟩ := (hk.2 x).exists_witness
    refine ⟨p.re,_,.inr ⟨k,hk,p,hp,rfl⟩,?_⟩
    change s.eval k p = x at hp
    have he : p + p.conj = AdjoinI.ofScalar (p.re + p.re) :=
      AdjoinI.ext rfl (add_neg_cancel p.im)
    rw [← hp, ← s.eval_add, he, s.eval_ofScalar]
  · rintro a b ⟨y,hy,ha⟩ ⟨z,hz,hb⟩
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
