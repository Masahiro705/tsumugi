import Tsumugi.RCLike.Directions
import Tsumugi.Algebra.Numbers.AdjoinI

/-!
# Classification of relative scalar models

The definition in Directions uses neither of the two models below.
The base R is a parameter. For R = ℚ this describes ℚ and ℚ(i), without
asserting completeness. Unique representation is stated for each vector
separately. Even a simultaneous family of coordinate functions is not
required to use the following propositions.
-/

namespace Tsumugi.RCLike
open Subspace

universe u v
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K]

def ScalarMap.eval (s : ScalarMap R K) (i : K) (p : AdjoinI R) : K :=
  s p.re + s p.im * i

def IsReal (s : ScalarMap R K) : Prop :=
  ∀ x : K, HasUnique (fun a : R => s a = x)

def IsComplex (s : ScalarMap R K) (i : K) : Prop :=
  i*i = -1 ∧ ∀ x : K, HasUnique (fun p : AdjoinI R => s p.re + s p.im * i = x)

namespace ScalarMap
variable (s : ScalarMap R K)

theorem eval_ofScalar (i : K) (a : R) : s.eval i (AdjoinI.ofScalar a) = s a := by
  change s a + s 0 * i = _
  rw [s.map_zero, zero_mul, add_zero]

theorem eval_i (i : K) : s.eval i AdjoinI.i = i := by
  change s 0 + s 1 * i = i
  rw [s.map_zero, s.map_one, one_mul, zero_add]

theorem eval_add (i : K) (p q : AdjoinI R) :
    s.eval i (p+q) = s.eval i p + s.eval i q := by
  rw [eval, AdjoinI.re_add, AdjoinI.im_add, s.map_add, s.map_add, add_mul,
    add_add_add_comm, eval, eval]

theorem eval_mul {i : K} (hi : i*i = -1) (p q : AdjoinI R) :
    s.eval i (p*q) = s.eval i p * s.eval i q := by
  unfold eval
  rw [AdjoinI.re_mul, AdjoinI.im_mul, s.map_add, s.map_add, s.map_neg,
    s.map_mul, s.map_mul, s.map_mul, s.map_mul, add_mul, add_mul, mul_add, mul_add,
    mul_mul_mul_comm (s p.im) i (s q.im) i, hi, mul_neg, mul_one,
    mul_assoc (s p.re) (s q.im), mul_assoc (s p.im) (s q.re),
    mul_assoc (s p.im) i, mul_comm i (s q.re), add_comm (s p.im * (s q.re * i)),
    add_add_add_comm]

end ScalarMap

variable {s : ScalarMap R K} {i : K}

theorem IsReal.injective (h : IsReal s) : Function.Injective s :=
  fun {_ _} e => (h _).unique e rfl

theorem IsComplex.eval_injective (h : IsComplex s i) : Function.Injective (s.eval i) :=
  fun {_ _} e => (h.2 _).unique e rfl

theorem IsComplex.injective (h : IsComplex s i) : Function.Injective s := by
  intro a b e
  apply AdjoinI.ofScalar_inj.mp
  apply h.eval_injective
  rw [s.eval_ofScalar, s.eval_ofScalar, e]

theorem IsReal.basis_pointwise (h : IsReal s) :
    letI := s.module
    LinearIndependent R [(1 : K)] ∧ ∀ x : K, x ∈ span R [(1 : K)] := by
  letI := s.module
  constructor
  · apply independent_singleton
    intro a b e
    change s a * 1 = s b * 1 at e
    rw [mul_one, mul_one] at e
    exact h.injective e
  · intro x
    obtain ⟨_, ha⟩ := (h x).exists_witness
    exact ScalarMap.mem_span_one (s := s) ha

/-- Unique coordinates give a basis even for generators with a different
multiplication law. -/
theorem ScalarMap.basis_pair_pointwise
    (h : ∀ x : K, HasUnique (fun p : AdjoinI R => s p.re + s p.im * i = x)) :
    letI := s.module
    LinearIndependent R [1, i] ∧ ∀ x : K, x ∈ span R [1, i] := by
  letI := s.module
  constructor
  · apply independent_pair
    intro a b c d e
    change s a * 1 + s b * i = s c * 1 + s d * i at e
    rw [mul_one, mul_one] at e
    have eq : (⟨a,b⟩ : AdjoinI R) = ⟨c,d⟩ := (h _).unique e rfl
    exact ⟨congrArg AdjoinI.re eq, congrArg AdjoinI.im eq⟩
  · intro x
    obtain ⟨p, hp⟩ := (h x).exists_witness
    exact ScalarMap.mem_span_pair (s := s) hp

/-- Extract one scalar representative without assuming independence. -/
theorem ScalarMap.scalar_of_mem_span_one {x : K}
    (h : letI := s.module; x ∈ span R [(1 : K)]) : ∃ a, s a = x := by
  obtain ⟨a,z,hz,e⟩ := h
  change x = s a * 1 + z at e
  rw [show z = 0 from hz, add_zero, mul_one] at e
  exact ⟨a, e.symm⟩

/-- Extract a representative for one vector without a global spanning
hypothesis, a uniqueness proof or a square relation. -/
theorem ScalarMap.eval_of_mem_span_pair {x : K}
    (h : letI := s.module; x ∈ span R [1, i]) : ∃ p, s.eval i p = x := by
  obtain ⟨b,y,hy,ex⟩ := h
  obtain ⟨a,ha⟩ := s.scalar_of_mem_span_one hy
  exact ⟨⟨a,b⟩, (add_comm _ _).trans ((congrArg (s b * i + ·) ha).trans ex.symm)⟩

theorem ScalarMap.eval_injective_of_independent
    (ind : letI := s.module; LinearIndependent R [1, i]) : Function.Injective (s.eval i) := by
  letI := s.module
  intro p q e
  have eq : p.re • (1 : K) + p.im • i = q.re • (1 : K) + q.im • i := by
    change s p.re * 1 + s p.im * i = s q.re * 1 + s q.im * i
    rw [mul_one, mul_one]
    exact e
  obtain ⟨hr,hi⟩ := pair_coefficients ind eq
  exact AdjoinI.ext hr hi

/-- With no imaginary direction the unique coordinate is the scalar itself. -/
theorem ScalarMap.hasBasis_nil_iff : s.HasBasis [] ↔ IsReal s :=
  ⟨fun hb x => ⟨s.scalar_of_mem_span_one (hb.2 x),
    fun a b => s.injective_of_independent hb.1 (a.trans b.symm)⟩, IsReal.basis_pointwise⟩

/-- The coordinate bijection for a pair uses no multiplication law on i. -/
theorem ScalarMap.hasBasis_singleton_iff :
    s.HasBasis [i] ↔ ∀ x : K, HasUnique (fun p : AdjoinI R => s p.re + s p.im * i = x) :=
  ⟨fun hb x => ⟨s.eval_of_mem_span_pair (hb.2 x),
    fun a b => s.eval_injective_of_independent hb.1 (a.trans b.symm)⟩, ScalarMap.basis_pair_pointwise⟩

/-- Empty and singleton families supply the two standard models. -/
theorem IsReal.isRCLike (h : IsReal s) : IsRCLike s :=
  ScalarMap.HasBasis.isRCLike_nil h.basis_pointwise

theorem IsComplex.isRCLike (h : IsComplex s i) : IsRCLike s :=
  ScalarMap.HasBasis.isRCLike_singleton (ScalarMap.basis_pair_pointwise h.2) h.1

/-- The former definition is now a classification theorem. No selection
of coordinates or decidability of equality on either ring is required. -/
theorem IsRCLike.classification : IsRCLike s ↔ IsReal s ∨ ∃ i, IsComplex s i := by
  constructor
  · intro h
    rcases h.reduce with hr | ⟨i,hi,hb⟩
    · exact .inl (ScalarMap.hasBasis_nil_iff.mp hr)
    · exact .inr ⟨i,hi,ScalarMap.hasBasis_singleton_iff.mp hb⟩
  · rintro (hr | ⟨_,hc⟩)
    · exact hr.isRCLike
    · exact hc.isRCLike

/-- Even a scalar preimage of i alone contradicts independence unless
the base ring is trivial. The square of i is irrelevant. -/
theorem ScalarMap.one_eq_zero_of_scalar_direction {a : R}
    (h : s a = i) (inj : Function.Injective (s.eval i)) : (1 : R) = 0 := by
  have e : (AdjoinI.i : AdjoinI R) = AdjoinI.ofScalar a :=
    inj ((s.eval_i i).trans (h.symm.trans (s.eval_ofScalar i a).symm))
  exact congrArg AdjoinI.im e

/-- Exact boundary for disjointness of the two models. -/
theorem ScalarMap.overlap_iff :
    (IsReal s ∧ ∃ i, IsComplex s i) ↔ (1 : R) = 0 := by
  constructor
  · rintro ⟨hr,i,hc⟩
    obtain ⟨a,ha⟩ := (hr i).exists_witness
    exact s.one_eq_zero_of_scalar_direction ha hc.eval_injective
  · intro h
    have hk := s.map_one.symm.trans ((congrArg s h).trans s.map_zero)
    exact ⟨hasBasis_nil_iff.mp (s.hasBasis_of_one_eq_zero h []), 0,
      by rw [zero_mul, hk, neg_zero],
      hasBasis_singleton_iff.mp (s.hasBasis_of_one_eq_zero h [0])⟩

end Tsumugi.RCLike
