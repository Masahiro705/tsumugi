import Tsumugi.RCLike.Model

/-!
# Field laws from a relative scalar model

Every inverse below is witnessed locally in Prop. The complex branch has
an exact extra condition over a field: no element of the base squares to
−1. The stronger sum-of-squares property is convenient for existing models.
-/

namespace Tsumugi.RCLike

universe u v
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K]
  {s : ScalarMap R K} {i : K}

theorem ScalarMap.nontrivial_of_injective [NontrivialSemiring R] (h : Function.Injective s) :
    NontrivialSemiring K where
  zero_ne_one e := zero_ne_one (h (s.map_zero.trans (e.trans s.map_one.symm)))

theorem IsRCLike.nontrivial [NontrivialSemiring R] (h : IsRCLike s) :
    NontrivialSemiring K := s.nontrivial_of_injective h.injective

/-- It suffices that the product with one witness is the image of a unit. -/
theorem ScalarMap.exists_inv_of_product {x y : K} {a : R}
    (h : x * y = s a) (unit : ∃ b, a * b = 1) : ∃ z, x * z = 1 := by
  obtain ⟨b, hb⟩ := unit
  exact ⟨y * s b, by rw [← mul_assoc, h, ← s.map_mul, hb, s.map_one]⟩

/-- For a single inverse, one preimage is enough. -/
theorem ScalarMap.exists_inv_of_preimage [IsField R] {x : K}
    (hx : x ≠ 0) (hs : ∃ a, s a = x) : ∃ y, x * y = 1 := by
  obtain ⟨a, rfl⟩ := hs
  have ha : a ≠ 0 := fun e => hx ((congrArg s e).trans s.map_zero)
  exact ScalarMap.exists_inv_of_product (mul_one (s a)) (IsField.exists_inv a ha)

theorem IsReal.isField [IsField R] (h : IsReal s) : IsField K where
  toNontrivialSemiring := s.nontrivial_of_injective h.injective
  exists_inv x hx := ScalarMap.exists_inv_of_preimage hx (h x).exists_witness

/-- This implication has a negative conclusion. One can argue under a
putative nonzero denominator without a general decision procedure for zero. -/
theorem normSq_ne_zero_of_no_root [IsField R] (noRoot : ∀ a : R, a*a ≠ -1)
    {p : AdjoinI R} (hp : p ≠ 0) : p.normSq ≠ 0 := by
  intro h
  change p.re*p.re + p.im*p.im = 0 at h
  have hz : p.im = 0 → False := by
    intro he
    have hn : p.re ≠ 0 := fun e => hp (AdjoinI.ext e he)
    rw [he, zero_mul, add_zero] at h
    exact mul_ne_zero hn hn h
  obtain ⟨b, hb⟩ := IsField.exists_inv p.im hz
  apply noRoot (p.re * b)
  have e := congrArg (fun a => a * (b*b)) h
  change (p.re*p.re + p.im*p.im) * (b*b) = 0 * (b*b) at e
  rw [add_mul, mul_mul_mul_comm p.re p.re, mul_mul_mul_comm p.im p.im,
    hb, one_mul, zero_mul, add_comm] at e
  exact (neg_eq_of_add_eq_zero e).symm

/-- Only a presentation of this particular scalar is needed. -/
theorem ScalarMap.exists_inv_of_eval [IsField R] {x : K} (hi : i*i = -1)
    (hx : x ≠ 0) (repr : ∃ p, s.eval i p = x)
    (noRoot : ∀ a : R, a*a ≠ -1) : ∃ y, x * y = 1 := by
  obtain ⟨p, hp⟩ := repr
  have hn : p ≠ 0 := by
    intro e
    apply hx
    rw [← hp, e]
    exact (s.eval_ofScalar i 0).trans s.map_zero
  have product : x * s.eval i p.conj = s p.normSq := by
    rw [← hp, ← s.eval_mul hi, AdjoinI.mul_conj, s.eval_ofScalar]
  exact ScalarMap.exists_inv_of_product product
    (IsField.exists_inv _ (normSq_ne_zero_of_no_root noRoot hn))

theorem IsComplex.isField_of_no_root [IsField R] (h : IsComplex s i)
    (noRoot : ∀ a : R, a*a ≠ -1) : IsField K where
  toNontrivialSemiring := s.nontrivial_of_injective h.injective
  exists_inv x hx := ScalarMap.exists_inv_of_eval (s := s) h.1 hx (h.2 x).exists_witness noRoot

/-- A base root would give two nonzero factors with zero product. -/
theorem IsComplex.no_root_of_isField [IsField K] (h : IsComplex s i) (a : R) : a*a ≠ -1 := by
  intro e
  have hn : (1 : R) ≠ 0 := fun eq =>
    one_ne_zero (s.map_one.symm.trans ((congrArg s eq).trans s.map_zero))
  have nonzero : ∀ p : AdjoinI R, p.im ≠ 0 → s.eval i p ≠ 0 := by
    intro p hi he
    exact hi (congrArg AdjoinI.im (h.eval_injective
      (he.trans ((s.eval_ofScalar i 0).trans s.map_zero).symm)))
  let p : AdjoinI R := ⟨a, 1⟩
  have hc : p.conj.im ≠ 0 := fun he =>
    hn ((neg_neg (1 : R)).symm.trans ((congrArg Neg.neg he).trans neg_zero))
  apply mul_ne_zero (nonzero p hn) (nonzero p.conj hc)
  have he : p.normSq = 0 := by
    change a*a + 1*1 = 0
    rw [e, one_mul, neg_add_cancel]
  rw [← s.eval_mul h.1, AdjoinI.mul_conj, s.eval_ofScalar, he, s.map_zero]

theorem IsComplex.isField_iff [IsField R] (h : IsComplex s i) :
    IsField K ↔ ∀ a : R, a*a ≠ -1 :=
  ⟨fun _ => h.no_root_of_isField, h.isField_of_no_root⟩

theorem no_root_of_anisotropic [NontrivialSemiring R] [AnisotropicSumSquares R]
    (a : R) : a*a ≠ -1 := by
  intro e
  have h : a*a + 1*1 = 0 := by rw [e, one_mul, neg_add_cancel]
  exact one_ne_zero (AnisotropicSumSquares.eq_zero h).2

theorem IsComplex.isField [IsField R] [AnisotropicSumSquares R] (h : IsComplex s i) :
    IsField K :=
  h.isField_of_no_root no_root_of_anisotropic

/-- The obstruction is conditional on having a complex presentation. -/
theorem IsRCLike.isField_iff [IsField R] (h : IsRCLike s) :
    IsField K ↔ ∀ j, IsComplex s j → ∀ a : R, a*a ≠ -1 := by
  constructor
  · exact fun _ _ hc => hc.no_root_of_isField
  · intro noRoot
    rcases IsRCLike.classification.mp h with hr | ⟨j, hc⟩
    · exact hr.isField
    · exact hc.isField_of_no_root (noRoot j hc)

theorem IsRCLike.isField [IsField R] [AnisotropicSumSquares R] (h : IsRCLike s) :
    IsField K :=
  h.isField_iff.mpr fun _ _ => no_root_of_anisotropic

end Tsumugi.RCLike
