import Tsumugi.RCLike.Directions

/-!
# Products on spans and redundant generating lists

The characterization in terms of generators only requires separation of
scalars from imaginary combinations. The product lemma allows two different
lists, with no assumption about a basis of either span.
-/

namespace Tsumugi.RCLike
open Subspace

universe u v
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K]
  {s : ScalarMap R K} {i : K} {ds : List K}

/-- Separate the scalar coordinate of just one vector. No freeness or
multiplication law for the directions is needed. -/
theorem ScalarMap.decompose_of_mem_span {x : K}
    (hx : letI := s.module; x ∈ span R (1 :: ds)) :
    letI := s.module
    ∃ a : R, ∃ v ∈ span R ds, s a + v = x := by
  letI := s.module
  let S := span R ds
  have h : span R (1 :: ds) ≤ S.adjoin 1 :=
    span_le (List.forall_mem_cons.mpr ⟨S.mem_adjoin 1, fun _ hv =>
      S.le_adjoin 1 (mem_span R hv)⟩)
  obtain ⟨a,v,hv,e⟩ := h hx
  change x = s a * 1 + v at e
  rw [mul_one] at e
  exact ⟨a,v,hv,e.symm⟩

/-- Extend a single column of the product table by linearity. -/
private theorem ScalarMap.product_column {x y : K}
    (row : ∀ v ∈ ds, ∃ a, s a = v*y)
    (hx : letI := s.module; x ∈ span R ds) : ∃ a, s a = x*y := by
  letI := s.module
  let S : Subspace R K := {
    carrier v := ∃ a, s a = v*y
    zero_mem := ⟨0,s.map_zero.trans (zero_mul y).symm⟩
    add_mem := by
      rintro u v ⟨a,ha⟩ ⟨b,hb⟩
      exact ⟨a+b, by rw [s.map_add, ha, hb, add_mul]⟩
    smul_mem := by
      rintro a v ⟨b,hb⟩
      refine ⟨a*b, ?_⟩
      change s (a*b) = s a * v * y
      rw [s.map_mul, hb, mul_assoc] }
  exact span_le (S := S) row hx

/-- Testing products of generators is sufficient for the entire pair of
spans. The lists can differ. There is no square or independence condition. -/
theorem ScalarMap.product_of_spans {xs ys : List K} {x y : K}
    (products : ∀ v ∈ xs, ∀ w ∈ ys, ∃ a, s a = v*w)
    (hx : letI := s.module; x ∈ span R xs)
    (hy : letI := s.module; y ∈ span R ys) : ∃ a, s a = x*y := by
  apply s.product_column _ hx
  intro v hv
  rw [mul_comm]
  apply s.product_column _ hy
  intro w hw
  rw [mul_comm]
  exact products v hv w hw

/-- One triangle and the diagonal of a symmetric multiplication table
suffice. There is no requirement that the entries be distinct. -/
theorem ScalarMap.products (diagonal : ∀ e ∈ ds, ∃ a, s a = e*e)
    (mixed : ds.Pairwise (fun e v => ∃ a, s a = v*e)) :
    ∀ v ∈ ds, ∀ w ∈ ds, ∃ a, s a = v*w := by
  induction mixed with
  | nil => exact List.forall_mem_nil _
  | @cons e es row _ ih =>
    refine List.forall_mem_cons.mpr ?_
    constructor
    · refine List.forall_mem_cons.mpr ⟨diagonal e (.head _), ?_⟩
      intro w hw
      rw [mul_comm]
      exact row w hw
    · intro v hv
      exact List.forall_mem_cons.mpr ⟨row v hv, ih (fun w hw => diagonal w (.tail e hw)) v hv⟩

/-- The multiplication rule of the imaginary submodule, independent of
freeness, spanning all of K, or choosing an imaginary unit. -/
theorem ScalarMap.imaginary_product {x y : K}
    (sq : ∀ e ∈ ds, e*e = -1)
    (mixed : ds.Pairwise (fun e v => ∃ a, s a = v*e))
    (hx : letI := s.module; x ∈ span R ds)
    (hy : letI := s.module; y ∈ span R ds) : ∃ a, s a = x*y :=
  s.product_of_spans (s.products (fun e he => ⟨-1, by rw [s.map_neg, s.map_one, sq e he]⟩)
    mixed) hx hy

/-- A root of −1 exchanges the two coordinate axes up to sign. To prove
independence it suffices to detect the scalar coefficient alone. -/
theorem ScalarMap.independent_pair_iff (hi : i*i = -1) :
    (letI := s.module; LinearIndependent R [1, i]) ↔
      ∀ a b, s a = s b * i → a = 0 := by
  letI := s.module
  constructor
  · intro ind a b h
    have e : a • (1 : K) + (0 : R) • i = (0 : R) • (1 : K) + b • i := by
      rw [zero_smul, zero_smul, add_zero, zero_add]
      exact (mul_one _).trans h
    exact (pair_coefficients ind e).1
  · intro sep
    apply (linearIndependent_iff_independentOver R _).mpr
    refine ⟨?_, ?_, trivial⟩
    · intro a ha
      apply sep a 0
      change s a * 1 = 0 at ha
      rw [mul_one] at ha
      rw [ha, s.map_zero, zero_mul]
    · rintro b ⟨a,z,hz,e⟩
      change s b * i = s a * 1 + z at e
      rw [show z = 0 from hz, add_zero, mul_one] at e
      exact sep b (-a) (s.direction_eq hi e.symm)

/-- An equivalent test allows redundant generators. Only the scalar part
must be unique. This is stronger than asking for the two images to
intersect trivially when the given scalar map has a kernel. -/
theorem IsRCLike.iff_generators :
    letI := s.module
    IsRCLike s ↔ ∃ ds : List K, (∀ x : K, x ∈ span R (1 :: ds)) ∧
      (∀ a, s a ∈ span R ds → a = 0) ∧
      (∀ e ∈ ds, e * e = -1) ∧ ds.Pairwise (fun e v => ∃ a, s a = v * e) := by
  letI := s.module
  constructor
  · intro h
    rcases h.reduce with hb | ⟨i, hi, hb⟩
    · exact ⟨[], hb.2, (fun _ ha => h.injective (Eq.trans ha s.map_zero.symm)),
        (fun _ he => nomatch he), .nil⟩
    · refine ⟨[i], hb.2, ?_, List.forall_mem_cons.mpr ⟨hi, List.forall_mem_nil _⟩,
        .cons (fun _ he => nomatch he) .nil⟩
      rintro a ⟨b,z,hz,e⟩
      rw [show z = 0 from hz, add_zero] at e
      exact (s.independent_pair_iff hi).mp hb.1 a b e
  · rintro ⟨ds,sp,sep,sq,mixed⟩
    cases ds with
    | nil =>
      apply ScalarMap.HasBasis.isRCLike_nil
      refine ⟨(linearIndependent_iff_independentOver R _).mpr ⟨?_,trivial⟩, sp⟩
      intro a e
      change s a * 1 = 0 at e
      rw [mul_one] at e
      exact sep a e
    | cons i ds =>
      have hi := sq i (.head _)
      have ind : LinearIndependent R [1,i] := by
        apply (s.independent_pair_iff hi).mpr
        intro a b e
        apply sep
        rw [e]
        exact (span R (i :: ds)).smul_mem b (mem_span R (.head _))
      exact (s.basis_pair_of_products hi (List.pairwise_cons.mp mixed).1 ind sp).isRCLike_singleton hi

end Tsumugi.RCLike
