import Tsumugi.RCLike.Scalar
import Tsumugi.Linear.Basis.Span

/-!
# Finite families of imaginary directions

The scalar vector is kept separate. Spanning and independence are pointwise
statements to avoid turning a proposition about coordinates into a choice
of a coordinate function or an equality of subspaces.
-/

namespace Tsumugi.RCLike
open Subspace

universe u v

section
open Coordinates
variable {A : Type u} {V : Type v} [Semiring A] [AddCommMonoid V] [Module A V]

/-- The one-generator test uses no subtraction or scalar multiplication law
beyond the given action. -/
theorem independent_singleton (v : V) (h : Function.Injective (fun a : A => a • v)) :
    LinearIndependent A [v] := by
  intro p q x y hx hy e
  change p first • v + 0 + x = q first • v + 0 + y at e
  rw [show x = 0 from hx, show y = 0 from hy, add_zero, add_zero, add_zero, add_zero] at e
  exact splitFin (h e) (fun j => Fin.elim0 j)

/-- Only uniqueness is needed. The two generators are arbitrary. -/
theorem independent_pair (v w : V)
    (h : ∀ a b c d : A, a • v + b • w = c • v + d • w → a = c ∧ b = d) :
    LinearIndependent A [v,w] := by
  intro p q x y hx hy e
  change p first • v + (p first.succ • w + 0) + x =
    q first • v + (q first.succ • w + 0) + y at e
  rw [show x = 0 from hx, show y = 0 from hy, add_zero, add_zero, add_zero, add_zero] at e
  have eq := h _ _ _ _ e
  exact splitFin eq.1 (splitFin eq.2 (fun j => Fin.elim0 j))

/-- Recover both coefficients over a semiring, even if further vectors
follow the first two. This is a pointwise argument at two indices. -/
theorem pair_coefficients {v w : V} {xs : List V}
    (ind : LinearIndependent A (v :: w :: xs)) {a b c d : A}
    (h : a • v + b • w = c • v + d • w) : a = c ∧ b = d := by
  let coeff (r t : A) := cons r (cons t (fun _ : Fin xs.length => (0 : A)))
  have eq := ind (coeff a b) (coeff c d) 0 0 rfl rfl
  have he : listCombination (v :: w :: xs) (coeff a b) + 0 =
      listCombination (v :: w :: xs) (coeff c d) + 0 := by
    change (a • v + (b • w + listCombination xs (fun _ => (0 : A)))) + 0 =
      (c • v + (d • w + listCombination xs (fun _ => (0 : A)))) + 0
    rw [listCombination_zero, add_zero, add_zero, add_zero, add_zero, h]
  exact ⟨eq he first, eq he first.succ⟩

/-- Scalar faithfulness of a single vector in a free family. -/
theorem injective_smul_of_independent {v : V} {xs : List V}
    (ind : LinearIndependent A (v :: xs)) : Function.Injective (fun a : A => a • v) := by
  intro a b e
  exact ind (cons a (fun _ => 0)) (cons b (fun _ => 0)) 0 0 rfl rfl
    (congrArg (fun x => x + listCombination xs (fun _ => (0 : A)) + 0) e) first

theorem independent_tail {v : V} {xs : List V}
    (ind : LinearIndependent A (v :: xs)) : LinearIndependent A xs := by
  intro p q x y hx hy e j
  apply ind (cons 0 p) (cons 0 q) x y hx hy _ j.succ
  change ((0 : A) • v + listCombination xs p) + x = ((0 : A) • v + listCombination xs q) + y
  rwa [zero_smul, zero_add, zero_add]

end

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K]
  {s : ScalarMap R K} {i j : K} {ds : List K}

/-- The scalar vector 1 followed by the listed directions is a basis. -/
def ScalarMap.HasBasis (s : ScalarMap R K) (ds : List K) : Prop :=
  letI := s.module
  LinearIndependent R (1 :: ds) ∧ ∀ x : K, x ∈ span R (1 :: ds)

/-- Use membership to avoid extensionality until converting to `IsBasis`. -/
theorem ScalarMap.mem_span_one {a : R} {x : K} (h : s a = x) :
    letI := s.module
    x ∈ span R [(1 : K)] := by
  letI := s.module
  refine ⟨a, 0, rfl, ?_⟩
  change x = s a * 1 + 0
  rw [mul_one, add_zero, h]

theorem ScalarMap.mem_span_pair {a b : R} {x : K} (h : s a + s b * i = x) :
    letI := s.module
    x ∈ span R [1, i] := by
  letI := s.module
  exact ⟨b, s a, ScalarMap.mem_span_one (s := s) rfl, h.symm.trans (add_comm _ _)⟩

/-- All lengths are allowed, including zero. Squares are normalized separately,
so the mixed product test is needed only once per pair of distinct positions. -/
def IsRCLike (s : ScalarMap R K) : Prop :=
  ∃ ds : List K, s.HasBasis ds ∧ (∀ e ∈ ds, e * e = -1) ∧
    ds.Pairwise (fun e v => ∃ a, s a = v * e)

/-- Only one product and the square of its right factor are used.
In particular v need not itself be a square root of −1. -/
theorem ScalarMap.direction_eq {a : R} (hi : i*i = -1) (h : s a = j*i) :
    j = s (-a) * i := by
  rw [s.map_neg, neg_mul, h, mul_assoc, hi, mul_neg, mul_one, neg_neg]

/-- Only the products with a single direction have to be tested. There
is no independence hypothesis and the other generators may repeat. -/
theorem ScalarMap.span_pair_of_products (hi : i*i = -1)
    (mixed : ∀ v ∈ ds, ∃ a, s a = v*i) :
    letI := s.module
    span R (1 :: i :: ds) ≤ span R [1, i] := by
  letI := s.module
  apply spanFrom_le (S := span R [1, i]) (xs := ds) (fun {_} h => h)
  intro v hv
  obtain ⟨a,ha⟩ := mixed v hv
  rw [s.direction_eq hi ha]
  exact (span R [1,i]).smul_mem (-a) (mem_span R (.tail _ (.head _)))

/-- Two independent imaginary directions with such a product force 1 = 0.
We do not use independence from 1, spanning or even the square of j. -/
theorem ScalarMap.one_eq_zero_of_independent {a : R}
    (hi : i*i = -1) (h : s a = j*i)
    (ind : letI := s.module; LinearIndependent R (i :: j :: ds)) : (1 : R) = 0 := by
  letI := s.module
  have eq : (0 : R) • i + (1 : R) • j = (-a) • i + (0 : R) • j := by
    rw [zero_smul, zero_smul, zero_add, add_zero, one_smul]
    exact s.direction_eq hi h
  exact (pair_coefficients ind eq).2

/-- The rank bound uses nontriviality only to exclude 1 = 0. -/
theorem ScalarMap.length_le_one [NontrivialSemiring R]
    (ind : letI := s.module; LinearIndependent R ds)
    (sq : ∀ e ∈ ds, e*e = -1) (mixed : ds.Pairwise (fun e v => ∃ a, s a = v*e)) :
    ds.length ≤ 1 := by
  cases ds with
  | nil => exact Nat.zero_le _
  | cons e vs =>
    cases vs with
    | nil => exact Nat.le_refl _
    | cons v vs =>
      cases mixed with
      | cons row _ =>
        obtain ⟨a,ha⟩ := row v (.head _)
        exact False.elim (one_ne_zero (s.one_eq_zero_of_independent (sq e (.head _)) ha ind))

theorem ScalarMap.HasBasis.length_le_one [NontrivialSemiring R] (hb : s.HasBasis ds)
    (sq : ∀ e ∈ ds, e*e = -1) (mixed : ds.Pairwise (fun e v => ∃ a, s a = v*e)) :
    ds.length ≤ 1 := by
  letI := s.module
  exact s.length_le_one (independent_tail hb.1) sq mixed

/-- Faithfulness uses just independence at the scalar position. -/
theorem ScalarMap.injective_of_independent
    (ind : letI := s.module; LinearIndependent R (1 :: ds)) : Function.Injective s := by
  letI := s.module
  intro a b e
  exact injective_smul_of_independent ind (congrArg (· * (1 : K)) e)

theorem IsRCLike.injective (h : IsRCLike s) : Function.Injective s := by
  obtain ⟨_,hb,_⟩ := h
  exact s.injective_of_independent hb.1

/-- Extra generators may repeat. Uniqueness is only needed for the
coefficients at 1 and i. -/
theorem ScalarMap.basis_pair_of_products (hi : i*i = -1)
    (mixed : ∀ v ∈ ds, ∃ a, s a = v*i)
    (ind : letI := s.module; LinearIndependent R [1, i])
    (sp : letI := s.module; ∀ x : K, x ∈ span R (1 :: i :: ds)) :
    s.HasBasis [i] :=
  ⟨ind, fun x => s.span_pair_of_products hi mixed (sp x)⟩

/-- Reduce a nonempty list at its first entry. Only the first row of the
multiplication table is used. -/
theorem ScalarMap.HasBasis.reduce (h : s.HasBasis (i :: ds))
    (hi : i*i = -1) (mixed : ∀ v ∈ ds, ∃ a, s a = v*i) : s.HasBasis [i] := by
  letI := s.module
  exact s.basis_pair_of_products hi mixed
    (independent_pair 1 i (fun _ _ _ _ => pair_coefficients h.1)) h.2

/-- This reduction works also over the zero ring, where dropping dependent
directions cannot be justified by a contradiction from 1 = 0. -/
theorem IsRCLike.reduce (h : IsRCLike s) :
    s.HasBasis [] ∨ ∃ i, i*i = -1 ∧ s.HasBasis [i] := by
  obtain ⟨ds,hb,sq,mixed⟩ := h
  cases ds with
  | nil => exact .inl hb
  | cons i ds =>
    have hi := sq i (.head _)
    exact .inr ⟨i, hi, hb.reduce hi (List.pairwise_cons.mp mixed).1⟩

/-- Forget the multiplication law after reducing the list. -/
theorem IsRCLike.basis_cases (h : IsRCLike s) :
    letI := s.module
    (LinearIndependent R [(1 : K)] ∧ ∀ x : K, x ∈ span R [(1 : K)]) ∨
    ∃ j : K, LinearIndependent R [1, j] ∧ ∀ x : K, x ∈ span R [1, j] := by
  rcases h.reduce with hr | ⟨j,_,hj⟩
  · exact .inl hr
  · exact .inr ⟨j,hj⟩

/-- Empty and singleton witnesses do not require a choice of coordinates. -/
theorem ScalarMap.HasBasis.isRCLike_nil (hb : s.HasBasis []) : IsRCLike s :=
  ⟨[], hb, (fun _ he => nomatch he), .nil⟩

theorem ScalarMap.HasBasis.isRCLike_singleton (hb : s.HasBasis [i]) (hi : i*i = -1) :
    IsRCLike s :=
  ⟨[i], hb, List.forall_mem_cons.mpr ⟨hi, List.forall_mem_nil _⟩,
    .cons (fun _ he => nomatch he) .nil⟩

/-- Every list is a basis in the degenerate case. In particular a bound
on the given length cannot be part of a proof valid for all base rings. -/
theorem ScalarMap.hasBasis_of_one_eq_zero (s : ScalarMap R K)
    (h : (1 : R) = 0) (ds : List K) : s.HasBasis ds := by
  letI := s.module
  have trivialBase (a : R) : a = 0 :=
    (one_mul a).symm.trans ((congrArg (· * a) h).trans (zero_mul a))
  constructor
  · intro p q _ _ _ _ _ j
    exact (trivialBase (p j)).trans (trivialBase (q j)).symm
  · intro x
    rw [← one_smul (R := R) x, h, zero_smul]
    exact (span R _).zero_mem

end Tsumugi.RCLike
