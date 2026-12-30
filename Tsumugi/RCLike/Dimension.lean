import Tsumugi.RCLike.Model
import Tsumugi.Linear.Basis.Dimension

/-!
# Finite free modules from scalar coordinates

The scalar action belongs to the given map, so it is local to each statement.
Spanning only needs existence. Independence is coefficient uniqueness,
even over a semiring. Neither argument uses the square of the second vector.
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

private theorem basis_of_pointwise {xs : List V}
    (h : LinearIndependent A xs ∧ ∀ x : V, x ∈ span A xs) :
    (top A V).IsBasis xs :=
  ⟨h.1, Subspace.ext fun x => ⟨fun _ => trivial, fun _ => h.2 x⟩⟩

end

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K]
    {s : ScalarMap R K} {i : K}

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

/-- This form of the rank alternative avoids even function and proposition
extensionality. Coefficients, generators and the branch stay in Prop. -/
theorem IsRCLike.basis_cases (h : IsRCLike s) :
    letI := s.module
    (LinearIndependent R [(1 : K)] ∧ ∀ x : K, x ∈ span R [(1 : K)]) ∨
    ∃ j : K, LinearIndependent R [1, j] ∧ ∀ x : K, x ∈ span R [1, j] := by
  rcases h with hr | ⟨j, hj⟩
  · exact .inl hr.basis_pointwise
  · exact .inr ⟨j, ScalarMap.basis_pair_pointwise (s := s) hj.2⟩

theorem IsReal.basis (h : IsReal s) :
    letI := s.module
    (top R K).IsBasis [1] := by
  letI := s.module
  exact basis_of_pointwise h.basis_pointwise

theorem IsComplex.basis (h : IsComplex s i) :
    letI := s.module
    (top R K).IsBasis [1, i] := by
  letI := s.module
  exact basis_of_pointwise (ScalarMap.basis_pair_pointwise (s := s) h.2)

theorem IsReal.dimension (h : IsReal s) :
    letI := s.module
    (top R K).HasDimension 1 :=
  ⟨[1], h.basis, rfl⟩

theorem IsComplex.dimension (h : IsComplex s i) :
    letI := s.module
    (top R K).HasDimension 2 :=
  ⟨[1, i], h.basis, rfl⟩

/-- The alternative stays in Prop. No dimension function or orientation is
selected, and over the zero ring the two alternatives may overlap. -/
theorem IsRCLike.dimension (h : IsRCLike s) :
    letI := s.module
    (top R K).HasDimension 1 ∨ (top R K).HasDimension 2 := by
  rcases h with hr | ⟨j, hj⟩
  · exact .inl hr.dimension
  · exact .inr hj.dimension

end Tsumugi.RCLike
