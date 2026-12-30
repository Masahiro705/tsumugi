import Tsumugi.Linear.Rank
import Tsumugi.Linear.Matrix
import Tsumugi.Linear.Determinant.Adjugate
import Tsumugi.Linear.Solve

/-!
# Computing inverses using linear systems

Solve one system per column of the identity. If a column cannot be lifted,
the matrix has no right inverse. Transposition gives left inverses. For
square matrices direct finiteness certifies the second product. The
solver uses only decidable equality in the scalar field.
-/

namespace Tsumugi.Matrix

universe u

variable {K : Type u} {m n : Nat}

/-- Sequence a finite family of partial results, preserving the empty case. -/
private def gather {α : Type u} : {n : Nat} → (Fin n → Option α) → Option (Fin n → α)
  | 0, _ => some Fin.elim0
  | _+1, f => do
    let x ← f 0
    let xs ← gather (fun j => f j.succ)
    return Fin.cases x xs

private theorem gather_sound {α : Type u} (f : Fin n → Option α) (xs : Fin n → α)
    (h : gather f = some xs) : ∀ j, f j = some (xs j) := by
  induction n with
  | zero => exact fun j => Fin.elim0 j
  | succ n ih =>
    rw [gather] at h
    cases h₀ : f 0 with
    | none => rw [h₀] at h; contradiction
    | some x =>
      rw [h₀] at h
      cases hs : gather (fun j : Fin n => f j.succ) with
      | none => rw [hs] at h; contradiction
      | some ys =>
        rw [hs] at h
        have e : Fin.cases (motive := fun _ => _) x ys = xs := Option.some.inj h
        subst xs
        intro j
        cases j using Fin.cases with
        | zero => exact h₀
        | succ i => exact ih _ _ hs i

private theorem gather_complete {α : Type u} (f : Fin n → Option α)
    (h : ∀ j, ∃ x, f j = some x) : ∃ xs, gather f = some xs := by
  induction n with
  | zero => exact ⟨Fin.elim0, rfl⟩
  | succ n ih =>
    obtain ⟨x, hx⟩ := h 0
    obtain ⟨xs, hxs⟩ := ih (fun j => f j.succ) (fun j => h j.succ)
    refine ⟨Fin.cases x xs, ?_⟩
    rw [gather, hx, hxs]
    rfl

section Compute
variable [Field K] [DecidableEq K]

/-- For a wide matrix the result need not be unique. -/
def rightInverse? (A : Matrix K m n) : Option (Matrix K n m) :=
  (gather (fun j => solve? A (fun i => identity K m i j))).map
    (fun columns => of fun i j => columns j i)

theorem rightInverse?_sound {A : Matrix K m n} {B : Matrix K n m}
    (h : rightInverse? A = some B) : mul A B = identity K m := by
  unfold rightInverse? at h
  cases e : gather (fun j => solve? A (fun i => identity K m i j)) with
  | none => rw [e] at h; contradiction
  | some cols =>
    rw [e] at h
    have eq : (of fun i j => cols j i) = B := Option.some.inj h
    subst B
    apply ext
    intro i j
    exact congrFun (solve?_sound (gather_sound _ _ e j)) i

/-- Decidability lets us assemble a right inverse from surjectivity,
without selecting from arbitrary inhabited types. -/
theorem rightInverse?_of_surjective (A : Matrix K m n)
    (h : ∀ y, ∃ x, act A x = y) : ∃ B, rightInverse? A = some B := by
  have each : ∀ j, ∃ x, solve? A (fun i => identity K m i j) = some x := by
    intro j
    cases e : solve? A (fun i => identity K m i j) with
    | some x => exact ⟨x, rfl⟩
    | none => exact False.elim (((solve?_eq_none_iff A _).mp e) (h _))
  obtain ⟨cols, e⟩ := gather_complete _ each
  refine ⟨of fun i j => cols j i, ?_⟩
  rw [rightInverse?, e]
  rfl

theorem rightInverse?_complete (A : Matrix K m n) (h : ∃ B, mul A B = identity K m) :
    ∃ B, rightInverse? A = some B := by
  obtain ⟨B, e⟩ := h
  exact rightInverse?_of_surjective A (fun y => ⟨act B y, solve_of_right_inverse e y⟩)

theorem rightInverse?_eq_none_iff (A : Matrix K m n) :
    rightInverse? A = none ↔ ¬ ∃ B, mul A B = identity K m := by
  constructor
  · intro e h
    obtain ⟨B, k⟩ := rightInverse?_complete A h
    exact Option.some_ne_none B (k.symm.trans e)
  · intro h
    cases e : rightInverse? A with
    | none => rfl
    | some B => exact False.elim (h ⟨B, rightInverse?_sound e⟩)

def leftInverse? (A : Matrix K m n) : Option (Matrix K n m) :=
  (rightInverse? A.transpose).map transpose

theorem leftInverse?_sound {A : Matrix K m n} {B : Matrix K n m}
    (h : leftInverse? A = some B) : mul B A = identity K n := by
  unfold leftInverse? at h
  cases e : rightInverse? A.transpose with
  | none => rw [e] at h; contradiction
  | some C =>
    rw [e] at h
    have eq : C.transpose = B := Option.some.inj h
    subst B
    have k := congrArg transpose (rightInverse?_sound e)
    rw [transpose_mul, transpose_transpose, transpose_identity] at k
    exact k

theorem leftInverse?_eq_none_iff (A : Matrix K m n) :
    leftInverse? A = none ↔ ¬ ∃ B, mul B A = identity K n := by
  constructor
  · rintro e ⟨B, h⟩
    have k := congrArg transpose h
    rw [transpose_mul, transpose_identity] at k
    obtain ⟨C, hc⟩ := rightInverse?_complete A.transpose ⟨B.transpose, k⟩
    rw [leftInverse?, hc] at e
    contradiction
  · intro h
    cases e : leftInverse? A with
    | none => rfl
    | some B => exact False.elim (h ⟨B, leftInverse?_sound e⟩)

/-- A right inverse of a square matrix is already a two-sided inverse.
This saves a matrix multiplication and an entrywise equality test. -/
def inverse? (A : Matrix K n n) : Option (Matrix K n n) := rightInverse? A

theorem inverse?_eq_some_iff (A B : Matrix K n n) :
    inverse? A = some B ↔ IsInverse A B := by
  constructor
  · intro h
    have he := rightInverse?_sound h
    exact ⟨he, mul_eq_identity_comm he⟩
  · intro h
    obtain ⟨C, e⟩ := rightInverse?_complete A ⟨B, h.1⟩
    exact e.trans (congrArg some (left_eq_right_inverse h.2 (rightInverse?_sound e)).symm)

theorem inverse?_eq_none_iff (A : Matrix K n n) :
    inverse? A = none ↔ ¬ ∃ B, IsInverse A B := by
  constructor
  · rintro e ⟨B, h⟩
    exact Option.some_ne_none B (((inverse?_eq_some_iff A B).mpr h).symm.trans e)
  · intro h
    cases e : inverse? A with
    | none => rfl
    | some B => exact False.elim (h ⟨B, (inverse?_eq_some_iff A B).mp e⟩)

theorem inverse?_agrees (uc : UniqueChoice.{u}) (A B : Matrix K n n) :
    inverse? A = some B ↔ (inverse uc).Graph A B :=
  (inverse?_eq_some_iff A B).trans (inverse_graph uc A B).symm

theorem inverse?_eq_inverse2? (A : Matrix K 2 2) :
    inverse? A = inverse2? A := by
  cases e : inverse? A with
  | some B => exact ((inverse2?_eq_some_iff A B).mpr ((inverse?_eq_some_iff A B).mp e)).symm
  | none =>
    cases k : inverse2? A with
    | none => rfl
    | some B =>
      exact False.elim (((inverse?_eq_none_iff A).mp e) ⟨B, (inverse2?_eq_some_iff A B).mp k⟩)

end Compute

/-! ## Injectivity and surjectivity in finite coordinates

A right inverse transposes to a left inverse. The reverse implication
from mere injectivity needs stronger scalar hypotheses. -/

theorem surjective_iff_transpose_injective [CommRing K] [IsField K] [ZeroCases K]
    (A : Matrix K m n) : Function.Surjective A.act ↔ Function.Injective A.transpose.act := by
  constructor
  · exact transpose_injective_of_surjective
  · intro h
    obtain ⟨B, hB⟩ := (injective_iff_left_inverse A.transpose).mp h
    have he := congrArg transpose hB
    rw [transpose_mul, transpose_transpose, transpose_identity] at he
    exact (surjective_iff_right_inverse A).mpr ⟨B.transpose, he⟩

/-- Full row rank implies surjectivity over a field. Over the integers
multiplication by two has a free image of rank one but misses one. -/
theorem surjective_iff_hasRank_rows {K : Type u} [CommRing K] [IsField K] (A : Matrix K m n) :
    Function.Surjective A.act ↔ A.HasRank m := by
  refine ⟨hasRank_rows_of_surjective, ?_⟩
  intro h
  obtain ⟨B, C, e, hi, hs⟩ := HasRank.factor h
  intro y
  obtain ⟨z, hz⟩ := (injective_iff_surjective B).mp hi y
  obtain ⟨x, hx⟩ := hs z
  exact ⟨x, by rw [← e, act_mul, hx, hz]⟩

section ComputeRank
variable [Field K] [DecidableEq K]

/-- Factor through an actual basis of the image. Each column of A has
coordinates in this basis, assembled by induction in Prop. -/
theorem rank_factorization (A : Matrix K m n) :
    ∃ B : Matrix K m A.rank, ∃ C : Matrix K A.rank n, mul B C = A := by
  obtain ⟨B, C, e, _, _⟩ := HasRank.factor (A := A) A.rank_spec
  exact ⟨B, C, e⟩

theorem rank_mul_le_left {p : Nat} (A : Matrix K m n) (B : Matrix K n p) :
    (mul A B).rank ≤ A.rank := by
  exact HasRank.mul_le_left (A := A) (B := B) A.rank_spec (mul A B).rank_spec

/-- Row rank equals column rank, including empty rectangular shapes. -/
theorem rank_transpose (A : Matrix K m n) : A.transpose.rank = A.rank :=
  HasRank.transpose_eq (A := A) A.rank_spec A.transpose.rank_spec

theorem rank_mul_le_right {p : Nat} (A : Matrix K m n) (B : Matrix K n p) :
    (mul A B).rank ≤ B.rank := by
  exact HasRank.mul_le_right (A := A) (B := B) B.rank_spec (mul A B).rank_spec

theorem surjective_iff_rank_eq_rows (A : Matrix K m n) :
    Function.Surjective A.toLinearMap ↔ A.rank = m := by
  change Function.Surjective A.act ↔ _
  rw [surjective_iff_transpose_injective, ← rank_transpose A]
  exact injective_iff_rank_eq_cols A.transpose

/-- Failed inversion yields a nonzero null vector by finite row tests. -/
theorem inverse?_none_iff_null_vector (A : Matrix K n n) :
    inverse? A = none ↔ ∃ x, x ≠ 0 ∧ act A x = 0 := by
  rw [inverse?_eq_none_iff, ← det_ne_zero_iff]
  exact ⟨fun h => null_vector_of_det_zero A (Decidable.not_not.mp h),
    fun ⟨x, hx, e⟩ hn => hn (det_zero_of_null_vector A x hx e)⟩

end ComputeRank

end Tsumugi.Matrix

namespace Tsumugi.Matrix
universe u
variable {K : Type u} {n : Nat}

/-- The shift A − a I preserves the dimension and the scalar ring. -/
def shift [CommRing K] (A : Matrix K n n) (a : K) : Matrix K n n := add A (scale (-a) (identity K n))

/-- The eigenspace includes the zero vector for every scalar. -/
def eigenspace [CommSemiring K] (A : Matrix K n n) (a : K) : Subspace K (Fin n → K) :=
  A.toLinearMap.eigenspace a

theorem act_shift [CommRing K] (A : Matrix K n n) (a : K) (x : Fin n → K) :
    act (shift A a) x = act A x + -(a • x) := by
  have h : act (shift A a) x = act A x + (-a) • act (identity K n) x := by
    funext i
    change fsum (fun j => (A i j + -a * identity K n i j) * x j) =
      act A x i + -a * act (identity K n) x i
    simp only [act, Tsumugi.add_mul, fsum_add, Tsumugi.mul_assoc, mul_fsum]
  rw [h, act_identity, neg_smul]

theorem mem_eigenspace [CommSemiring K] (A : Matrix K n n) (a : K) (x : Fin n → K) :
    x ∈ eigenspace A a ↔ act A x = a • x := Iff.rfl

theorem eigenspace_eq_ker_shift [CommRing K] (A : Matrix K n n) (a : K) :
    A.eigenspace a = (A.shift a).toLinearMap.ker := by
  apply Subspace.ext
  intro x
  change act A x = a • x ↔ act (shift A a) x = 0
  rw [act_shift, add_neg_eq_zero_iff]

/-- An eigenvalue requires a nonzero vector. No root is adjoined implicitly. -/
def IsEigenvalue [Semiring K] (A : Matrix K n n) (a : K) : Prop :=
  ∃ x, x ≠ 0 ∧ act A x = a • x

theorem eigenvalue_iff [Field K] [DecidableEq K] (A : Matrix K n n) (a : K) :
    IsEigenvalue A a ↔ inverse? (shift A a) = none := by
  rw [inverse?_none_iff_null_vector]
  simp only [IsEigenvalue, act_shift, add_neg_eq_zero_iff]

theorem eigenvalue_iff_null_vector [CommRing K] (A : Matrix K n n) (a : K) :
    IsEigenvalue A a ↔ ∃ x, x ≠ 0 ∧ act (shift A a) x = 0 := by
  simp only [IsEigenvalue, act_shift, add_neg_eq_zero_iff]

theorem det_zero_of_eigenvalue [CommRing K] [IsField K] [StableZero K]
    (A : Matrix K n n) (a : K) (h : IsEigenvalue A a) : det (shift A a) = 0 := by
  obtain ⟨x, hx, he⟩ := (eigenvalue_iff_null_vector A a).mp h
  exact det_zero_of_null_vector _ _ hx he

theorem eigenvalue_of_det_zero [CommRing K] [NontrivialSemiring K] [ZeroCases K]
    (A : Matrix K n n) (a : K) (h : det (shift A a) = 0) : IsEigenvalue A a :=
  (eigenvalue_iff_null_vector A a).mpr (null_vector_of_det_zero _ h)

theorem eigenvalue_iff_det [CommRing K] [IsField K] [ZeroCases K]
    (A : Matrix K n n) (a : K) : IsEigenvalue A a ↔ det (shift A a) = 0 :=
  ⟨det_zero_of_eigenvalue A a, eigenvalue_of_det_zero A a⟩

theorem eigenvalue_iff_det_two [CommRing K] [IsField K] [ZeroCases K]
    (A : Matrix K 2 2) (a : K) : IsEigenvalue A a ↔ det (shift A a) = 0 :=
  eigenvalue_iff_det A a

end Tsumugi.Matrix
