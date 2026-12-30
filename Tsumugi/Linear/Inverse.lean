import Tsumugi.Linear.Rank
import Tsumugi.Linear.Matrix
import Tsumugi.Linear.Determinant.Adjugate
import Tsumugi.Linear.Solve

/-!
# Computing inverses using linear systems

Solve one system per column of the identity. If a column cannot be lifted,
the matrix has no right inverse. Transposition gives left inverses. For
square matrices, check the second product before returning a two-sided
inverse. The tests use only decidable equality in the scalar field.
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

/-- The first product is certified by solving the systems. The second
is checked entrywise, so correctness does not rely on a dimension theorem. -/
def inverse? (A : Matrix K n n) : Option (Matrix K n n) :=
  match rightInverse? A with
  | none => none
  | some B => if mul B A = identity K n then some B else none

theorem inverse?_eq_some_iff (A B : Matrix K n n) :
    inverse? A = some B ↔ IsInverse A B := by
  constructor
  · intro h
    unfold inverse? at h
    cases e : rightInverse? A with
    | none => rw [e] at h; contradiction
    | some C =>
      rw [e] at h
      change (if mul C A = identity K n then some C else none) = some B at h
      split at h
      · next k => exact Option.some.inj h ▸ And.intro (rightInverse?_sound e) k
      · contradiction
  · intro h
    obtain ⟨C, e⟩ := rightInverse?_complete A ⟨B, h.1⟩
    have eq := left_eq_right_inverse h.2 (rightInverse?_sound e)
    subst C
    rw [inverse?, e]
    change (if mul B A = identity K n then some B else none) = some B
    split
    · rfl
    · next k => exact False.elim (k h.2)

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

Factoring through the image proves that row rank equals column rank.
Transposing the equations for one-sided inverses exchanges surjectivity
and injectivity. -/

theorem linearCombination_columns [CommSemiring K] (A : Matrix K m n) :
    linearCombination K (fun j i => A i j) = A.toLinearMap := by
  apply LinearMap.ext
  intro x
  funext i
  change fsum (fun j => x j • (fun i => A i j)) i = fsum (fun j => A i j * x j)
  rw [fsum_apply]
  exact congrArg fsum (funext fun j => mul_comm (x j) (A i j))

theorem columns_independent_iff [CommRing K] (A : Matrix K m n) :
    LinearIndependent K (List.ofFn fun j i => A i j) ↔ Function.Injective A.act := by
  rw [linearIndependent_ofFn_iff, linearCombination_columns]
  rfl

theorem cols_le_rows_of_injective [CommRing K] [NontrivialSemiring K] {A : Matrix K m n} (h : Function.Injective A.act) : n ≤ m := by
  have hi := (columns_independent_iff A).mpr h
  have hs : Subspace.span K (List.ofFn fun j i => A i j) ≤
      Subspace.span K (List.ofFn (unitVector K (n := m))) := by
    rw [(Subspace.standard_basis K m).spans]
    exact fun {_} _ => trivial
  have hl := Subspace.IndependentOver.length_le (S := Subspace.bot K (Fin m → K))
    (ys := List.ofFn (unitVector K (n := m))) hi hs
  rwa [List.length_ofFn, List.length_ofFn] at hl

theorem surjective_iff_transpose_injective [CommRing K] [IsField K] [ZeroCases K]
    (A : Matrix K m n) : Function.Surjective A.act ↔ Function.Injective A.transpose.act := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := (surjective_iff_right_inverse A).mp h
    have he := congrArg transpose hB
    rw [transpose_mul, transpose_identity] at he
    exact injective_of_left_inverse he
  · intro h
    obtain ⟨B, hB⟩ := (injective_iff_left_inverse A.transpose).mp h
    have he := congrArg transpose hB
    rw [transpose_mul, transpose_transpose, transpose_identity] at he
    exact (surjective_iff_right_inverse A).mpr ⟨B.transpose, he⟩

section ImageRank
variable [CommRing K] {r s p : Nat}

/-- Rank as a relation. Over rings this certifies a finite *free* image.
The value is unique if the ring is nontrivial. -/
abbrev HasRank (A : Matrix K m n) (r : Nat) := A.toLinearMap.range.HasDimension r

/-- Factor using a basis of the image, with no selection of infinitely
many coordinates. Both factors come with the required map properties. -/
theorem HasRank.factor {A : Matrix K m n} (h : A.HasRank r) :
    ∃ (B : Matrix K m r) (C : Matrix K r n),
      mul B C = A ∧ Function.Injective B.act ∧ Function.Surjective C.act := by
  obtain ⟨xs, hx, rfl⟩ := h
  let B := ofLinearMap (linearCombination K xs.get)
  have hb : (A.toLinearMap.range).IsBasis (List.ofFn xs.get) := by
    rw [Coordinates.ofFn_get]
    exact hx
  have he : B.toLinearMap.range = A.toLinearMap.range := by
    unfold B
    rw [toLinearMap_ofLinearMap]
    exact (Subspace.isBasis_ofFn_iff.mp hb).2
  have hi : Function.Injective B.toLinearMap := by
    unfold B
    rw [toLinearMap_ofLinearMap]
    exact (Subspace.isBasis_ofFn_iff.mp hb).1
  obtain ⟨C, hc⟩ := mul_eq_of_columns B A (by
    intro j
    change (fun i => A i j) ∈ B.toLinearMap.range
    rw [he]
    exact ⟨unitVector K j, act_unitVector A j⟩)
  refine ⟨B, C, hc, hi, ?_⟩
  intro y
  have hy : B.act y ∈ A.toLinearMap.range := by
    rw [← he]
    exact ⟨y, rfl⟩
  obtain ⟨x, hx⟩ := hy
  refine ⟨x, hi ?_⟩
  change B.act (C.act x) = B.act y
  rw [← act_mul, hc]
  exact hx

theorem surjective_iff_hasRank_rows [IsField K] (A : Matrix K m n) :
    Function.Surjective A.act ↔ A.HasRank m := by
  constructor
  · intro h
    unfold HasRank
    rw [A.toLinearMap.surjective_iff_range_eq_top.mp h]
    exact Subspace.hasDimension_fin K m
  · intro h
    obtain ⟨B, C, e, hi, hs⟩ := HasRank.factor h
    intro y
    obtain ⟨z, hz⟩ := (injective_iff_surjective B).mp hi y
    obtain ⟨x, hx⟩ := hs z
    exact ⟨x, by rw [← e, act_mul, hx, hz]⟩

theorem injective_iff_hasRank_cols (A : Matrix K m n) :
    Function.Injective A.act ↔ A.HasRank n := by
  constructor
  · intro h
    let b := fun j i => A i j
    refine ⟨List.ofFn b, ?_, List.length_ofFn⟩
    apply Subspace.isBasis_ofFn_iff.mpr
    rw [show linearCombination K b = A.toLinearMap from linearCombination_columns A]
    exact ⟨h, rfl⟩
  · intro h
    obtain ⟨B, C, e, hi, hs⟩ := HasRank.factor h
    obtain ⟨D, hd⟩ := (surjective_iff_invertible C).mp hs
    intro x y he
    rw [← e, act_mul, act_mul] at he
    exact injective_of_left_inverse hd.2 (hi he)

variable [NontrivialSemiring K]

theorem HasRank.le_inner {A : Matrix K m n} (h : A.HasRank r)
    (B : Matrix K m p) (C : Matrix K p n) (e : mul B C = A) : r ≤ p := by
  obtain ⟨xs, hx, rfl⟩ := h
  have hl : A.toLinearMap.range ≤ B.toLinearMap.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨C.act x, by change B.act (C.act x) = A.act x; rw [← act_mul, e]⟩
  rw [B.toLinearMap.range_eq_span_of_generators (Subspace.standard_basis K p).spans] at hl
  have hle := hx.length_le hl
  rwa [List.length_map, List.length_ofFn] at hle

theorem HasRank.transpose_le {A : Matrix K m n} (h : A.HasRank r) (ht : A.transpose.HasRank s) :
    s ≤ r := by
  obtain ⟨B, C, e, _, _⟩ := h.factor
  exact ht.le_inner C.transpose B.transpose
    ((transpose_mul B C).symm.trans (congrArg transpose e))

/-- If the row and column modules both have bases, the two lengths agree.
This statement allows zero divisors and needs no scalar equality tests. -/
theorem HasRank.transpose_eq {A : Matrix K m n} (h : A.HasRank r) (ht : A.transpose.HasRank s) :
    s = r :=
  Nat.le_antisymm (h.transpose_le ht) (ht.transpose_le h)

theorem HasRank.mul_le_left {A : Matrix K m n} {B : Matrix K n p} (h : A.HasRank r)
    (hm : (mul A B).HasRank s) : s ≤ r := by
  obtain ⟨C, D, e, _, _⟩ := h.factor
  exact hm.le_inner C (mul D B) ((mul_assoc C D B).symm.trans (congrArg (fun M => mul M B) e))

theorem HasRank.mul_le_right {A : Matrix K m n} {B : Matrix K n p} (h : B.HasRank r)
    (hm : (mul A B).HasRank s) : s ≤ r := by
  obtain ⟨C, D, e, _, _⟩ := h.factor
  exact hm.le_inner (mul A C) D ((mul_assoc A C D).trans (congrArg (mul A) e))

end ImageRank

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

/-- The shift A − a I preserves the dimension and the scalar ring. -/
def shift [CommRing K] (A : Matrix K n n) (a : K) : Matrix K n n := add A (scale (-a) (identity K n))

/-- The eigenspace includes the zero vector for every scalar. -/
def eigenspace [CommRing K] (A : Matrix K n n) (a : K) : Subspace K (Fin n → K) :=
  (shift A a).toLinearMap.ker

theorem act_shift [CommRing K] (A : Matrix K n n) (a : K) (x : Fin n → K) :
    act (shift A a) x = act A x + -(a • x) := by
  have h : act (shift A a) x = act A x + (-a) • act (identity K n) x := by
    funext i
    change fsum (fun j => (A i j + -a * identity K n i j) * x j) =
      act A x i + -a * act (identity K n) x i
    simp only [act, Tsumugi.add_mul, fsum_add, Tsumugi.mul_assoc, mul_fsum]
  rw [h, act_identity, neg_smul]

theorem mem_eigenspace [CommRing K] (A : Matrix K n n) (a : K) (x : Fin n → K) :
    x ∈ eigenspace A a ↔ act A x = a • x := by
  change act (shift A a) x = 0 ↔ _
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
