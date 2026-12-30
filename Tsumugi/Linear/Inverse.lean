import Tsumugi.Linear.Rank
import Tsumugi.Linear.Matrix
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

theorem surjective_iff_right_inverse (A : Matrix K m n) :
    (∀ y, ∃ x, act A x = y) ↔ ∃ B, mul A B = identity K m := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := rightInverse?_of_surjective A h
    exact ⟨B, rightInverse?_sound hB⟩
  · rintro ⟨B, e⟩ y
    exact ⟨act B y, solve_of_right_inverse e y⟩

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


/-! ## Injectivity and surjectivity in finite coordinates

Over a field with decidable equality the solver detects a missing column
of the identity. A missing vector extends the image basis, ruling out full
row rank. Factoring through the image proves row rank equals column rank.
The argument needs neither global excluded middle nor a basis selector. -/

omit [DecidableEq K] in
theorem linearCombination_columns (A : Matrix K m n) :
    linearCombination K (fun j i => A i j) = A.toLinearMap := by
  apply LinearMap.ext
  intro x
  funext i
  change fsum (fun j => x j • (fun i => A i j)) i = fsum (fun j => A i j * x j)
  rw [fsum_apply]
  exact congrArg fsum (funext fun j => mul_comm (x j) (A i j))

omit [DecidableEq K] in
theorem columns_independent_iff (A : Matrix K m n) :
    LinearIndependent K (List.ofFn fun j i => A i j) ↔ Function.Injective A.act := by
  rw [linearIndependent_ofFn_iff, linearCombination_columns]
  rfl

omit [DecidableEq K] in
theorem cols_le_rows_of_injective {A : Matrix K m n} (h : Function.Injective A.act) : n ≤ m := by
  have hi := (columns_independent_iff A).mpr h
  have hs : Subspace.span K (List.ofFn fun j i => A i j) ≤
      Subspace.span K (List.ofFn (unitVector K (n := m))) := by
    rw [(Subspace.standard_basis K m).spans]
    exact fun {_} _ => trivial
  have hl := Subspace.IndependentOver.length_le (S := Subspace.bot K (Fin m → K))
    (ys := List.ofFn (unitVector K (n := m))) hi hs
  rwa [List.length_ofFn, List.length_ofFn] at hl

omit [DecidableEq K] in
theorem injective_of_left_inverse {A : Matrix K m n} {B : Matrix K n m}
    (h : mul B A = identity K n) : Function.Injective A.act :=
  fun {x y} e => (solve_of_right_inverse h x).symm.trans
    ((congrArg B.act e).trans (solve_of_right_inverse h y))

omit [DecidableEq K] in
theorem left_of_injective_right {A : Matrix K m n} {B : Matrix K n m}
    (hi : Function.Injective A.act) (h : mul A B = identity K m) :
    mul B A = identity K n := by
  have e (x) : act (mul B A) x = act (identity K n) x := by
    rw [act_identity, act_mul]
    exact hi (solve_of_right_inverse h (act A x))
  apply ext
  intro i j
  have eq := e (unitVector K j)
  rw [act_unitVector, act_unitVector] at eq
  exact congrFun eq i

private theorem missing_column {A : Matrix K m n} (h : rightInverse? A = none) :
    ∃ y, ¬ ∃ x, act A x = y := by
  let col (j : Fin m) := fun i => identity K m i j
  have hm : ¬ ∀ j, (solve? A (col j)).isSome = true := by
    intro he
    obtain ⟨cols, e⟩ := gather_complete _ (fun j => Option.isSome_iff_exists.mp (he j))
    unfold rightInverse? at h
    rw [e] at h
    contradiction
  obtain ⟨j, e⟩ := Decidable.not_forall.mp hm
  refine ⟨col j, (solve?_eq_none_iff A _).mp ?_⟩
  cases k : solve? A (col j) with
  | none => rfl
  | some _ => rw [k] at e; exact False.elim (e rfl)

/-- Factor through an actual basis of the image. Each column of A has
coordinates in this basis, obtained by solving one consistent system. -/
theorem rank_factorization (A : Matrix K m n) :
    ∃ B : Matrix K m A.rank, ∃ C : Matrix K A.rank n, mul B C = A := by
  let basis := A.toLinearMap.imageBasis
  let B := ofLinearMap (linearCombination K basis.val.get)
  have he : B.toLinearMap.range = A.toLinearMap.range := by
    unfold B
    rw [toLinearMap_ofLinearMap, ← Subspace.span_eq_range,
      show List.ofFn basis.val.get = basis.val from List.ofFn_getElem]
    exact basis.property.spans
  have each : ∀ j, ∃ x, solve? B (fun i => A i j) = some x := by
    intro j
    have hmem : (fun i => A i j) ∈ B.toLinearMap.range := by
      rw [he]
      exact ⟨unitVector K j, act_unitVector A j⟩
    cases e : solve? B (fun i => A i j) with
    | some x => exact ⟨x, rfl⟩
    | none => exact False.elim (((solve?_eq_none_iff B _).mp e) hmem)
  obtain ⟨cols, e⟩ := gather_complete _ each
  refine ⟨B, of (fun i j => cols j i), ext fun i j => ?_⟩
  exact congrFun (solve?_sound (gather_sound _ _ e j)) i

theorem rank_mul_le_left {p : Nat} (A : Matrix K m n) (B : Matrix K n p) :
    (mul A B).rank ≤ A.rank := by
  apply (mul A B).rank_spec.mono A.rank_spec
  rintro _ ⟨x, rfl⟩
  exact ⟨act B x, (act_mul A B x).symm⟩

private theorem rank_transpose_le (A : Matrix K m n) : A.transpose.rank ≤ A.rank := by
  obtain ⟨B, C, h⟩ := rank_factorization A
  have e : A.transpose = mul C.transpose B.transpose :=
    (congrArg transpose h.symm).trans (transpose_mul B C)
  rw [e]
  exact Nat.le_trans (rank_mul_le_left C.transpose B.transpose) C.transpose.rank_le_cols

/-- Row rank equals column rank, including empty rectangular shapes. -/
theorem rank_transpose (A : Matrix K m n) : A.transpose.rank = A.rank :=
  Nat.le_antisymm (rank_transpose_le A) (rank_transpose_le A.transpose)

theorem rank_mul_le_right {p : Nat} (A : Matrix K m n) (B : Matrix K n p) :
    (mul A B).rank ≤ B.rank := by
  rw [← rank_transpose (mul A B), transpose_mul, ← rank_transpose B]
  exact rank_mul_le_left B.transpose A.transpose

theorem surjective_iff_rank_eq_rows (A : Matrix K m n) :
    Function.Surjective A.toLinearMap ↔ A.rank = m := by
  constructor
  · intro h
    have e := A.toLinearMap.surjective_iff_range_eq_top.mp h
    exact A.rank_spec.unique (e.symm ▸ Subspace.hasDimension_fin K m)
  · intro hr
    cases e : rightInverse? A with
    | some B => exact (surjective_iff_right_inverse A).mpr ⟨B, rightInverse?_sound e⟩
    | none =>
      obtain ⟨y, hy⟩ := missing_column e
      let basis := A.toLinearMap.imageBasis
      have hm : y ∉ Subspace.span K basis.val := by rw [basis.property.spans]; exact hy
      have hi := Subspace.independent_append_of_not_mem
        (fun _ => Decidable.not_not.mp) basis.property.independent hm
      have hs : Subspace.span K (basis.val ++ [y]) ≤
          Subspace.span K (List.ofFn (unitVector K (n := m))) := by
        rw [(Subspace.standard_basis K m).spans]
        exact fun {_} _ => trivial
      have hl := Subspace.IndependentOver.length_le (S := Subspace.bot K (Fin m → K))
        (ys := List.ofFn (unitVector K (n := m))) hi hs
      rw [List.length_append, List.length_ofFn] at hl
      change A.rank + 1 ≤ m at hl
      rw [hr] at hl
      exact False.elim (Nat.not_succ_le_self m hl)

theorem injective_iff_left_inverse (A : Matrix K m n) :
    Function.Injective A.act ↔ ∃ B, mul B A = identity K n := by
  constructor
  · intro h
    have hr : A.transpose.rank = n :=
      (rank_transpose A).trans ((injective_iff_rank_eq_cols A).mp h)
    obtain ⟨B, hB⟩ := (surjective_iff_right_inverse A.transpose).mp
      ((surjective_iff_rank_eq_rows A.transpose).mpr hr)
    have he := congrArg transpose hB
    rw [transpose_mul, transpose_transpose, transpose_identity] at he
    exact ⟨B.transpose, he⟩
  · rintro ⟨B, h⟩
    exact injective_of_left_inverse h

theorem injective_iff_surjective (A : Matrix K n n) :
    Function.Injective A.act ↔ Function.Surjective A.act :=
  (injective_iff_rank_eq_cols A).trans (surjective_iff_rank_eq_rows A).symm

theorem injective_iff_invertible (A : Matrix K n n) :
    Function.Injective A.act ↔ ∃ B, IsInverse A B := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := (surjective_iff_right_inverse A).mp ((injective_iff_surjective A).mp h)
    exact ⟨B, hB, left_of_injective_right h hB⟩
  · rintro ⟨B, h⟩
    exact injective_of_left_inverse h.2

theorem unique_solution_iff_invertible (A : Matrix K n n) :
    (∀ y, HasUnique (fun x => act A x = y)) ↔ ∃ B, IsInverse A B := by
  constructor
  · intro h
    exact (injective_iff_invertible A).mp (fun {x y} e => (h (act A y)).unique e rfl)
  · rintro ⟨_, h⟩
    exact h.hasUnique_solution


/-- Even the positive assertion that a nonzero null vector exists can be
recovered from failure. An empty kernel basis would prove injectivity. -/
theorem inverse?_none_iff_null_vector (A : Matrix K n n) :
    inverse? A = none ↔ ∃ x, x ≠ 0 ∧ act A x = 0 := by
  rw [inverse?_eq_none_iff, ← injective_iff_invertible]
  constructor
  · intro hn
    have hb := A.kernelBasis.property
    cases e : A.kernelBasis.val with
    | nil =>
      rw [e] at hb
      exact False.elim (hn (A.toLinearMap.injective_iff_ker_eq_bot.mpr hb.spans.symm))
    | cons x xs =>
      rw [e] at hb
      refine ⟨x, ?_, hb.mem (.head _)⟩
      intro eq
      have bad := hb.independent.1 1 (by rw [eq, smul_zero]; rfl)
      exact one_ne_zero bad
  · rintro ⟨x, hx, e⟩ hi
    exact hx (hi (e.trans A.toLinearMap.map_zero.symm))

/-- The shift A − a I preserves the dimension and the scalar field. -/
def shift (A : Matrix K n n) (a : K) : Matrix K n n := add A (scale (-a) (identity K n))

/-- The eigenspace includes the zero vector for every scalar. -/
def eigenspace (A : Matrix K n n) (a : K) : Subspace K (Fin n → K) :=
  (shift A a).toLinearMap.ker

omit [DecidableEq K] in
theorem act_shift (A : Matrix K n n) (a : K) (x : Fin n → K) :
    act (shift A a) x = act A x + -(a • x) := by
  have h : act (shift A a) x = act A x + (-a) • act (identity K n) x := by
    funext i
    change fsum (fun j => (A i j + -a * identity K n i j) * x j) =
      act A x i + -a * act (identity K n) x i
    simp only [act, Tsumugi.add_mul, fsum_add, Tsumugi.mul_assoc, mul_fsum]
  rw [h, act_identity, neg_smul]

omit [DecidableEq K] in
theorem mem_eigenspace (A : Matrix K n n) (a : K) (x : Fin n → K) :
    x ∈ eigenspace A a ↔ act A x = a • x := by
  change act (shift A a) x = 0 ↔ _
  rw [act_shift, add_neg_eq_zero_iff]

/-- An eigenvalue requires a nonzero vector. No root is adjoined implicitly. -/
def IsEigenvalue (A : Matrix K n n) (a : K) : Prop :=
  ∃ x, x ≠ 0 ∧ act A x = a • x

theorem eigenvalue_iff (A : Matrix K n n) (a : K) :
    IsEigenvalue A a ↔ inverse? (shift A a) = none := by
  rw [inverse?_none_iff_null_vector]
  simp only [IsEigenvalue, act_shift, add_neg_eq_zero_iff]

theorem eigenvalue_iff_det_two (A : Matrix K 2 2) (a : K) :
    IsEigenvalue A a ↔ det (shift A a) = 0 := by
  rw [eigenvalue_iff, inverse?_eq_inverse2?, inverse2?_eq_none_iff]

end Tsumugi.Matrix
