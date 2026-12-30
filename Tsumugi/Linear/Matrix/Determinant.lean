import Tsumugi.Linear.Matrix.Basic

/-!
# Determinants by first-row expansion

The empty determinant is one. The recursive formula is intended for proofs
and small computations. It avoids comparisons of scalars. In size two,
multiplicativity and both adjugate identities yield an executable inverse
whose precise domain is proved equivalent to two-sided invertibility.
-/

namespace Tsumugi.Matrix

universe u

variable {R : Type u} {n : Nat}

/-- Interpret a column number after deleting column j. -/
def skip (j : Fin (n+1)) (k : Fin n) : Fin (n+1) :=
  if k.castSucc < j then k.castSucc else k.succ

theorem skip_zero (k : Fin n) : skip 0 k = k.succ := by
  unfold skip
  split
  · next h => exact False.elim ((Fin.not_lt.mpr (Fin.zero_le _)) h)
  · rfl

theorem skip_ne (j : Fin (n+1)) (k : Fin n) : skip j k ≠ j := by
  unfold skip
  split
  · next h => exact Fin.ne_of_lt h
  · next h => exact Fin.ne_of_gt (Fin.lt_of_le_of_lt (Fin.not_lt.mp h) Fin.castSucc_lt_succ)

/-- Delete row zero and column j. -/
def minor (A : Matrix R (n+1) (n+1)) (j : Fin (n+1)) : Matrix R n n :=
  of fun i k => A i.succ (skip j k)

theorem minor_zero (A : Matrix R (n+1) (n+1)) (i j : Fin n) :
    minor A 0 i j = A i.succ j.succ := congrArg (A i.succ) (skip_zero j)

theorem minor_identity [Zero R] [One R] :
    minor (identity R (n+1)) 0 = identity R n := by
  apply ext
  intro i j
  rw [minor_zero]
  change (if i.succ = j.succ then (1 : R) else 0) = if i = j then 1 else 0
  simp only [Fin.succ_inj]

def diagProduct [One R] [Mul R] : {k : Nat} → Matrix R k k → R
  | 0, _ => 1
  | _+1, A => A 0 0 * diagProduct (minor A 0)

section CommRing

variable [CommRing R]

def det : {k : Nat} → Matrix R k k → R
  | 0, _ => 1
  | k+1, A => fsum fun j : Fin (k+1) =>
    A 0 j * (if j.val % 2 = 0 then det (minor A j) else -det (minor A j))

theorem det_empty (A : Matrix R 0 0) : det A = 1 := rfl

theorem det_expand (A : Matrix R (n+1) (n+1)) :
    det A = fsum (fun j => A 0 j *
      (if j.val % 2 = 0 then det (minor A j) else -det (minor A j))) := by
  rw [det]

theorem det_one (A : Matrix R 1 1) : det A = A 0 0 := by
  change A 0 0 * 1 + 0 = _
  rw [add_zero, mul_one]

theorem det_two (A : Matrix R 2 2) :
    det A = A 0 0 * A 1 1 + -(A 0 1 * A 1 0) := by
  change A 0 0 * det (minor A 0) + (A 0 1 * -det (minor A 1) + 0) = _
  rw [det_one, det_one, add_zero, mul_neg]
  rfl

/-- Reduction for a first row supported only at the first entry. -/
theorem det_first (A : Matrix R (n+1) (n+1)) (h : ∀ j : Fin n, A 0 j.succ = 0) :
    det A = A 0 0 * det (minor A 0) := by
  rw [det_expand, fsum_succ]
  simp only [h, Tsumugi.zero_mul, fsum_zero, add_zero]
  rfl

/-- No nonzero hypothesis on diagonal entries is needed. -/
theorem det_lowerTriangular (A : Matrix R n n) (h : ∀ i j, i < j → A i j = 0) :
    det A = diagProduct A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [det_first A (fun j => h 0 j.succ (Fin.succ_pos j)), diagProduct]
    refine congrArg (fun x => A 0 0 * x) (ih (minor A 0) ?_)
    intro i j hij
    exact (minor_zero A i j).trans (h _ _ (Fin.succ_lt_succ_iff.mpr hij))

theorem det_identity (n : Nat) : det (identity R n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : ∀ j : Fin n, identity R (n+1) 0 j.succ = 0 := by
      intro j
      change (if 0 = j.succ then (1 : R) else 0) = 0
      split
      · next e => exact False.elim (Fin.succ_ne_zero j e.symm)
      · rfl
    rw [det_first _ h, minor_identity, ih, mul_one]
    rfl

theorem det_zero (n : Nat) : det (zero R (n+1) (n+1)) = 0 := by
  rw [det_first _ (fun _ => rfl)]
  exact Tsumugi.zero_mul _

end CommRing

/-- Four entries in row-major order. -/
def two (a b c d : R) : Matrix R 2 2 :=
  of fun i j => if i = 0 then (if j = 0 then a else b)
                 else (if j = 0 then c else d)

theorem ext_two {A B : Matrix R 2 2} (h₀₀ : A 0 0 = B 0 0) (h₀₁ : A 0 1 = B 0 1)
    (h₁₀ : A 1 0 = B 1 0) (h₁₁ : A 1 1 = B 1 1) : A = B :=
  ext (Fin.forall_fin_two.mpr
    ⟨Fin.forall_fin_two.mpr ⟨h₀₀, h₀₁⟩, Fin.forall_fin_two.mpr ⟨h₁₀, h₁₁⟩⟩)

theorem mul_two [AddCommMonoid R] [Mul R] (A B : Matrix R 2 2) (i j : Fin 2) :
    mul A B i j = A i 0 * B 0 j + A i 1 * B 1 j :=
  congrArg (fun a => A i 0 * B 0 j + a) (add_zero _)

def adjugate2 [Neg R] (A : Matrix R 2 2) : Matrix R 2 2 :=
  two (A 1 1) (-A 0 1) (-A 1 0) (A 0 0)

theorem adjugate2_adjugate2 [AddCommGroup R] (A : Matrix R 2 2) : adjugate2 (adjugate2 A) = A :=
  ext_two rfl (neg_neg _) (neg_neg _) rfl

theorem trace_two [AddCommMonoid R] (A : Matrix R 2 2) : trace A = A 0 0 + A 1 1 :=
  congrArg (fun x => A 0 0 + x) (add_zero _)

/-- The unsigned order-two Cayley–Hamilton identity. The diagonal and
off-diagonal products occur on opposite sides, so no subtraction or
cancellation is required. -/
theorem cayleyHamilton_two_balanced [CommSemiring R] (A : Matrix R 2 2) :
    add (mul A A) (scale (A 0 0 * A 1 1) (identity R 2)) =
      add (scale (trace A) A) (scale (A 0 1 * A 1 0) (identity R 2)) := by
  apply ext_two
  · change mul A A 0 0 + _ * 1 = trace A * A 0 0 + _ * 1
    rw [mul_two, trace_two, Tsumugi.add_mul, mul_one, mul_one, mul_comm (A 1 1),
      add_assoc, add_comm (A 0 1 * _), ← add_assoc]
  · change mul A A 0 1 + _ * 0 = trace A * A 0 1 + _ * 0
    rw [mul_two, trace_two, Tsumugi.add_mul, Tsumugi.mul_zero, Tsumugi.mul_zero,
      mul_comm (A 1 1)]
  · change mul A A 1 0 + _ * 0 = trace A * A 1 0 + _ * 0
    rw [mul_two, trace_two, Tsumugi.add_mul, Tsumugi.mul_zero, Tsumugi.mul_zero,
      mul_comm (A 1 0)]
  · change mul A A 1 1 + _ * 1 = trace A * A 1 1 + _ * 1
    rw [mul_two, trace_two, Tsumugi.add_mul, mul_one, mul_one, mul_comm (A 1 0),
      add_comm (_ + _), add_comm (A 0 1 * _), ← add_assoc]

section Adj

variable [CommRing R]

theorem det_adjugate2 (A : Matrix R 2 2) : det (adjugate2 A) = det A := by
  rw [det_two, det_two]
  change A 1 1 * A 0 0 + -(-A 0 1 * -A 1 0) = _
  rw [neg_mul, mul_neg, neg_neg, mul_comm (A 1 1)]

theorem mul_adjugate2 (A : Matrix R 2 2) :
    mul A (adjugate2 A) = scale (det A) (identity R 2) := by
  apply ext_two <;> rw [mul_two]
  · change A 0 0 * A 1 1 + A 0 1 * -A 1 0 = det A * 1
    rw [mul_one, det_two, mul_neg]
  · change A 0 0 * -A 0 1 + A 0 1 * A 0 0 = det A * 0
    rw [Tsumugi.mul_zero, mul_neg, mul_comm (A 0 1), neg_add_cancel]
  · change A 1 0 * A 1 1 + A 1 1 * -A 1 0 = det A * 0
    rw [Tsumugi.mul_zero, mul_neg, mul_comm (A 1 0), add_neg_cancel]
  · change A 1 0 * -A 0 1 + A 1 1 * A 0 0 = det A * 1
    rw [mul_one, det_two, mul_neg, mul_comm (A 1 1), mul_comm (A 1 0), add_comm]

theorem adjugate2_mul (A : Matrix R 2 2) :
    mul (adjugate2 A) A = scale (det A) (identity R 2) := by
  have h := mul_adjugate2 (adjugate2 A)
  rw [adjugate2_adjugate2, det_adjugate2] at h
  exact h

theorem adjugate2_product (A B : Matrix R 2 2) :
    adjugate2 (mul A B) = mul (adjugate2 B) (adjugate2 A) := by
  apply ext_two <;> rw [mul_two]
  · change mul A B 1 1 = B 1 1 * A 1 1 + -B 0 1 * -A 1 0
    rw [mul_two, neg_mul, mul_neg, neg_neg, mul_comm (B 1 1), mul_comm (B 0 1), add_comm]
  · change -mul A B 0 1 = B 1 1 * -A 0 1 + -B 0 1 * A 0 0
    rw [mul_two, neg_add, mul_neg, neg_mul, mul_comm (B 1 1), mul_comm (B 0 1), add_comm]
  · change -mul A B 1 0 = -B 1 0 * A 1 1 + B 0 0 * -A 1 0
    rw [mul_two, neg_add, mul_neg, neg_mul, mul_comm (B 1 0), mul_comm (B 0 0), add_comm]
  · change mul A B 0 0 = -B 1 0 * -A 0 1 + B 0 0 * A 0 0
    rw [mul_two, neg_mul, mul_neg, neg_neg, mul_comm (B 1 0), mul_comm (B 0 0), add_comm]

theorem det_mul_two (A B : Matrix R 2 2) :
    det (mul A B) = det A * det B := by
  have h := mul_adjugate2 (mul A B)
  rw [adjugate2_product, mul_assoc, ← mul_assoc B, mul_adjugate2 B, scale_mul,
      identity_mul, mul_scale, mul_adjugate2 A, scale_scale, mul_comm (det B)] at h
  have e := congrArg (fun M : Matrix R 2 2 => M 0 0) h
  change det A * det B * 1 = det (mul A B) * 1 at e
  rw [mul_one, mul_one] at e
  exact e.symm

theorem adjugate2_add (A : Matrix R 2 2) :
    add (adjugate2 A) A = scale (trace A) (identity R 2) := by
  apply ext_two
  · change A 1 1 + A 0 0 = trace A * 1
    rw [trace_two, mul_one, add_comm]
  · change -A 0 1 + A 0 1 = trace A * 0
    rw [neg_add_cancel, Tsumugi.mul_zero]
  · change -A 1 0 + A 1 0 = trace A * 0
    rw [neg_add_cancel, Tsumugi.mul_zero]
  · change A 0 0 + A 1 1 = trace A * 1
    rw [trace_two, mul_one]

/-- The order-two Cayley–Hamilton identity A² + det(A)I = tr(A)A. -/
theorem cayleyHamilton_two (A : Matrix R 2 2) :
    add (mul A A) (scale (det A) (identity R 2)) = scale (trace A) A := by
  have e : add A (adjugate2 A) = scale (trace A) (identity R 2) :=
    (ext (fun i j => add_comm (A i j) (adjugate2 A i j)) :
      add A (adjugate2 A) = add (adjugate2 A) A).trans (adjugate2_add A)
  rw [← mul_adjugate2 A, ← mul_add, e, mul_scale, mul_identity]

end Adj

theorem IsInverse.det_ne_zero_two [CommRing R] [NontrivialSemiring R] {A B : Matrix R 2 2} (h : IsInverse A B) :
    det A ≠ 0 := by
  intro e
  have p := det_mul_two A B
  rw [h.1, det_identity, e, Tsumugi.zero_mul] at p
  exact zero_ne_one p.symm

theorem det_ne_zero_iff_two [CommRing R] [IsField R] (A : Matrix R 2 2) :
    det A ≠ 0 ↔ ∃ B, IsInverse A B := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := IsField.exists_inv (det A) h
    have e : d * det A = 1 := (mul_comm d (det A)).trans hd
    refine ⟨scale d (adjugate2 A), ?_, ?_⟩
    · rw [mul_scale, mul_adjugate2, scale_scale, e, one_scale]
    · rw [scale_mul, adjugate2_mul, scale_scale, e, one_scale]
  · rintro ⟨_, h⟩
    exact h.det_ne_zero_two

section Field

variable [Field R]

/-- In dimension two the formula needs no selector and no test for equality. -/
def inverse2 : PartialMap (Matrix R 2 2) (Matrix R 2 2) where
  Defined A := det A ≠ 0
  eval A h := scale (Field.inv (det A) h) (adjugate2 A)

theorem inverse2_spec (A : Matrix R 2 2) (h : det A ≠ 0) :
    IsInverse A (inverse2.eval A h) := by
  change IsInverse A (scale (Field.inv (det A) h) (adjugate2 A))
  constructor
  · rw [mul_scale, mul_adjugate2, scale_scale, inv_mul_cancel, one_scale]
  · rw [scale_mul, adjugate2_mul, scale_scale, inv_mul_cancel, one_scale]

theorem inverse2_graph (A B : Matrix R 2 2) : inverse2.Graph A B ↔ IsInverse A B := by
  constructor
  · rintro ⟨h, rfl⟩
    exact inverse2_spec A h
  · intro h
    exact ⟨h.det_ne_zero_two, (inverse2_spec A h.det_ne_zero_two).unique h⟩

theorem inverse2_agrees (uc : UniqueChoice.{u}) (A : Matrix R 2 2) (h : det A ≠ 0) :
    inverse2.eval A h = (inverse uc).eval A ((det_ne_zero_iff_two A).mp h) :=
  (inverse uc).graph_unique ((inverse_graph uc _ _).mpr (inverse2_spec A h))
    ((inverse uc).graph_eval _ _)

local instance (A : Matrix R 2 2) [Decidable (det A = 0)] : Decidable (inverse2.Defined A) :=
  inferInstanceAs (Decidable (det A ≠ 0))

def inverse2? (A : Matrix R 2 2) [Decidable (det A = 0)] : Option (Matrix R 2 2) :=
  inverse2.value? A

theorem inverse2?_eq_some_iff (A B : Matrix R 2 2) [Decidable (det A = 0)] :
    inverse2? A = some B ↔ IsInverse A B :=
  (inverse2.value?_eq_some_iff A B).trans (inverse2_graph A B)

theorem inverse2?_eq_none_iff (A : Matrix R 2 2) [Decidable (det A = 0)] :
    inverse2? A = none ↔ det A = 0 :=
  (inverse2.value?_eq_none_iff A).trans Decidable.not_not

end Field
end Tsumugi.Matrix
