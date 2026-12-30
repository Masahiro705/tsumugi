import Tsumugi.Linear.Determinant.Expansion

/-!
# The determinant is the normalized alternating form

Expand the first argument in the standard basis. A shear eliminates its
coordinate from every remaining vector. The resulting form lives in one
dimension less. Moving the chosen basis vector to the front accounts
for the cofactor sign.
-/

namespace Tsumugi
universe u
variable {R : Type u} {n : Nat} [CommRing R]
open Matrix Matrix.Expansion Tuple

namespace Alternating

/-- Every alternating form on n vectors in Rⁿ is determined by its value
on the standard basis. No normalization, cancellation or division is assumed. -/
theorem volume_formula {f : (Fin n → Fin n → R) → R} (h : Alternating f)
    (rows : Fin n → Fin n → R) : f rows = volume rows * f (unitVector R) := by
  induction n with
  | zero =>
    have e : rows = unitVector R := funext fun i => Fin.elim0 i
    change f rows = 1 * f (unitVector R)
    rw [one_mul, e]
  | succ n ih =>
    let x := rows 0
    let t := fun i : Fin n => rows i.succ
    have slice (j : Fin (n+1)) :
        f (cons (unitVector R j) t) =
          sign j.val * (volume (fun i => project j (t i)) * f (unitVector R)) := by
      let g (u : Fin n → Fin n → R) := f (cons (unitVector R j)
        (fun i => insertZero j (u i)))
      have hg : Alternating g := (h.rest (unitVector R j)).precomp (insertZero j)
      have e : g (unitVector R) = sign j.val * f (unitVector R) := by
        unfold g
        simp only [insert_unit]
        exact h.rotate (unitVector R) j
      have hs := h.shear (unitVector R j) (fun z => insertZero j (project j z))
        (fun z => -z j) (insert_project j) t
      calc
        _ = g (fun i => project j (t i)) := hs.symm
        _ = _ := by rw [ih hg, e, mul_left_comm]
    calc
      f rows = f (cons x t) := congrArg f (eta rows).symm
      _ = fsum (fun j => f (cons (x j • unitVector R j) t)) := by
        rw [← h.map_sum, standard_expansion]
      _ = volume (cons x t) * f (unitVector R) := by
        rw [expand, fsum_mul]
        apply congrArg fsum
        funext j
        rw [h.smul, slice]
        simp only [Tsumugi.mul_assoc]
      _ = _ := by rw [show cons x t = rows from eta rows]

theorem normalized_eq_det {f : (Fin n → Fin n → R) → R} (h : Alternating f)
    (h₁ : f (unitVector R) = 1) (A : Matrix R n n) : f A.entry = det A := by
  rw [h.volume_formula, h₁, mul_one]
  rfl

/-- A single row contributes through its coordinates in the standard basis. -/
theorem head_formula {R : Type u} [Semiring R] {k : Nat} {f : (Fin (k+1) → Fin n → R) → R}
    (h : Alternating f) (x : Fin n → R) (t : Fin k → Fin n → R) :
    f (cons x t) = fsum (fun j => x j * f (cons (unitVector R j) t)) := by
  calc
    _ = fsum (fun j => f (cons (x j • unitVector R j) t)) := by
      rw [← h.map_sum, standard_expansion]
    _ = _ := congrArg fsum (funext fun j => h.smul _ _ _)

/-- An injective matrix separates linear forms. Apply that observation
one slot at a time to test an alternating form on tuples of its rows. -/
theorem zero_of_rows {R : Type u} [Semiring R] {m k : Nat} (A : Matrix R m n) (hi : Function.Injective A.act)
    {f : (Fin k → Fin n → R) → R} (hf : Alternating f)
    (hz : ∀ s : Fin k → Fin m, f (fun i => A (s i)) = 0)
    (w : Fin k → Fin n → R) : f w = 0 := by
  induction k with
  | zero =>
    have e : w = (fun i : Fin 0 => A (Fin.elim0 i)) := funext fun i => Fin.elim0 i
    exact (congrArg f e).trans (hz Fin.elim0)
  | succ k ih =>
    let t := fun i : Fin k => w i.succ
    let x := fun j => f (cons (unitVector R j) t)
    have hrow (j : Fin m) : f (cons (A j) t) = 0 := by
      refine ih (hf.rest (A j)) ?_ t
      intro s
      have e := hz (cons j s)
      rw [map_cons A.entry] at e
      exact e
    have hx : x = 0 := by
      apply hi
      have hAx : A.act x = 0 :=
        funext fun j => (hf.head_formula (A j) t).symm.trans (hrow j)
      exact hAx.trans A.act_zero.symm
    calc
      f w = f (cons (w 0) t) := congrArg f (eta w).symm
      _ = fsum (fun j => w 0 j * x j) := hf.head_formula _ _
      _ = 0 := (congrArg fsum (funext fun j =>
           (congrArg (fun z => w 0 j * z) (congrFun hx j)).trans
             (Tsumugi.mul_zero _))).trans (fsum_zero n)

/-- With decidable scalar equality we can retain a witness. Test the
current linear form on each row. If all tests vanish its coefficients
give a nonzero null vector. Otherwise fix a successful row and recurse. -/
theorem null_or_rows {R : Type u} [Semiring R] [DecidableEq R] {m k : Nat} (A : Matrix R m n)
    {f : (Fin k → Fin n → R) → R} (hf : Alternating f)
    (w : Fin k → Fin n → R) (hw : f w ≠ 0) :
    (∃ x, x ≠ 0 ∧ A.act x = 0) ∨ ∃ s : Fin k → Fin m, f (fun i => A (s i)) ≠ 0 := by
  induction k with
  | zero =>
    have e : w = (fun i : Fin 0 => A (Fin.elim0 i)) := funext fun i => Fin.elim0 i
    exact Or.inr ⟨Fin.elim0, fun h => hw ((congrArg f e).trans h)⟩
  | succ k ih =>
    let t := fun i : Fin k => w i.succ
    by_cases h : ∀ j : Fin m, f (cons (A j) t) = 0
    · let x := fun j => f (cons (unitVector R j) t)
      refine Or.inl ⟨x, ?_, funext fun j => (hf.head_formula (A j) t).symm.trans (h j)⟩
      intro hx
      apply hw
      calc
        f w = f (cons (w 0) t) := congrArg f (eta w).symm
        _ = fsum (fun j => w 0 j * x j) := hf.head_formula _ _
        _ = 0 := (congrArg fsum (funext fun j =>
           (congrArg (fun z => w 0 j * z) (congrFun hx j)).trans
             (Tsumugi.mul_zero _))).trans (fsum_zero n)
    · obtain ⟨j, hj⟩ := Decidable.not_forall.mp h
      cases ih (hf.rest (A j)) t hj with
      | inl hn => exact Or.inl hn
      | inr hs =>
        obtain ⟨s, he⟩ := hs
        refine Or.inr ⟨cons j s, ?_⟩
        rw [map_cons A.entry]
        exact he

end Alternating

namespace Matrix

/-- Right multiplication acts by the same linear map on each row. -/
theorem mul_rows {R : Type u} [CommSemiring R] {m p : Nat}
    (A : Matrix R m n) (B : Matrix R n p) :
    mul A B = of (fun i => B.transpose.toLinearMap (A i)) := by
  apply ext
  intro i j
  exact congrArg fsum (funext fun k => mul_comm (A i k) (B k j))

/-- Multiplicativity over arbitrary commutative rings in all dimensions. -/
theorem det_mul (A B : Matrix R n n) : det (mul A B) = det A * det B := by
  let g := fun rows : Fin n → Fin n → R =>
    volume (fun i => B.transpose.toLinearMap (rows i))
  have h : Alternating g := (det_alternating R n).precomp B.transpose.toLinearMap
  have hg (C : Matrix R n n) : g C.entry = det (mul C B) :=
    congrArg det (mul_rows C B).symm
  have e : g (unitVector R) = det B := (hg (identity R n)).trans (congrArg det (identity_mul B))
  rw [← hg, h.volume_formula, e]
  rfl

/-- Select rows in the specified order. Repetitions are permitted. -/
def selectRows {S : Type u} {m k : Nat} (A : Matrix S m n) (s : Fin k → Fin m) :
    Matrix S k n := of (fun i => A (s i))

theorem selectRows_eq_mul {S : Type u} [Semiring S] {m k : Nat}
    (A : Matrix S m n) (s : Fin k → Fin m) :
    selectRows A s = mul (of fun i => unitVector S (s i)) A :=
  ext fun i j => (congrArg (fun M : Matrix S m n => M (s i) j) (identity_mul A)).symm

/-- Over any commutative ring an injective square matrix has a determinant
that annihilates only zero. The argument works even with zero divisors. -/
theorem det_regular_of_injective (A : Matrix R n n) (hi : Function.Injective A.act)
    (a : R) (ha : a * det A = 0) : a = 0 := by
  have h (s : Fin n → Fin n) : a * volume (fun i => A (s i)) = 0 := by
    change a * det (selectRows A s) = 0
    rw [selectRows_eq_mul, det_mul, mul_left_comm a, ha, Tsumugi.mul_zero]
  have e := Alternating.zero_of_rows A hi ((det_alternating R n).scale a) h (unitVector R)
  change a * det (identity R n) = 0 at e
  rwa [det_identity, mul_one] at e

theorem det_ne_zero_of_injective [NontrivialSemiring R] (A : Matrix R n n)
    (hi : Function.Injective A.act) : det A ≠ 0 :=
  fun h => one_ne_zero (det_regular_of_injective A hi 1 ((one_mul _).trans h))

/-- A constructive minor alternative over a nontrivial commutative ring.
The selected minor is only known to be nonzero, not necessarily a unit. -/
theorem null_or_nonzero_minor [NontrivialSemiring R] [DecidableEq R] {m : Nat}
    (A : Matrix R m n) :
    (∃ x, x ≠ 0 ∧ A.act x = 0) ∨ ∃ s : Fin n → Fin m, det (selectRows A s) ≠ 0 :=
  Alternating.null_or_rows A (det_alternating R n) (unitVector R)
    (fun h => one_ne_zero ((det_identity (R := R) n).symm.trans h))

theorem null_vector_of_det_zero [NontrivialSemiring R] [DecidableEq R]
    (A : Matrix R n n) (h : det A = 0) : ∃ x, x ≠ 0 ∧ A.act x = 0 := by
  cases null_or_nonzero_minor A with
  | inl e => exact e
  | inr hs =>
    obtain ⟨s, he⟩ := hs
    rw [selectRows_eq_mul, det_mul, h, Tsumugi.mul_zero] at he
    exact False.elim (he rfl)

end Matrix
end Tsumugi
