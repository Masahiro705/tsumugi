import Tsumugi.Linear.Determinant.Expansion

/-!
# The determinant is the normalized alternating form

Expand the first argument in the standard basis. A shear eliminates its
coordinate from every remaining vector. The resulting form lives in one
dimension less. Swapping slots preserves equality of two alternating forms even when
the scalars do not admit subtraction.
-/

namespace Tsumugi
universe u
variable {R : Type u} {n : Nat} [CommRing R]
open Matrix Matrix.Expansion Tuple

namespace Alternating

/-- A single row contributes through its coordinates in the standard basis. -/
theorem head_formula {R : Type u} [Semiring R] {k : Nat} {f : (Fin (k+1) → Fin n → R) → R}
    (h : Alternating f) (x : Fin n → R) (t : Fin k → Fin n → R) :
    f (cons x t) = fsum (fun j => x j * f (cons (unitVector R j) t)) := by
  calc
    _ = fsum (fun j => f (cons (x j • unitVector R j) t)) := by
      rw [← h.map_sum, standard_expansion]
    _ = _ := congrArg fsum (funext fun j => h.smul _ _ _)

/-- Agreement at the standard basis determines the form on every tuple
over any semiring. Remove each coordinate by reconstructing the input
from its projection and a multiple of the chosen basis vector. -/
theorem eq_of_basis {R : Type u} [Semiring R] {f g : (Fin n → Fin n → R) → R}
    (hf : Alternating f) (hg : Alternating g) (h : f (unitVector R) = g (unitVector R))
    (rows : Fin n → Fin n → R) : f rows = g rows := by
  induction n with
  | zero =>
    rw [show rows = unitVector R from funext fun i => Fin.elim0 i]
    exact h
  | succ n ih =>
    let x := rows 0
    let t := fun i : Fin n => rows i.succ
    have elim {k : (Fin (n+1) → Fin (n+1) → R) → R} (hk : Alternating k) (j : Fin (n+1)) :
        k (cons (unitVector R j) t) =
          k (cons (unitVector R j) (fun i => insertZero j (project j (t i)))) := by
      have e := hk.shear_add (unitVector R j) (fun i => t i j)
        (fun i => insertZero j (project j (t i)))
      simpa only [insert_project_add] using e
    rw [show rows = cons x t from (eta rows).symm, hf.head_formula, hg.head_formula]
    apply congrArg fsum
    funext j
    rw [elim hf, elim hg]
    apply congrArg (fun a => x j * a)
    refine ih ((hf.rest _).precomp (insertZero j)) ((hg.rest _).precomp (insertZero j))
      ?_ (fun i => project j (t i))
    simp only [insert_unit]
    exact hf.rotate_eq_of_eq hg _ j h

/-- The exact boundary for a normalized determinant in dimension at
least two. Its existence forces a commutative ring, and a single additive
inverse of one supplies negation without any choice principle. -/
theorem exists_normalized_iff (R : Type u) [Semiring R] (n : Nat) :
    (∃ f : (Fin (n+2) → Fin (n+2) → R) → R, Alternating f ∧ f (unitVector R) = 1) ↔
      (∀ a b : R, a * b = b * a) ∧ ∃ c : R, 1 + c = 0 := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨hf.mul_comm_of_normalized _ h, hf.exists_add_inv_of_normalized _ h 1⟩
  · rintro ⟨comm, c, hc⟩
    letI : CommSemiring R := { ‹Semiring R› with mul_comm := comm }
    letI : CommRing R := {
      ‹CommSemiring R› with
      neg a := a * c
      neg_add_cancel a := by
        change a * c + a = 0
        rw [add_comm]
        exact (show a + a * c = a * (1+c) by rw [Tsumugi.mul_add, mul_one]).trans
          (by rw [hc, Tsumugi.mul_zero]) }
    exact ⟨volume, det_alternating R _, det_identity _⟩

/-- The ring formula follows by comparing with the scaled determinant. -/
theorem volume_formula {f : (Fin n → Fin n → R) → R} (h : Alternating f)
    (rows : Fin n → Fin n → R) : f rows = volume rows * f (unitVector R) := by
  refine h.eq_of_basis ((det_alternating R n).scale_right (f (unitVector R))) ?_ rows
  change f (unitVector R) = det (identity R n) * f (unitVector R)
  rw [det_identity, one_mul]

theorem normalized_eq_det {f : (Fin n → Fin n → R) → R} (h : Alternating f)
    (h₁ : f (unitVector R) = 1) (A : Matrix R n n) : f A.entry = det A := by
  rw [h.volume_formula, h₁, mul_one]
  rfl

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

/-- With scalar zero cases in Prop we can retain a witness. Test the
current linear form on each row. If all tests vanish its coefficients
give a nonzero null vector. Otherwise fix a successful row and recurse. -/
theorem null_or_rows {R : Type u} [Semiring R] [ZeroCases R] {m k : Nat} (A : Matrix R m n)
    {f : (Fin k → Fin n → R) → R} (hf : Alternating f)
    (w : Fin k → Fin n → R) (hw : f w ≠ 0) :
    (∃ x, x ≠ 0 ∧ A.act x = 0) ∨ ∃ s : Fin k → Fin m, f (fun i => A (s i)) ≠ 0 := by
  induction k with
  | zero =>
    have e : w = (fun i : Fin 0 => A (Fin.elim0 i)) := funext fun i => Fin.elim0 i
    exact Or.inr ⟨Fin.elim0, fun h => hw ((congrArg f e).trans h)⟩
  | succ k ih =>
    let t := fun i : Fin k => w i.succ
    rcases ZeroCases.finite (fun j => f (cons (A j) t)) with h | ⟨j, hj⟩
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
    · cases ih (hf.rest (A j)) t hj with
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
theorem null_or_nonzero_minor [NontrivialSemiring R] [ZeroCases R] {m : Nat}
    (A : Matrix R m n) :
    (∃ x, x ≠ 0 ∧ A.act x = 0) ∨ ∃ s : Fin n → Fin m, det (selectRows A s) ≠ 0 :=
  Alternating.null_or_rows A (det_alternating R n) (unitVector R)
    (fun h => one_ne_zero ((det_identity (R := R) n).symm.trans h))

theorem null_vector_of_det_zero [NontrivialSemiring R] [ZeroCases R]
    (A : Matrix R n n) (h : det A = 0) : ∃ x, x ≠ 0 ∧ A.act x = 0 := by
  cases null_or_nonzero_minor A with
  | inl e => exact e
  | inr hs =>
    obtain ⟨s, he⟩ := hs
    rw [selectRows_eq_mul, det_mul, h, Tsumugi.mul_zero] at he
    exact False.elim (he rfl)

end Matrix
end Tsumugi
