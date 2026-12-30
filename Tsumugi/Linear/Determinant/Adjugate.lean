import Tsumugi.Linear.Determinant.Transpose

/-!
# Adjugates over commutative rings

The product A adj(A) is a row expansion. On the diagonal it is the
determinant, off the diagonal the expanded matrix has a repeated row.
Transposition gives the other product.
-/

namespace Tsumugi.Matrix
open Tuple Expansion
universe u
variable {R : Type u} {n : Nat} [CommRing R]

/-- Signed minor for arbitrary indices, with zero-based parity. -/
def cofactor (A : Matrix R (n+1) (n+1)) (i j : Fin (n+1)) : R :=
  sign i.val * (sign j.val * det (of fun k l => A (skip i k) (skip j l)))

/-- The transpose of the cofactor matrix. -/
def adjugate : {k : Nat} → Matrix R k k → Matrix R k k
  | 0, _ => of fun i => Fin.elim0 i
  | _+1, A => of fun j i => cofactor A i j

theorem adjugate_transpose (A : Matrix R n n) :
    adjugate A.transpose = (adjugate A).transpose := by
  cases n with
  | zero => exact ext fun i => Fin.elim0 i
  | succ n =>
    apply ext
    intro i j
    let B : Matrix R n n := of fun k l => A (skip i k) (skip j l)
    change sign j.val * (sign i.val * det B.transpose) = sign i.val * (sign j.val * det B)
    rw [det_transpose, mul_left_comm]

theorem det_repeated_head (t : Fin (n+1) → Fin (n+2) → R) (j : Fin (n+1)) :
    volume (cons (t j) t) = 0 := by
  have h := det_alternating R (n+2)
  have e := (h.rest (t j)).rotate t j
  rw [h.repeated, sign_mul] at e
  split at e
  · exact e.symm
  · exact (neg_neg _).symm.trans ((congrArg Neg.neg e.symm).trans neg_zero)

private theorem sign_cancel (i : Nat) (a : R) : sign i * (sign i * a) = a := by
  rw [sign_mul, sign_mul]
  split
  · rfl
  · exact neg_neg _

theorem mul_adjugate (A : Matrix R n n) :
    mul A (adjugate A) = scale (det A) (identity R n) := by
  cases n with
  | zero => exact ext fun i => Fin.elim0 i
  | succ n =>
    apply ext
    intro p i
    let t := fun k => A (skip i k)
    have e : mul A (adjugate A) p i = sign i.val * volume (cons (A p) t) := by
      rw [expand, mul_fsum]
      apply congrArg fsum
      funext j
      let d := det (of fun k l => A (skip i k) (skip j l))
      change A p j * (sign i.val * (sign j.val * d)) = sign i.val * (A p j * sign j.val * d)
      rw [mul_left_comm (A p j), Tsumugi.mul_assoc (A p j)]
    rw [e]
    change _ = det A * (if p = i then 1 else 0)
    split
    · next he =>
        subst p
        have hr := (det_alternating R (n+1)).rotate A.entry i
        rw [show volume (cons (A i) t) = sign i.val * det A from hr, sign_cancel, mul_one]
    · next hn =>
        obtain ⟨k, rfl⟩ := (eq_or_skip i p).resolve_left hn
        have hz : volume (cons (A (skip i k)) t) = 0 := by
          cases n with
          | zero => exact Fin.elim0 k
          | succ _ => exact det_repeated_head t k
        rw [hz, Tsumugi.mul_zero, Tsumugi.mul_zero]

theorem adjugate_mul (A : Matrix R n n) :
    mul (adjugate A) A = scale (det A) (identity R n) := by
  have h := congrArg transpose (mul_adjugate A.transpose)
  rw [transpose_mul, adjugate_transpose, transpose_transpose, transpose_transpose,
      det_transpose, scale, transpose_map, transpose_identity] at h
  exact h

/-- A supplied multiplicative inverse of the determinant suffices, even
when the coefficient ring is not a field. -/
theorem inverse_of_det_unit (A : Matrix R n n) (d : R) (hd : d * det A = 1) :
    IsInverse A (scale d (adjugate A)) := by
  constructor
  · rw [mul_scale, mul_adjugate, scale_scale, hd, one_scale]
  · rw [scale_mul, adjugate_mul, scale_scale, hd, one_scale]

theorem invertible_iff_det_unit (A : Matrix R n n) :
    (∃ B, IsInverse A B) ↔ ∃ d, d * det A = 1 := by
  constructor
  · rintro ⟨B, h⟩
    exact ⟨det B, (det_mul B A).symm.trans ((congrArg det h.2).trans (det_identity _))⟩
  · rintro ⟨d, hd⟩
    exact ⟨_, inverse_of_det_unit A d hd⟩

/-- Replace exactly the given column. -/
def replaceColumn (A : Matrix R n n) (j : Fin n) (b : Fin n → R) : Matrix R n n :=
  of fun i k => if k = j then b i else A i k

omit [CommRing R] in
theorem replaceColumn_self (A : Matrix R n n) (j : Fin n) (b : Fin n → R) (i : Fin n) :
    replaceColumn A j b i j = b i := by
  simp only [replaceColumn, ↓reduceIte]

omit [CommRing R] in
theorem replaceColumn_ne (A : Matrix R n n) (j : Fin n) (b : Fin n → R)
    (i k : Fin n) (h : k ≠ j) : replaceColumn A j b i k = A i k := by
  simp only [replaceColumn, h, ↓reduceIte]

theorem adjugate_replaceColumn (A : Matrix R n n) (j : Fin n) (b : Fin n → R) :
    adjugate (replaceColumn A j b) j = adjugate A j := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ n =>
    funext i
    have e : (of fun k l => replaceColumn A j b (skip i k) (skip j l)) =
        (of fun k l => A (skip i k) (skip j l)) :=
      ext fun k l => replaceColumn_ne A j b _ _ (skip_ne j l)
    change cofactor (replaceColumn A j b) i j = cofactor A i j
    rw [cofactor, cofactor, e]

theorem det_replaceColumn (A : Matrix R n n) (j : Fin n) (b : Fin n → R) :
    det (replaceColumn A j b) = act (adjugate A) b j := by
  let B := replaceColumn A j b
  have e := congrArg (fun M : Matrix R n n => M j j) (adjugate_mul B)
  change fsum (fun k => adjugate B j k * B k j) =
      det B * (if j = j then 1 else 0) at e
  simp only [B, adjugate_replaceColumn, replaceColumn_self, ↓reduceIte, mul_one] at e
  exact e.symm

theorem act_scale {R : Type u} [Semiring R] {m : Nat} (a : R) (A : Matrix R m n) (x : Fin n → R) :
    act (scale a A) x = a • act A x := by
  funext i
  change fsum (fun j => a * A i j * x j) = a * fsum (fun j => A i j * x j)
  simp only [mul_fsum, Tsumugi.mul_assoc]

/-- The undivided Cramer identity holds even for singular matrices. -/
theorem cramer_identity (A : Matrix R n n) (j : Fin n) (x : Fin n → R) :
    det (replaceColumn A j (act A x)) = det A * x j := by
  rw [det_replaceColumn, ← act_mul, adjugate_mul, act_scale, act_identity]
  rfl

/-- A right inverse of a square matrix over a commutative ring
already forces its determinant to be a unit. -/
theorem surjective_iff_invertible (A : Matrix R n n) :
    Function.Surjective A.act ↔ ∃ B, IsInverse A B := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := (surjective_iff_right_inverse A).mp h
    apply (invertible_iff_det_unit A).mpr
    exact ⟨det B, (mul_comm (det B) (det A)).trans
      ((det_mul A B).symm.trans ((congrArg det hB).trans (det_identity n)))⟩
  · rintro ⟨B, hB⟩
    exact (surjective_iff_right_inverse A).mpr ⟨B, hB.1⟩

/-- Zero divisors are allowed. The scalar determinant annihilates every
coordinate of every null vector. -/
theorem det_mul_of_null_vector (A : Matrix R n n) (x : Fin n → R)
    (hx : act A x = 0) (i : Fin n) : det A * x i = 0 := by
  have e := congrArg (act (adjugate A)) hx
  rw [← act_mul, adjugate_mul, act_scale, act_identity, act_zero] at e
  exact congrFun e i

theorem injective_iff_det_regular (A : Matrix R n n) :
    Function.Injective A.act ↔ ∀ z, z * det A = 0 → z = 0 := by
  refine ⟨det_regular_of_injective A, ?_⟩
  intro h x y e
  have hx : act A (x + -y) = 0 := (A.toLinearMap.map_eq_iff x y).mp e
  apply (add_neg_eq_zero_iff x y).mp
  funext i
  exact h _ ((mul_comm _ _).trans (det_mul_of_null_vector A (x + -y) hx i))

theorem det_ne_zero_of_right_inverse [NontrivialSemiring R] {A B : Matrix R n n}
    (h : mul A B = identity R n) : det A ≠ 0 := by
  intro e
  have p := det_mul A B
  rw [h, det_identity, e, Tsumugi.zero_mul] at p
  exact zero_ne_one p.symm

/-! These propositions require existence of scalar inverses, without a
function implementing division. -/

variable [IsField R]

theorem det_ne_zero_iff (A : Matrix R n n) : det A ≠ 0 ↔ ∃ B, IsInverse A B := by
  constructor
  · intro h
    obtain ⟨d, hd⟩ := IsField.exists_inv (det A) h
    exact (invertible_iff_det_unit A).mpr ⟨d, (mul_comm _ _).trans hd⟩
  · rintro ⟨_, h⟩
    exact det_ne_zero_of_right_inverse h.1

/-- The full determinant criterion in size one already forces every
nonzero element of the ring to have an inverse. -/
theorem det_criterion_one_iff_isField (K : Type u) [CommRing K] :
    (∀ A : Matrix K 1 1, det A ≠ 0 ↔ ∃ B, IsInverse A B) ↔ IsField K := by
  constructor
  · intro h
    refine { zero_ne_one := ?_, exists_inv := ?_ }
    · have hn := (h (identity K 1)).mpr
        ⟨identity K 1, identity_mul _, identity_mul _⟩
      rw [det_identity] at hn
      exact fun he => hn he.symm
    · intro a ha
      let A : Matrix K 1 1 := of fun _ _ => a
      have e : det A = a := det_one A
      obtain ⟨d, hd⟩ := (invertible_iff_det_unit A).mp
        ((h A).mp (fun he => ha (e.symm.trans he)))
      rw [e] at hd
      exact ⟨d, (mul_comm a d).trans hd⟩
  · intro h A
    letI : IsField K := h
    exact det_ne_zero_iff A

theorem injective_iff_invertible (A : Matrix R n n) :
    Function.Injective A.act ↔ ∃ B, IsInverse A B := by
  constructor
  · exact fun h => (det_ne_zero_iff A).mp (det_ne_zero_of_injective A h)
  · rintro ⟨_, h⟩
    exact injective_of_left_inverse h.2

theorem injective_iff_surjective (A : Matrix R n n) :
    Function.Injective A.act ↔ Function.Surjective A.act :=
  (injective_iff_invertible A).trans (surjective_iff_invertible A).symm

theorem det_ne_zero_iff_unique_solution (A : Matrix R n n) :
    det A ≠ 0 ↔ ∀ y, HasUnique (fun x => act A x = y) :=
  (det_ne_zero_iff A).trans (unique_solution_iff_invertible A).symm

theorem det_zero_of_null_coordinate (A : Matrix R n n) (x : Fin n → R)
    (hx : act A x = 0) (i : Fin n) (hi : x i ≠ 0) : det A = 0 := by
  obtain ⟨d, hd⟩ := IsField.exists_inv (x i) hi
  calc
    det A = det A * (x i * d) := by rw [hd, mul_one]
    _ = 0 := by rw [← Tsumugi.mul_assoc, det_mul_of_null_vector A x hx i, Tsumugi.zero_mul]

theorem det_zero_of_null_vector [StableZero R] (A : Matrix R n n) (x : Fin n → R)
    (hn : x ≠ 0) (hx : act A x = 0) : det A = 0 := by
  apply StableZero.eq_zero
  intro h
  obtain ⟨B, hB⟩ := (det_ne_zero_iff A).mp h
  exact hn (injective_of_left_inverse hB.2 (hx.trans A.act_zero.symm))

/-- Branching in Prop on zero is used only to find a successful
selection of n rows. The inverse of that minor stays in Prop. -/
theorem injective_iff_left_inverse [ZeroCases R] {m : Nat} (A : Matrix R m n) :
    Function.Injective A.act ↔ ∃ B, mul B A = identity R n := by
  constructor
  · intro hi
    cases null_or_nonzero_minor A with
    | inl hx =>
      obtain ⟨x, hn, h⟩ := hx
      exact False.elim (hn (hi (h.trans A.act_zero.symm)))
    | inr hs =>
      obtain ⟨s, he⟩ := hs
      obtain ⟨B, hB⟩ := (det_ne_zero_iff (selectRows A s)).mp he
      refine ⟨mul B (of fun i => unitVector R (s i)), ?_⟩
      rw [mul_assoc, ← selectRows_eq_mul A s]
      exact hB.2
  · rintro ⟨_, h⟩
    exact injective_of_left_inverse h

end Tsumugi.Matrix
