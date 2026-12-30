import Tsumugi.Linear.Determinant.Alternating

/-!
# Alternation and the cofactor expansion

For each omitted column j, projection erases that coordinate. The reverse
linear map inserts a zero there. Both maps remain available at n = 0.
-/

namespace Tsumugi.Matrix
universe u
variable {R : Type u} {n : Nat}

namespace Expansion
open Tuple

def project [Semiring R] (j : Fin (n+1)) : LinearMap R (Fin (n+1) → R) (Fin n → R) where
  toFun x k := x (skip j k)
  map_add _ _ := rfl
  map_smul _ _ := rfl

theorem project_apply [Semiring R] (j : Fin (n+1)) (x : Fin (n+1) → R) (k : Fin n) :
    project j x k = x (skip j k) := rfl

def insertZero [Semiring R] (j : Fin (n+1)) : LinearMap R (Fin n → R) (Fin (n+1) → R) where
  toFun := act (of fun i k => unitVector R (skip j k) i)
  map_add := act_add _
  map_smul a x := by
    funext i
    change fsum (fun k => unitVector R (skip j k) i * (a * x k)) =
      a * fsum (fun k => unitVector R (skip j k) i * x k)
    rw [mul_fsum]
    apply congrArg fsum
    funext k
    unfold unitVector
    split
    · rw [one_mul, one_mul]
    · rw [Tsumugi.zero_mul, Tsumugi.zero_mul, Tsumugi.mul_zero]

theorem insert_unit [Semiring R] (j : Fin (n+1)) (k : Fin n) :
    insertZero j (unitVector R k) = unitVector R (skip j k) :=
  act_unitVector (of fun i l => unitVector R (skip j l) i) k

theorem insert_at [Semiring R] (j : Fin (n+1)) (x : Fin n → R) : insertZero j x j = 0 := by
  change fsum (fun k => unitVector R (skip j k) j * x k) = 0
  simp only [unitVector, skip_ne, ↓reduceIte, Tsumugi.zero_mul, fsum_zero]

theorem insert_skip [Semiring R] (j : Fin (n+1)) (x : Fin n → R) (k : Fin n) :
    insertZero j x (skip j k) = x k := by
  refine Eq.trans (congrArg fsum (funext fun l => ?_)) (fsum_ite k x)
  change (if skip j l = skip j k then (1 : R) else 0) * x l = _
  have e : skip j l = skip j k ↔ k = l := ⟨fun h => (skip_injective j h).symm,
    fun h => congrArg (skip j) h.symm⟩
  simp only [e]
  split
  · exact one_mul _
  · exact Tsumugi.zero_mul _

theorem insert_project_add [Semiring R] (j : Fin (n+1)) (x : Fin (n+1) → R) :
    insertZero j (project j x) + x j • unitVector R j = x := by
  funext i
  change insertZero j (project j x) i + x j * unitVector R j i = x i
  cases eq_or_skip j i with
  | inl e =>
    subst i
    rw [insert_at]
    simp only [unitVector, ↓reduceIte, mul_one, zero_add]
  | inr h =>
    obtain ⟨k, rfl⟩ := h
    have ne : j ≠ skip j k := fun e => skip_ne j k e.symm
    rw [insert_skip, project_apply]
    simp only [unitVector, ne, ↓reduceIte, Tsumugi.mul_zero, add_zero]

variable [CommRing R]

theorem insert_project (j : Fin (n+1)) (x : Fin (n+1) → R) :
    insertZero j (project j x) = x + (-x j) • unitVector R j := by
  calc
    _ = insertZero j (project j x) + x j • unitVector R j + -(x j • unitVector R j) := by
          rw [add_assoc, add_neg_cancel, add_zero]
    _ = _ := by rw [insert_project_add, neg_smul]

/-- View the determinant as a function of the ordered tuple of rows. -/
def volume (rows : Fin n → Fin n → R) : R := det (of rows)

theorem expand (x : Fin (n+1) → R) (t : Fin n → Fin (n+1) → R) :
    volume (cons x t) =
      fsum (fun j => (x j * sign j.val) * volume (fun i => project j (t i))) := by
  unfold volume
  rw [det_expand]
  apply congrArg fsum
  funext j
  rw [Tsumugi.mul_assoc, sign_mul]
  rfl

private theorem weights (a b p q z : R) :
    a*p * (b*q * z) + b*(-q) * (a*p * z) = 0 := by
  rw [mul_neg, neg_mul, mul_left_comm (a*p) (b*q), add_neg_cancel]

theorem repeated (x : Fin (n+2) → R) (t : Fin n → Fin (n+2) → R) :
    volume (cons x (cons x t)) = 0 := by
  rw [expand]
  simp only [map_cons, expand, mul_fsum]
  apply pair_cancel
  intro a b hab
  have e : (fun i => project b (project a.castSucc (t i))) =
      (fun i => project a (project b.succ (t i))) :=
    funext fun i => funext fun k => congrArg (t i) (skip_comm hab k)
  have hl : skip a.castSucc b = b.succ :=
    skip_ge (j := a.castSucc) (k := b) hab
  have hr : skip b.succ a = a.castSucc :=
    skip_lt (j := b.succ) (k := a) (Nat.lt_succ_of_le hab)
  rw [e, project_apply, project_apply, hl, hr, Fin.val_castSucc, Fin.val_succ, sign_succ]
  exact weights _ _ _ _ _

end Expansion

variable [CommRing R]
open Tuple Expansion

/-- Determinant is alternating multilinear in its rows over every
commutative ring, without a decision on scalar equality. -/
theorem det_alternating (R : Type u) [CommRing R] (n : Nat) :
    Alternating (volume (R := R) (n := n)) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun x y t => ?_, fun a x t => ?_, fun x => ?_, fun x t h e => ?_⟩
    · rw [expand, expand, expand, ← fsum_add]
      apply congrArg fsum
      funext j
      change ((x j + y j) * sign j.val) * _ = _
      rw [Tsumugi.add_mul, Tsumugi.add_mul]
    · rw [expand, expand, mul_fsum]
      apply congrArg fsum
      funext j
      change (a * x j * sign j.val) * _ = _
      simp only [Tsumugi.mul_assoc]
    · simp only [expand]
      exact Alternating.sum (g := fun j t =>
        (x j * sign j.val) * volume (fun i => project j (t i))) fun j =>
          (ih.precomp (project j)).scale _
    · cases n with
      | zero => exact False.elim (Nat.lt_irrefl 0 h)
      | succ n =>
        have ht : t = cons x (fun k => t k.succ) := by
          rw [← e]
          exact (eta t).symm
        rw [ht]
        exact repeated _ _

theorem det_zero_row (A : Matrix R n n) (i : Fin n) (h : A i = 0) : det A = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => exact (det_alternating R (n+1)).vanishes_of_zero A.entry i h

end Tsumugi.Matrix
