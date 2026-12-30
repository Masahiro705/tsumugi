import Tsumugi.Linear.Determinant.Multiplicative

/-!
# Invariance under transpose

Separate the upper left corner from the first row expansion. Each
remaining minor still contains column zero. Expanding along that column
leaves a double sum indexed by a nonzero row and a nonzero column.
Transposition exchanges the indices.
-/

namespace Tsumugi.Matrix
open Expansion
universe u
variable {R : Type u} {n : Nat} [CommRing R]

theorem det_sign_expansion (A : Matrix R (n+1) (n+1)) :
    det A = fsum (fun j => A 0 j * sign j.val * det (minor A j)) := by
  rw [det_expand]
  apply congrArg fsum
  funext j
  rw [Tsumugi.mul_assoc, sign_mul]

private def crossTerm (A : Matrix R (n+2) (n+2)) (j i : Fin (n+1)) : R :=
  (A 0 j.succ * sign (j.val+1)) *
    (A i.succ 0 * sign i.val * det (minor (minor A j.succ).transpose i))

private theorem doubleExpansion (A : Matrix R (n+2) (n+2))
    (ih : ∀ M : Matrix R (n+1) (n+1), det M.transpose = det M) :
    det A = A 0 0 * det (minor A 0) + fsum (fun j => fsum (crossTerm A j)) := by
  rw [det_sign_expansion, fsum_succ, show sign (R := R) (0 : Fin (n+2)).val = 1 from rfl,
      mul_one]
  apply congrArg (fun b => A 0 0 * det (minor A 0) + b)
  apply congrArg fsum
  funext j
  rw [← ih, det_sign_expansion, mul_fsum]
  apply congrArg fsum
  funext i
  have e : (minor A j.succ).transpose 0 i = A i.succ 0 :=
    congrArg (A i.succ) (skip_succ_zero j)
  rw [e]
  rfl

omit [CommRing R] in
private theorem crossMinor (A : Matrix R (n+2) (n+2)) (j i : Fin (n+1)) :
    minor (minor A j.succ).transpose i =
      (minor (minor A.transpose i.succ).transpose j).transpose := by
  apply ext
  intro a b
  change A (skip i b).succ (skip j.succ a.succ) =
    A (skip i.succ b.succ) (skip j a).succ
  rw [skip_succ_succ, skip_succ_succ]

private theorem crossTerm_swap (A : Matrix R (n+2) (n+2))
    (ih : ∀ M : Matrix R n n, det M.transpose = det M) (j i : Fin (n+1)) :
    crossTerm A j i = crossTerm A.transpose i j := by
  unfold crossTerm
  rw [crossMinor A, ih, sign_succ, sign_succ, mul_neg, mul_neg, neg_mul, neg_mul,
    mul_left_comm (A 0 j.succ * sign j.val) (A i.succ 0 * sign i.val)]
  rfl

theorem det_transpose (A : Matrix R n n) : det A.transpose = det A := by
  let P := fun k => ∀ M : Matrix R k k, det M.transpose = det M
  suffices ∀ k : Nat, P k ∧ P (k+1) from (this n).1 A
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ => rfl, ?_⟩
    intro B
    rw [det_one, det_one]
    rfl
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    intro B
    have e : minor B.transpose 0 = (minor B 0).transpose :=
      ext fun i j => (minor_zero B.transpose i j).trans (minor_zero B j i).symm
    rw [doubleExpansion B.transpose ih.2, doubleExpansion B ih.2, e, ih.2,
      fsum_comm (crossTerm B.transpose)]
    apply congrArg (fun b => B 0 0 * det (minor B 0) + b)
    exact congrArg fsum (funext fun j => congrArg fsum
      (funext fun i => (crossTerm_swap B ih.1 j i).symm))

theorem diagProduct_transpose {R : Type u} [One R] [Mul R] (A : Matrix R n n) : diagProduct A.transpose = diagProduct A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : minor A.transpose 0 = (minor A 0).transpose :=
      ext fun i j => (minor_zero A.transpose i j).trans (minor_zero A j i).symm
    rw [diagProduct, e, ih]
    rfl

theorem det_upperTriangular (A : Matrix R n n) (h : ∀ i j, j < i → A i j = 0) :
    det A = diagProduct A :=
  (det_transpose A).symm.trans ((det_lowerTriangular A.transpose
    (fun i j hij => h j i hij)).trans (diagProduct_transpose A))

end Tsumugi.Matrix
