import Tsumugi.Algebra.Module

/-!
# Sums over a finite ordinal

The empty sum is the additive identity. No ordering or equality test on
the summands is required. Splitting off coordinate zero fixes the order.
-/

namespace Tsumugi

universe u v w

section
variable {V : Type v} [AddCommMonoid V] {m n : Nat}

def fsum : {n : Nat} → (Fin n → V) → V
  | 0, _ => 0
  | _ + 1, f => f 0 + fsum (fun i => f i.succ)

theorem fsum_empty (f : Fin 0 → V) : fsum f = 0 := rfl

theorem fsum_succ (f : Fin (n+1) → V) :
    fsum f = f 0 + fsum (fun i : Fin n => f i.succ) := rfl

theorem fsum_zero (n : Nat) : fsum (fun _ : Fin n => (0 : V)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fsum_succ, zero_add, ih]

theorem fsum_add (f g : Fin n → V) :
    fsum (fun i => f i + g i) = fsum f + fsum g := by
  induction n with
  | zero => exact (zero_add 0).symm
  | succ n ih =>
    rw [fsum_succ, fsum_succ f, fsum_succ g, ih (fun i => f i.succ) (fun i => g i.succ)]
    exact add_add_add_comm _ _ _ _

theorem fsum_comm (f : Fin m → Fin n → V) :
    fsum (fun i => fsum (f i)) = fsum (fun j => fsum (fun i => f i j)) := by
  induction m with
  | zero => exact (fsum_zero n).symm
  | succ m ih =>
    simp only [fsum_succ (n := m), fsum_add]
    rw [ih (fun i => f i.succ)]

theorem fsum_ite (i : Fin n) (f : Fin n → V) :
    fsum (fun j => if i = j then f j else 0) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [fsum_succ]
    induction i using Fin.cases with
    | zero =>
      have ne (j : Fin n) : (0 : Fin (n+1)) ≠ j.succ := fun h => j.succ_ne_zero h.symm
      simp only [ne, ↓reduceIte, fsum_zero, add_zero]
    | succ i =>
      simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj, zero_add]
      exact ih i (fun j => f j.succ)

theorem fsum_hom {W : Type w} [AddCommMonoid W] (g : V → W)
    (hz : g 0 = 0) (ha : ∀ a b, g (a+b) = g a + g b) (f : Fin n → V) :
    g (fsum f) = fsum (fun i => g (f i)) := by
  induction n with
  | zero => exact hz
  | succ n ih => rw [fsum_succ, ha, ih, fsum_succ]

theorem fsum_apply {ι : Type w} (f : Fin n → ι → V) (i : ι) :
    fsum f i = fsum (fun j => f j i) :=
  fsum_hom (fun g : ι → V => g i) rfl (fun _ _ => rfl) f

theorem smul_fsum {R : Type u} [Semiring R] [Module R V] (a : R) (f : Fin n → V) :
    a • fsum f = fsum (fun i => a • f i) := fsum_hom _ (smul_zero a) (smul_add a) f

end

section
variable {R : Type u} [Semiring R] {n : Nat}

theorem mul_fsum (a : R) (f : Fin n → R) :
    a * fsum f = fsum (fun i => a * f i) := fsum_hom _ (mul_zero a) (mul_add a) f

theorem fsum_mul (f : Fin n → R) (a : R) :
    fsum f * a = fsum (fun i => f i * a) :=
  fsum_hom (fun x => x * a) (zero_mul a) (fun x y => add_mul x y a) f

end
end Tsumugi
