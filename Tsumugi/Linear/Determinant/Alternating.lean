import Tsumugi.Linear.Determinant.Indices

/-!
# Alternating multilinear forms on tuples

The recursive criterion asks for linearity in the first slot, the same
property on each remaining slice, and vanishing at equal adjacent entries.
The last condition implies the signed interchange law by polarization.
-/

namespace Tsumugi
universe u v w
variable {R : Type u} {V : Type v} {W : Type w} {n d : Nat}

namespace Tuple

def cons (x : V) (t : Fin n → V) : Fin (n+1) → V := Fin.cases x t

theorem cons_zero (x : V) (t : Fin n → V) : cons x t 0 = x := rfl

theorem cons_succ (x : V) (t : Fin n → V) (i : Fin n) : cons x t i.succ = t i := rfl

theorem eta (t : Fin (n+1) → V) : cons (t 0) (fun i => t i.succ) = t := by
  funext i
  cases i using Fin.cases <;> rfl

theorem map_cons (g : V → W) (x : V) (t : Fin n → V) :
    (fun i => g (cons x t i)) = cons (g x) (fun i => g (t i)) := by
  funext i
  cases i using Fin.cases <;> rfl

end Tuple

open Tuple Matrix.Expansion

section Semiring
variable [Semiring R] [AddCommMonoid V] [Module R V]

/-- An alternating multilinear form of arbitrary arity, including zero. -/
def Alternating : {n : Nat} → ((Fin n → V) → R) → Prop
  | 0, _ => True
  | n+1, f =>
    (∀ x y t, f (cons (x + y) t) = f (cons x t) + f (cons y t)) ∧
    (∀ (a : R) x t, f (cons (a • x) t) = a * f (cons x t)) ∧
    (∀ x, Alternating (fun t => f (cons x t))) ∧
    (∀ x (t : Fin n → V) (h : 0 < n), t ⟨0,h⟩ = x → f (cons x t) = 0)

namespace Alternating

section First
variable {f : (Fin (n+1) → V) → R}

theorem add (h : Alternating f) (x y : V) (t : Fin n → V) :
    f (cons (x + y) t) = f (cons x t) + f (cons y t) := h.1 x y t

theorem smul (h : Alternating f) (a : R) (x : V) (t : Fin n → V) :
    f (cons (a • x) t) = a * f (cons x t) := h.2.1 a x t

theorem rest (h : Alternating f) (x : V) : Alternating (fun t => f (cons x t)) :=
  h.2.2.1 x

theorem zero (h : Alternating f) (t : Fin n → V) : f (cons 0 t) = 0 := by
  have e := h.smul 0 0 t
  rwa [zero_smul, zero_mul] at e

theorem map_sum (h : Alternating f) (x : Fin d → V) (t : Fin n → V) :
    f (cons (fsum x) t) = fsum (fun j => f (cons (x j) t)) :=
  fsum_hom (fun y => f (cons y t)) (h.zero t) (fun a b => h.add a b t) x

end First

section Two
variable {f : (Fin (n+2) → V) → R}

theorem repeated (h : Alternating f) (x : V) (t : Fin n → V) :
    f (cons x (cons x t)) = 0 :=
  h.2.2.2 x (cons x t) (Nat.zero_lt_succ n) rfl

end Two

theorem sum {g : Fin d → (Fin n → V) → R} (h : ∀ i, Alternating (g i)) :
    Alternating (fun t => fsum fun i => g i t) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun x y t => ?_, fun a x t => ?_, fun x => ?_, fun x t p e => ?_⟩
    · exact (congrArg fsum (funext fun i => (h i).add x y t)).trans (fsum_add _ _)
    · exact (congrArg fsum (funext fun i => (h i).smul a x t)).trans (mul_fsum _ _).symm
    · exact ih (g := fun i t => g i (cons x t)) (fun i => (h i).rest x)
    · exact (congrArg fsum (funext fun i => (h i).2.2.2 x t p e)).trans (fsum_zero _)

theorem precomp [AddCommMonoid W] [Module R W] {f : (Fin n → V) → R}
    (h : Alternating f) (g : LinearMap R W V) :
    Alternating (fun t => f (fun i => g (t i))) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun x y t => ?_, fun a x t => ?_, fun x => ?_, fun x t p e => ?_⟩
    · simp only [map_cons, g.map_add, h.add]
    · simp only [map_cons, g.map_smul, h.smul]
    · simp only [map_cons]
      exact ih (h.rest (g x))
    · simp only [map_cons]
      exact h.2.2.2 _ _ p (congrArg g e)

end Alternating
end Semiring

namespace Alternating
section CommSemiring
variable [CommSemiring R] [AddCommMonoid V] [Module R V]

theorem scale {f : (Fin n → V) → R} (h : Alternating f) (a : R) :
    Alternating (fun t => a * f t) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun x y t => ?_, fun b x t => ?_, fun x => ih (h.rest x), fun x t p e => ?_⟩
    · simp only [h.add, mul_add]
    · simp only [h.smul]
      exact mul_left_comm _ _ _
    · simp only [h.2.2.2 x t p e, mul_zero]

end CommSemiring

variable [CommRing R] [AddCommMonoid V] [Module R V]

theorem swap {f : (Fin (n+2) → V) → R} (h : Alternating f) (x y : V) (t : Fin n → V) :
    f (cons x (cons y t)) = -f (cons y (cons x t)) := by
  have e := h.repeated (x+y) t
  rw [h.add, (h.rest x).add, (h.rest y).add, h.repeated, h.repeated,
    zero_add, add_zero] at e
  exact (neg_eq_of_add_eq_zero ((add_comm _ _).trans e)).symm

/-- Move the entry at j to position zero and keep the other entries in order. -/
theorem rotate {f : (Fin (n+1) → V) → R} (h : Alternating f)
    (b : Fin (n+1) → V) (j : Fin (n+1)) :
    f (cons (b j) (fun k => b (Matrix.skip j k))) = sign j.val * f b := by
  have head {d : Nat} (b : Fin (d+1) → V) (g : (Fin (d+1) → V) → R) :
      g (cons (b 0) (fun k => b (Matrix.skip 0 k))) = sign (0 : Fin (d+1)).val * g b := by
    simp only [Matrix.skip_zero, eta]
    exact (one_mul _).symm
  induction n with
  | zero =>
    cases j using Fin.cases with
    | zero => exact head _ _
    | succ i => exact Fin.elim0 i
  | succ n ih =>
    cases j using Fin.cases with
    | zero => exact head _ _
    | succ j =>
      let t := fun k : Fin (n+1) => b k.succ
      have e : (fun k => b (Matrix.skip j.succ k)) =
          cons (b 0) (fun k => t (Matrix.skip j k)) := by
        funext k
        cases k using Fin.cases with
        | zero => rw [Matrix.skip_succ_zero]; rfl
        | succ i => rw [Matrix.skip_succ_succ]; rfl
      rw [e, h.swap, Fin.val_succ, sign_succ, neg_mul]
      have r := ih (h.rest (b 0)) t j
      rw [show cons (b 0) t = b from eta b] at r
      exact congrArg Neg.neg r

/-- Adding a multiple of the distinguished vector to every later vector
does not affect the value. The coefficient may vary from vector to vector. -/
theorem shear {f : (Fin (n+1) → V) → R} (h : Alternating f) (v : V)
    (g : V → V) (c : V → R) (hg : ∀ x, g x = x + c x • v) (t : Fin n → V) :
    f (cons v (fun i => g (t i))) = f (cons v t) := by
  induction n with
  | zero =>
    have e : (fun i => g (t i)) = t := funext fun i => Fin.elim0 i
    rw [e]
  | succ n ih =>
    let xs := fun i : Fin n => t i.succ
    have e : (fun i => g (t i)) = cons (g (t 0)) (fun i => g (xs i)) :=
      (eta (fun i => g (t i))).symm
    rw [e, hg, (h.rest v).add, (h.rest v).smul, h.repeated, mul_zero, add_zero,
        h.swap, ih (h.rest (t 0)) xs, ← h.swap]
    exact congrArg (fun y => f (cons v y)) (eta t)

theorem vanishes_of_zero {f : (Fin (n+1) → V) → R} (h : Alternating f)
    (b : Fin (n+1) → V) (j : Fin (n+1)) (hj : b j = 0) : f b = 0 := by
  have e := h.rotate b j
  rw [hj, h.zero, sign_mul] at e
  split at e
  · exact e.symm
  · exact (neg_neg _).symm.trans ((congrArg Neg.neg e.symm).trans neg_zero)

end Alternating
end Tsumugi
