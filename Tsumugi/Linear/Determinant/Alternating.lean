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

/-- Polarization gives additive inverses on swapped values without
requiring subtraction on all scalars. -/
theorem swap_add (h : Alternating f) (x y : V) (t : Fin n → V) :
    f (cons x (cons y t)) + f (cons y (cons x t)) = 0 := by
  have e := h.repeated (x+y) t
  rw [h.add, (h.rest x).add, (h.rest y).add, h.repeated, h.repeated,
    zero_add, add_zero] at e
  exact e

/-- A normalized alternating form with at least two slots forces
additive inverses on the entire scalar semiring. -/
theorem exists_add_inv_of_normalized (h : Alternating f) (b : Fin (n+2) → V)
    (hb : f b = 1) (a : R) : ∃ c : R, a + c = 0 := by
  let t := fun i : Fin (n+1) => b i.succ
  have e := h.swap_add (a • b 0) (t 0) (fun i => t i.succ)
  rw [h.smul, eta t, show cons (b 0) t = b from eta b, hb, mul_one] at e
  exact ⟨_, e⟩

end Two

-- An additive inverse is unique even in a noncancellative monoid.
private theorem eq_of_common_inverse {a b c : R} (p : a+b = 0) (q : b+c = 0) : a = c := by
  rw [← add_zero a, ← q, ← add_assoc, p, zero_add]

/-- Scaling the first two slots in opposite orders gives the same value.
At a tuple normalized to one this forces commutativity of the scalars. -/
theorem mul_comm_of_normalized {f : (Fin (n+2) → V) → R} (h : Alternating f)
    (b : Fin (n+2) → V) (hb : f b = 1) (a c : R) : a * c = c * a := by
  let x := b 0
  let y := b (Fin.succ 0)
  let t := fun i : Fin n => b i.succ.succ
  have hxy : f (cons x (cons y t)) = 1 := by
    unfold x y t
    rw [eta (fun i : Fin (n+1) => b i.succ), eta b, hb]
  have p := h.swap_add (a • x) (c • y) t
  rw [h.smul, (h.rest x).smul, hxy, mul_one, h.smul, (h.rest y).smul] at p
  apply eq_of_common_inverse p
  have q := h.swap_add y x t
  rw [hxy] at q
  rw [← mul_assoc]
  exact (show c * a * f (cons y (cons x t)) + c * a =
      c * a * (f (cons y (cons x t)) + 1) by rw [mul_add, mul_one]).trans
    (by rw [q, mul_zero])

/-- Adding arbitrary multiples of the first vector to later slots
does not change the value. Coefficients are indexed by occurrence. -/
theorem shear_add {f : (Fin (n+1) → V) → R} (h : Alternating f) (v : V)
    (c : Fin n → R) (t : Fin n → V) :
    f (cons v (fun i => t i + c i • v)) = f (cons v t) := by
  induction n with
  | zero =>
    have e : (fun i => t i + c i • v) = t := funext fun i => Fin.elim0 i
    rw [e]
  | succ n ih =>
    let xs := fun i : Fin n => t i.succ
    let cs := fun i : Fin n => c i.succ
    have e : (fun i => t i + c i • v) =
        cons (t 0 + c 0 • v) (fun i => xs i + cs i • v) :=
      (eta (fun i => t i + c i • v)).symm
    rw [e, (h.rest v).add, (h.rest v).smul, h.repeated, mul_zero, add_zero]
    have hl := h.swap_add v (t 0) (fun i => xs i + cs i • v)
    rw [ih (h.rest (t 0)) cs xs] at hl
    exact (eq_of_common_inverse hl (h.swap_add (t 0) v xs)).trans
      (congrArg (fun y => f (cons v y)) (eta t))

theorem shear {f : (Fin (n+1) → V) → R} (h : Alternating f) (v : V)
    (g : V → V) (c : V → R) (hg : ∀ x, g x = x + c x • v) (t : Fin n → V) :
    f (cons v (fun i => g (t i))) = f (cons v t) := by
  simp only [hg]
  exact h.shear_add v (fun i => c (t i)) t

/-- Moving slot j to the front preserves the value for even j.
For odd j the two values sum to zero, without a global negation. -/
theorem rotate_parity {f : (Fin (n+1) → V) → R} (h : Alternating f)
    (b : Fin (n+1) → V) (j : Fin (n+1)) :
    let r := f (cons (b j) (fun k => b (Matrix.skip j k)))
    if j.val % 2 = 0 then r = f b else r + f b = 0 := by
  induction n with
  | zero =>
    cases j using Fin.cases with
    | zero => simp only [Fin.val_zero, Matrix.skip_zero, eta, ↓reduceIte]
    | succ i => exact Fin.elim0 i
  | succ n ih =>
    cases j using Fin.cases with
    | zero => simp only [Fin.val_zero, Matrix.skip_zero, eta, ↓reduceIte]
    | succ j =>
      let t := fun k : Fin (n+1) => b k.succ
      have e : (fun k => b (Matrix.skip j.succ k)) =
          cons (b 0) (fun k => t (Matrix.skip j k)) := by
        funext k
        cases k using Fin.cases with
        | zero => rw [Matrix.skip_succ_zero]; rfl
        | succ i => rw [Matrix.skip_succ_succ]; rfl
      have r := ih (h.rest (b 0)) t j
      dsimp only at r ⊢
      rw [show cons (b 0) t = b from eta b] at r
      have v := h.swap_add (t j) (b 0) (fun k => t (Matrix.skip j k))
      rw [e, Fin.val_succ, ← Nat.mod_add_mod j.val 2 1]
      cases Nat.mod_two_eq_zero_or_one j.val with
      | inl h0 =>
        rw [h0, ite_eq_left rfl] at r
        rw [h0, ite_eq_right (by decide)]
        rwa [r] at v
      | inr h1 =>
        rw [h1, ite_eq_right (by decide)] at r
        rw [h1, ite_eq_left rfl]
        exact eq_of_common_inverse v r

theorem rotate_eq_of_eq {f g : (Fin (n+1) → V) → R} (hf : Alternating f)
    (hg : Alternating g) (b : Fin (n+1) → V) (j : Fin (n+1)) (e : f b = g b) :
    f (cons (b j) (fun k => b (Matrix.skip j k))) =
      g (cons (b j) (fun k => b (Matrix.skip j k))) := by
  have p := hf.rotate_parity b j
  have q := hg.rotate_parity b j
  dsimp only at p q
  rw [e] at p
  split at p <;> rename_i h
  · rw [ite_eq_left h] at q
    exact p.trans q.symm
  · rw [ite_eq_right h] at q
    exact eq_of_common_inverse p ((add_comm _ _).trans q)

theorem vanishes_of_zero {f : (Fin (n+1) → V) → R} (h : Alternating f)
    (b : Fin (n+1) → V) (j : Fin (n+1)) (hj : b j = 0) : f b = 0 := by
  induction n with
  | zero =>
    cases j using Fin.cases with
    | zero => rw [← eta b, hj, h.zero]
    | succ i => exact Fin.elim0 i
  | succ n ih =>
    rw [← eta b]
    cases j using Fin.cases with
    | zero => rw [hj, h.zero]
    | succ i => exact ih (h.rest (b 0)) (fun k => b k.succ) i hj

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

/-- Right multiplication preserves left linearity over any semiring. -/
theorem scale_right {f : (Fin n → V) → R} (h : Alternating f) (a : R) :
    Alternating (fun t => f t * a) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine ⟨fun x y t => ?_, fun b x t => ?_, fun x => ih (h.rest x), fun x t p e => ?_⟩
    · simp only [h.add, add_mul]
    · simp only [h.smul, mul_assoc]
    · simp only [h.2.2.2 x t p e, zero_mul]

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
  exact (neg_eq_of_add_eq_zero ((add_comm _ _).trans (h.swap_add x y t))).symm

/-- Move the entry at j to position zero and keep the other entries in order. -/
theorem rotate {f : (Fin (n+1) → V) → R} (h : Alternating f)
    (b : Fin (n+1) → V) (j : Fin (n+1)) :
    f (cons (b j) (fun k => b (Matrix.skip j k))) = sign j.val * f b := by
  have r := h.rotate_parity b j
  dsimp only at r
  rw [sign_mul]
  split at r <;> rename_i p
  · rwa [ite_eq_left p]
  · rw [ite_eq_right p]
    exact (neg_eq_of_add_eq_zero ((add_comm _ _).trans r)).symm

end Alternating
end Tsumugi
