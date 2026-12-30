import Tsumugi.Linear.Finite
import Tsumugi.Linear.Matrix.Basic
import Tsumugi.Linear.Matrix.Radical

/-!
# A square right inverse is a left inverse

We prove a scaled version. From AB = dI, some power of d makes A
injective in the sense that Ax = Ay implies d^k x = d^k y. The
induction step uses every candidate pivot in the first row. The
finite sum lemma combines their contributions without deciding
whether any scalar is zero, or inverting a pivot.
-/

namespace Tsumugi.Matrix

universe u
variable {R : Type u} [CommSemiring R] {n : Nat}

namespace DirectFinite
open Radical Coordinates

private def swap (p j : Fin (n+1)) : Fin (n+1) :=
  if j = 0 then p else if j = p then 0 else j

private theorem swap_swap (p j : Fin (n+1)) : swap p (swap p j) = j := by
  by_cases h : j = 0
  · subst j
    by_cases hp : p = 0 <;> simp [swap, hp]
  · by_cases e : j = p
    · subst j
      simp [swap, h]
    · simp [swap, h, e]

private def rest (p : Fin (n+1)) (j : Fin n) := swap p j.succ

private theorem split (p : Fin (n+1)) (f : Fin (n+1) → R) :
    fsum f = f p + fsum (fun j => f (rest p j)) := by
  have h (i j : Fin (n+1)) : swap p i = j ↔ swap p j = i :=
    ⟨fun e => e ▸ swap_swap p i, fun e => e ▸ swap_swap p j⟩
  have e : fsum (fun i => f (swap p i)) = fsum f := by
    calc
      _ = fsum (fun i => fsum (fun j => if swap p i = j then f j else 0)) :=
        congrArg fsum (funext fun i => (fsum_ite (swap p i) f).symm)
      _ = _ := by
        rw [fsum_comm (fun i j => if swap p i = j then f j else 0)]
        apply congrArg fsum
        funext j
        refine Eq.trans (congrArg fsum (funext fun i => ?_)) (fsum_ite (swap p j) (fun _ => f j))
        simp only [h i j]
  rw [← e, fsum_succ, show swap p 0 = p by simp [swap]]
  rfl

private def separates (A : Matrix R n n) (s : R) : Prop :=
  ∀ x y, A.act x = A.act y → ∀ i, s * x i = s * y i

section Pivot
variable (A B : Matrix R (n+1) (n+1)) (d : R) (p : Fin (n+1))

-- For A = [[a,r],[u,M]], B = [[b,s],[v,N]] in pivot coordinates,
-- set t = ab and w = Mv. Then t u + w a = 0.
private def t := A 0 p * B p 0

private def w (i : Fin n) :=
  fsum fun j => A i.succ (rest p j) * B (rest p j) 0

private def row (i : Fin n) (j : Fin (n+1)) :=
  t A B p * A i.succ j + w A B p i * A 0 j

private def C : Matrix R n n := of fun i j => row A B p i (rest p j)

private def N : Matrix R n n := of fun i j => B (rest p i) j.succ

private def tail (x : Fin (n+1) → R) (j : Fin n) := x (rest p j)

variable (h : ∀ x i, A.act (B.act x) i = d * x i)

include h in
private theorem row_pivot (i : Fin n) : row A B p i p = 0 := by
  have e := h (unitVector R 0) i.succ
  rw [act_unitVector, act, split p, unitVector, ite_eq_right (Ne.symm i.succ_ne_zero),
    Tsumugi.mul_zero] at e
  change A i.succ p * B p 0 + w A B p i = 0 at e
  unfold row t
  rw [Tsumugi.mul_assoc, mul_comm (B p 0), mul_comm (w A B p i), ← Tsumugi.mul_add,
    e, Tsumugi.mul_zero]

include h in
private theorem reduce (x : Fin (n+1) → R) (i : Fin n) :
    (C A B p).act (tail p x) i =
      t A B p * A.act x i.succ + w A B p i * A.act x 0 := by
  calc
    _ = fsum (fun j => row A B p i j * x j) := by
      rw [split p, row_pivot A B d p h, Tsumugi.zero_mul, zero_add]
      rfl
    _ = _ := by
      simp only [row, act, Tsumugi.add_mul, Tsumugi.mul_assoc, fsum_add, mul_fsum]

private theorem tail_lift (z : Fin n → R) :
    tail p (B.act (cons 0 z)) = (N B p).act z := by
  funext i
  change B (rest p i) 0 * 0 + (N B p).act z i = _
  rw [Tsumugi.mul_zero, zero_add]

include h in
private theorem reduce_lift (z : Fin n → R) (i : Fin n) :
    (C A B p).act ((N B p).act z) i = d * t A B p * z i := by
  rw [← tail_lift, reduce A B d p h, h, h]
  change t A B p * (d * z i) + w A B p i * (d * 0) = _
  rw [Tsumugi.mul_zero, Tsumugi.mul_zero, add_zero, mul_left_comm, Tsumugi.mul_assoc]

-- The first-row remainder acquires an explicit additive inverse.
-- This is the only cancellation needed, even if addition is idempotent.
private theorem recover (x y : Fin (n+1) → R) (s e : R)
    (hy : A.act y 0 = 0)
    (hs : ∀ j, e * tail p y j = s * tail p x j) :
    s * A.act x 0 + e * (A 0 p * y p) = s * (A 0 p * x p) := by
  have aux : s * fsum (fun j => A 0 (rest p j) * x (rest p j)) =
      e * fsum (fun j => A 0 (rest p j) * y (rest p j)) := by
    rw [mul_fsum, mul_fsum]
    apply congrArg fsum
    funext j
    rw [mul_left_comm s, mul_left_comm e]
    exact congrArg (fun z => A 0 (rest p j) * z) (hs j).symm
  rw [act, split p] at hy
  rw [act, split p, Tsumugi.mul_add s, aux, add_assoc, add_comm (e * _),
    ← Tsumugi.mul_add, hy, Tsumugi.mul_zero, add_zero]

private def lift (x : Fin (n+1) → R) :=
  B.act (cons 0 ((C A B p).act (tail p x)))

include h in
private theorem lift_tail (e : R) (he : separates (C A B p) e)
    (x : Fin (n+1) → R) (i : Fin n) :
    e * tail p (lift A B p x) i = (d * t A B p * e) * tail p x i := by
  rw [lift, tail_lift, Tsumugi.mul_assoc, mul_left_comm]
  apply he _ ((d * t A B p) • tail p x) _ i
  rw [act_smul]
  exact funext (reduce_lift A B d p h _)

include h in
private theorem lift_recover (e : R) (he : separates (C A B p) e)
    (x : Fin (n+1) → R) :
    (d * t A B p * e) * A.act x 0 + e * (A 0 p * lift A B p x p) =
      (d * t A B p * e) * (A 0 p * x p) := by
  apply recover A p _ _ _ _ _ (lift_tail A B d p h e he x)
  unfold lift
  rw [h]
  exact Tsumugi.mul_zero _

include h in
private theorem step (e : R) (he : separates (C A B p) e) :
    separates A (d * t A B p * (d * t A B p * e)) := by
  intro x y hxy j
  have hc : (C A B p).act (tail p x) = (C A B p).act (tail p y) := by
    funext i
    rw [reduce A B d p h, reduce A B d p h, hxy]
  have hl : lift A B p x = lift A B p y := by rw [lift, lift, hc]
  have hp := lift_recover A B d p h e he x
  rw [hxy, hl, lift_recover A B d p h e he y] at hp
  have each (k : Fin (n+1)) :
      d * t A B p * (d * t A B p * e) * x (swap p k) =
      d * t A B p * (d * t A B p * e) * y (swap p k) := by
    cases k using Fin.cases with
    | zero =>
      rw [show swap p 0 = p by simp [swap]]
      let s := d * t A B p * e
      change d * t A B p * s * x p = d * t A B p * s * y p
      have group (z : R) : d * t A B p * s * z = d * B p 0 * (s * (A 0 p * z)) := by
        rw [t, mul_comm (A 0 p), ← Tsumugi.mul_assoc d, Tsumugi.mul_assoc (d * B p 0),
          Tsumugi.mul_assoc (d * B p 0), mul_comm (A 0 p), Tsumugi.mul_assoc s]
      rw [group, group]
      exact congrArg (fun z => d * B p 0 * z) hp.symm
    | succ i =>
      have hx := lift_tail A B d p h e he x i
      rw [hl, lift_tail A B d p h e he y] at hx
      rw [Tsumugi.mul_assoc _ _ (x _), Tsumugi.mul_assoc _ _ (y _)]
      exact congrArg (fun z => d * t A B p * z) hx.symm
  have r := each (swap p j)
  rwa [swap_swap] at r

end Pivot

private theorem induction_bound (A B : Matrix R n n) (d : R) :
    (∀ x i, A.act (B.act x) i = d * x i) → ∃ k, separates A (pow d k) := by
  induction n generalizing d with
  | zero => exact fun _ => ⟨0, fun _ _ _ i => Fin.elim0 i⟩
  | succ n ih =>
    intro h
    have hd := h (unitVector R 0) 0
    rw [act_unitVector, show unitVector R (n := n+1) 0 0 = 1 by simp [unitVector], mul_one] at hd
    refine of_fsum (separates A) ?_ ?_ ?_ d (fun i => A 0 i * B i 0) hd ?_
    · intro x y _ i
      rw [Tsumugi.zero_mul, Tsumugi.zero_mul]
    · intro a b ha hb x y hxy i
      rw [Tsumugi.add_mul, Tsumugi.add_mul, ha x y hxy i, hb x y hxy i]
    · intro a b ha x y hxy i
      rw [Tsumugi.mul_assoc, Tsumugi.mul_assoc, ha x y hxy i]
    · intro p
      obtain ⟨k, hk⟩ := ih (C A B p) (N B p) (d * t A B p) (reduce_lift A B d p h)
      exact ⟨k+2, step A B d p h _ hk⟩

end DirectFinite

/-- Scaled cancellation for square matrices, including nonunits and
zero divisors. No additive cancellation hypothesis is needed. -/
theorem separates_of_mul_eq_scale_identity {A B : Matrix R n n} {d : R}
    (h : mul A B = scale d (identity R n)) :
    ∃ k, ∀ x y, A.act x = A.act y → Radical.pow d k • x = Radical.pow d k • y := by
  have he (x : Fin n → R) (i : Fin n) : A.act (B.act x) i = d * x i := by
    rw [← act_mul, h, act_scale, act_identity]
    rfl
  obtain ⟨k, hk⟩ := DirectFinite.induction_bound A B d he
  exact ⟨k, fun x y e => funext (hk x y e)⟩

/-- Matrix semirings over a commutative semiring are directly finite.
A right inverse of a square matrix is a left inverse. -/
theorem mul_eq_identity_comm {A B : Matrix R n n} (h : mul A B = identity R n) :
    mul B A = identity R n := by
  apply left_of_injective_right _ h
  obtain ⟨k, hk⟩ := separates_of_mul_eq_scale_identity (d := 1) (h.trans (one_scale _).symm)
  have e : Radical.pow (1 : R) k = 1 := by
    clear hk
    induction k with
    | zero => rfl
    | succ k ih => rw [Radical.pow_succ, one_mul]; exact ih
  intro x y hxy
  have h' := hk x y hxy
  rwa [e, one_smul, one_smul] at h'

theorem surjective_iff_invertible (A : Matrix R n n) :
    Function.Surjective A.act ↔ ∃ B, IsInverse A B := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := (surjective_iff_right_inverse A).mp h
    exact ⟨B, hB, mul_eq_identity_comm hB⟩
  · rintro ⟨B, hB⟩
    exact (surjective_iff_right_inverse A).mpr ⟨B, hB.1⟩

theorem injective_of_surjective {A : Matrix R n n} (h : Function.Surjective A.act) :
    Function.Injective A.act := by
  obtain ⟨_, hB⟩ := A.surjective_iff_invertible.mp h
  exact injective_of_left_inverse hB.2

end Tsumugi.Matrix
