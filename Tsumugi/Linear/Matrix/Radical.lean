import Tsumugi.Algebra.FiniteSum

/-!
# Finite sums in the radical of a semiring ideal

The argument uses only addition and multiplication. In particular it
does not pass to prime ideals or choose a nonzero summand.
-/

namespace Tsumugi.Matrix.Radical

universe u
variable {R : Type u}

section Powers
variable [Semiring R]

def pow (a : R) : Nat → R
  | 0 => 1
  | k+1 => a * pow a k

theorem pow_zero (a : R) : pow a 0 = 1 := rfl

theorem pow_succ (a : R) (n : Nat) : pow a (n+1) = a * pow a n := rfl

theorem pow_add (a : R) (m n : Nat) : pow a (m+n) = pow a m * pow a n := by
  induction m with
  | zero => rw [Nat.zero_add, pow_zero, one_mul]
  | succ m ih => rw [Nat.succ_add, pow_succ, ih, pow_succ, Tsumugi.mul_assoc]

end Powers

variable [CommSemiring R]

theorem mul_pow (a b : R) (n : Nat) : pow (a*b) n = pow a n * pow b n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, pow_zero, one_mul]
  | succ n ih => rw [pow_succ, ih, pow_succ, pow_succ, mul_mul_mul_comm]

variable (P : R → Prop) (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (mul : ∀ a b, P a → P (b*a))

include add mul in
/-- The extra factor z lets the two inductions absorb a factor of a or b
at each step. This is the binomial argument without binomial coefficients. -/
private theorem sum_pow (a b : R) (m n : Nat) (z : R)
    (ha : P (pow a m * z)) (hb : P (pow b n * z)) :
    P (pow (a+b) (m+n) * z) := by
  induction m generalizing n z with
  | zero =>
    rw [pow_zero, one_mul] at ha
    exact mul _ _ ha
  | succ m ih =>
    induction n generalizing z with
    | zero =>
      rw [pow_zero, one_mul] at hb
      exact mul _ _ hb
    | succ n jh =>
      rw [Nat.succ_add, pow_succ, Tsumugi.mul_assoc, Tsumugi.add_mul,
        mul_left_comm a, mul_left_comm b]
      apply add
      · apply ih
        · rwa [pow_succ, Tsumugi.mul_assoc, mul_left_comm] at ha
        · rw [mul_left_comm]
          exact mul _ _ hb
      · rw [Nat.add_succ, ← Nat.succ_add]
        apply jh
        · rw [mul_left_comm]
          exact mul _ _ ha
        · rwa [pow_succ, Tsumugi.mul_assoc, mul_left_comm] at hb

include zero add mul in
theorem fsum_pow {n : Nat} (f : Fin n → R) (hf : ∀ i, ∃ e, P (pow (f i) e)) :
    ∃ e, P (pow (fsum f) e) := by
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    rw [fsum_empty, pow_succ, Tsumugi.zero_mul]
    exact zero
  | succ n ih =>
    obtain ⟨k, hk⟩ := hf 0
    obtain ⟨l, hl⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    refine ⟨k+l, ?_⟩
    rw [fsum_succ, ← mul_one (pow _ _)]
    exact sum_pow P add mul _ _ _ _ _ (by rwa [mul_one]) (by rwa [mul_one])

include zero add mul in
/-- If d is a finite sum, it suffices to test the products of d with
the individual summands. Their sum is d squared. -/
theorem of_fsum {n : Nat} (d : R) (f : Fin n → R) (h : fsum f = d)
    (hf : ∀ i, ∃ e, P (pow (d * f i) e)) : ∃ e, P (pow d e) := by
  obtain ⟨e, he⟩ := fsum_pow P zero add mul (fun i => d * f i) hf
  rw [← mul_fsum, h, mul_pow, ← pow_add] at he
  exact ⟨_, he⟩

end Tsumugi.Matrix.Radical
