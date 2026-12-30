import Tsumugi.Algebra.Quadratic.Basis

/-! Discriminants, including inseparable and nonreduced cases. -/

namespace Tsumugi.Quadratic
universe u
variable {R : Type u} [CommRing R] {t n : R}

def discriminant (t n : R) : R := t*t + -((n+n)+(n+n))

private theorem square_diff (x y : R) :
    (x + -y)*(x + -y) = discriminant (x+y) (x*y) := by
  have k (a b : R) : (a+b)*(a+b) = (a*a+b*b)+(a*b+a*b) := by
    rw [add_mul, mul_add, mul_add, mul_comm b a, add_comm (a*b) (b*b), add_add_add_comm]
  rw [discriminant, k, k, neg_mul, mul_neg, neg_neg, mul_neg,
    ← neg_add, neg_add (x*y+x*y) (x*y+x*y), add_assoc (x*x+y*y), ← add_assoc (x*y+x*y),
    add_neg_cancel, zero_add]

theorem diff_sq (x : Quadratic t n) :
    (x + -x.conj)*(x + -x.conj) = scalar t n (discriminant x.trace x.norm) := by
  rw [square_diff, add_conj, mul_conj]
  unfold discriminant
  rw [(scalar t n).map_add, (scalar t n).map_mul, (scalar t n).map_neg,
    (scalar t n).map_add, (scalar t n).map_add]

theorem diff_scalar (x : Quadratic t n) :
    x + -x.conj = scalar t n x.coeff * (gen + -gen.conj) := by
  change _ = ofScalar x.coeff * (gen + -gen.conj)
  rw [scalar_mul]
  apply ext
  · change x.const + -(x.const+x.coeff*t) = x.coeff*(0 + -(0+1*t))
    rw [neg_add, ← add_assoc, add_neg_cancel, zero_add, one_mul, zero_add, zero_add, mul_neg]
  · change x.coeff + - -x.coeff = x.coeff*(1 + - -1)
    rw [neg_neg, neg_neg, mul_add, mul_one]

/-- The determinant of the triangular change is the second coefficient.
No invertibility hypothesis is needed for the scaling identity. -/
theorem discriminant_change (x : Quadratic t n) :
    discriminant x.trace x.norm = (x.coeff*x.coeff)*discriminant t n := by
  apply scalar_injective (t := t) (n := n)
  change scalar t n _ = scalar t n _
  rw [← diff_sq, diff_scalar, mul_mul_mul_comm, diff_sq, trace_gen, norm_gen,
    ← (scalar t n).map_mul, ← (scalar t n).map_mul]

theorem trace_char_two (h : (1 : R)+1 = 0) (x : Quadratic t n) :
    x.trace = x.coeff*t := by
  have e := congrArg (fun a => a*x.const) h
  change (1+1)*x.const = 0*x.const at e
  rw [add_mul, one_mul, zero_mul] at e
  rw [trace, e, zero_add]

/-- Identity of conjugation needs both conditions, even over rings
with nilpotents. The discriminant alone does not suffice. -/
theorem conj_identity_iff :
    (∀ x : Quadratic t n, x.conj = x) ↔ (1 : R)+1 = 0 ∧ t = 0 := by
  constructor
  · intro h
    have a : 0 + 1*t = 0 := congrArg const (h gen)
    have b : -(1 : R) = 1 := congrArg coeff (h gen)
    rw [zero_add, one_mul] at a
    exact ⟨(congrArg ((1 : R) + ·) b.symm).trans (add_neg_cancel 1), a⟩
  · rintro ⟨h,rfl⟩ x
    refine ext ?_ (neg_eq_of_add_eq_zero ?_)
    · change x.const + x.coeff*0 = x.const
      rw [mul_zero, add_zero]
    · change x.coeff+x.coeff = 0
      rw [← one_mul x.coeff, ← add_mul, h, zero_mul]

end Tsumugi.Quadratic
