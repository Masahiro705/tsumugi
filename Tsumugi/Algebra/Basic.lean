import Tsumugi.Data.PartialMap

/-!
# Algebra with a domain for reciprocals

Operations come with their laws. A field gives an inverse only after a
nonzero proof. Neither decidable equality nor unrestricted division
is part of the structure.
-/

namespace Tsumugi

universe u v

class AddCommMonoid (A : Type u) extends Zero A, Add A where
  add_assoc (a b c : A) : a + b + c = a + (b + c)
  add_comm (a b : A) : a + b = b + a
  zero_add (a : A) : 0 + a = a

class AddCommGroup (A : Type u) extends AddCommMonoid A, Neg A where
  neg_add_cancel (a : A) : -a + a = 0

class Semiring (R : Type u) extends AddCommMonoid R, One R, Mul R where
  mul_assoc (a b c : R) : a * b * c = a * (b * c)
  one_mul (a : R) : 1 * a = a
  mul_one (a : R) : a * 1 = a
  mul_add (a b c : R) : a * (b + c) = a * b + a * c
  add_mul (a b c : R) : (a + b) * c = a * c + b * c
  zero_mul (a : R) : 0 * a = 0
  mul_zero (a : R) : a * 0 = 0

class CommSemiring (R : Type u) extends Semiring R where
  mul_comm (a b : R) : a * b = b * a

class CommRing (R : Type u) extends CommSemiring R, AddCommGroup R

class Field (K : Type u) extends CommRing K where
  zero_ne_one : (0 : K) ≠ 1
  inv (a : K) : a ≠ 0 → K
  mul_inv_cancel (a : K) (h : a ≠ 0) : a * inv a h = 1

export AddCommMonoid (add_assoc add_comm zero_add)
export AddCommGroup (neg_add_cancel)
export Semiring (mul_assoc one_mul mul_one mul_add add_mul zero_mul mul_zero)
export CommSemiring (mul_comm)
export Field (zero_ne_one mul_inv_cancel)

section Addition
variable {A : Type u} [AddCommMonoid A]

theorem add_zero (a : A) : a + 0 = a := (add_comm a 0).trans (zero_add a)

theorem add_left_comm (a b c : A) : a + (b + c) = b + (a + c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem add_add_add_comm (a b c d : A) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [add_assoc, add_left_comm b, ← add_assoc]

end Addition

section Negation
variable {A : Type u} [AddCommGroup A]

theorem add_neg_cancel (a : A) : a + -a = 0 := (add_comm _ _).trans (neg_add_cancel a)

theorem neg_add_cancel_left (a b : A) : -a + (a + b) = b := by
  rw [← add_assoc, neg_add_cancel, zero_add]

theorem add_left_cancel {a b c : A} (h : a + b = a + c) : b = c :=
  (neg_add_cancel_left a b).symm.trans
    ((congrArg (fun x => -a + x) h).trans (neg_add_cancel_left a c))

theorem add_right_cancel {a b c : A} (h : b + a = c + a) : b = c :=
  add_left_cancel ((add_comm a b).trans (h.trans (add_comm c a)))

theorem neg_eq_of_add_eq_zero {a b : A} (h : a + b = 0) : -a = b :=
  add_left_cancel ((add_neg_cancel a).trans h.symm)

theorem neg_neg (a : A) : - -a = a := neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_zero : -(0 : A) = 0 := neg_eq_of_add_eq_zero (zero_add 0)

theorem neg_add (a b : A) : -(a+b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  rw [add_add_add_comm, add_neg_cancel, add_neg_cancel, zero_add]

theorem add_neg_eq_zero_iff (a b : A) : a + -b = 0 ↔ a = b :=
  ⟨fun h => add_right_cancel (h.trans (add_neg_cancel b).symm), fun h => h ▸ add_neg_cancel b⟩

end Negation

section Products
variable {R : Type u} [CommSemiring R]

theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem mul_mul_mul_comm (a b c d : R) : (a*b)*(c*d) = (a*c)*(b*d) := by
  rw [mul_assoc, mul_left_comm b, ← mul_assoc]

end Products

section Signs
variable {R : Type u} [CommRing R]

theorem neg_mul (a b : R) : -a * b = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← add_mul, add_neg_cancel, zero_mul]

theorem mul_neg (a b : R) : a * -b = -(a * b) := by
  rw [mul_comm, neg_mul, mul_comm b]

end Signs

section Division
variable {K : Type u} [Field K]

theorem one_ne_zero : (1 : K) ≠ 0 := fun e => zero_ne_one e.symm

theorem inv_mul_cancel (a : K) (h : a ≠ 0) : Field.inv a h * a = 1 :=
  (mul_comm _ _).trans (mul_inv_cancel _ _)

theorem mul_left_cancel₀ {a b c : K} (ha : a ≠ 0) (h : a*b = a*c) : b = c := by
  have e := congrArg (fun x => Field.inv a ha * x) h
  change Field.inv a ha * (a*b) = Field.inv a ha * (a*c) at e
  rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, one_mul] at e

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 :=
  fun h => hb (mul_left_cancel₀ ha (h.trans (mul_zero _).symm))

def quotient (a b : K) (h : b ≠ 0) : K := a * Field.inv b h

theorem quotient_mul (a b : K) (h : b ≠ 0) : quotient a b h * b = a := by
  rw [quotient, mul_assoc, inv_mul_cancel, mul_one]

theorem quotient_eq_iff (a b : K) (h : b ≠ 0) (q : K) :
    quotient a b h = q ↔ b * q = a := by
  have e := (mul_comm b _).trans (quotient_mul a b h)
  exact ⟨fun hq => hq ▸ e, fun hq => mul_left_cancel₀ h (e.trans hq.symm)⟩

def fieldDiv : PartialMap (K × K) K where
  Defined p := p.2 ≠ 0
  eval p h := quotient p.1 p.2 h

theorem fieldDiv_graph (a b q : K) : fieldDiv.Graph (a,b) q ↔ b ≠ 0 ∧ b*q = a :=
  ⟨fun ⟨h,e⟩ => ⟨h, (quotient_eq_iff a b h q).mp e⟩,
   fun ⟨h,e⟩ => ⟨h, (quotient_eq_iff a b h q).mpr e⟩⟩

local instance (p : K × K) [Decidable (p.2 ≠ 0)] : Decidable (fieldDiv.Defined p) :=
  inferInstanceAs (Decidable (p.2 ≠ 0))

def fieldDiv? (a b : K) [Decidable (b ≠ 0)] : Option K := fieldDiv.value? (a,b)

theorem fieldDiv?_eq_some_iff (a b q : K) [Decidable (b ≠ 0)] :
    fieldDiv? a b = some q ↔ b ≠ 0 ∧ b*q = a :=
  (fieldDiv.value?_eq_some_iff (a,b) q).trans (fieldDiv_graph a b q)

theorem fieldDiv?_eq_none_iff (a b : K) [Decidable (b = 0)] :
    fieldDiv? a b = none ↔ b = 0 :=
  (fieldDiv.value?_eq_none_iff (a,b)).trans
    ⟨fun h => Decidable.not_not.mp h, fun e h => h e⟩

end Division
end Tsumugi
