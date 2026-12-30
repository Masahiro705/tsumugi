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

/-- The scalar unit and zero differ. No assumption about division. -/
class NontrivialSemiring (K : Type u) [Semiring K] : Prop where
  zero_ne_one : (0 : K) ≠ 1

/-- A law on a given ring. A proof can use an inverse locally without
constructing a global operation. -/
class IsField (K : Type u) [CommRing K] : Prop extends NontrivialSemiring K where
  exists_inv (a : K) : a ≠ 0 → ∃ b, a * b = 1

/-- A disjunction in Prop. It cannot be used as an algorithmic branch
returning arbitrary data. -/
class ZeroCases (K : Type u) [Zero K] : Prop where
  cases_zero (a : K) : a = 0 ∨ a ≠ 0

instance zeroCasesOfDecidableEq (K : Type u) [Zero K] [DecidableEq K] : ZeroCases K :=
  ⟨fun a => Decidable.em (a = 0)⟩

/-- Stability at zero suffices for some proofs by contradiction. -/
class StableZero (K : Type u) [Zero K] : Prop where
  eq_zero {a : K} : ¬¬ a = 0 → a = 0

instance stableZeroOfCases (K : Type u) [Zero K] [ZeroCases K] : StableZero K :=
  ⟨fun {a} h => (ZeroCases.cases_zero a).elim id fun hn => False.elim (h hn)⟩

theorem ZeroCases.finite {K : Type u} [Zero K] [ZeroCases K] {n : Nat} (x : Fin n → K) :
    (∀ i, x i = 0) ∨ ∃ i, x i ≠ 0 := by
  induction n with
  | zero => exact .inl (fun i => Fin.elim0 i)
  | succ n ih =>
    rcases ZeroCases.cases_zero (x 0) with h | h
    · rcases ih (fun i => x i.succ) with t | ⟨i, hi⟩
      · exact .inl (Fin.forall_fin_succ.mpr ⟨h, t⟩)
      · exact .inr ⟨i.succ, hi⟩
    · exact .inr ⟨0, h⟩

/-- Data for division on the nonzero domain. Equality tests remain
a separate input even when a reciprocal operation is available. -/
class Field (K : Type u) extends CommRing K where
  zero_ne_one : (0 : K) ≠ 1
  inv (a : K) : a ≠ 0 → K
  mul_inv_cancel (a : K) (h : a ≠ 0) : a * inv a h = 1

export AddCommMonoid (add_assoc add_comm zero_add)
export AddCommGroup (neg_add_cancel)
export Semiring (mul_assoc one_mul mul_one mul_add add_mul zero_mul mul_zero)
export CommSemiring (mul_comm)
export NontrivialSemiring (zero_ne_one)
export Field (mul_inv_cancel)

instance Field.isField (K : Type u) [Field K] : IsField K where
  zero_ne_one := Field.zero_ne_one
  exists_inv a h := ⟨Field.inv a h, mul_inv_cancel a h⟩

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

theorem one_ne_zero {K : Type u} [Semiring K] [NontrivialSemiring K] :
    (1 : K) ≠ 0 := fun e => zero_ne_one e.symm

section Laws
variable {K : Type u} [CommRing K] [IsField K]

theorem mul_left_cancel₀ {a b c : K} (ha : a ≠ 0) (h : a*b = a*c) : b = c := by
  obtain ⟨r, hr⟩ := IsField.exists_inv a ha
  have e : r * (a*b) = r * (a*c) := congrArg (fun x => r*x) h
  rwa [← mul_assoc, ← mul_assoc, mul_comm r a, hr, one_mul, one_mul] at e

theorem mul_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 :=
  fun h => hb (mul_left_cancel₀ ha (h.trans (mul_zero _).symm))

theorem IsField.uniqueQuotient (a b : K) (hb : b ≠ 0) :
    HasUnique (fun q => b * q = a) := by
  refine ⟨?_, fun {_ _} h k => mul_left_cancel₀ hb (h.trans k.symm)⟩
  obtain ⟨r, hr⟩ := IsField.exists_inv b hb
  exact ⟨r * a, by rw [← mul_assoc, hr, one_mul]⟩

theorem IsField.uniqueInverse (a : K) (ha : a ≠ 0) :
    HasUnique (fun b => a * b = 1) :=
  IsField.uniqueQuotient 1 a ha

end Laws

/-- An explicit unique selector upgrades the very same ring. This is
deliberately not an instance. No new equality test is introduced. -/
@[instance_reducible] def IsField.toField (K : Type u) [CommRing K] [IsField K] (uc : UniqueChoice.{u}) :
    Field K where
  toCommRing := inferInstance
  zero_ne_one := NontrivialSemiring.zero_ne_one
  inv a h := uc.choose (IsField.uniqueInverse a h)
  mul_inv_cancel a h := uc.choose_spec (IsField.uniqueInverse a h)

section Division
variable {K : Type u} [Field K]

theorem inv_mul_cancel (a : K) (h : a ≠ 0) : Field.inv a h * a = 1 :=
  (mul_comm _ _).trans (mul_inv_cancel _ _)

/-- A given reciprocal agrees pointwise with the unique-description construction. -/
theorem Field.inv_agrees (uc : UniqueChoice.{u}) (a : K) (h : a ≠ 0) :
    @Field.inv K (IsField.toField K uc) a h = Field.inv a h :=
  uc.choose_eq (IsField.uniqueInverse a h) (mul_inv_cancel a h)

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
