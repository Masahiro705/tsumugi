import Tsumugi.Algebra.Basic

/-!
# Scalar actions

Left semimodules already suffice for many identities. A vector space
uses the same operations with the field laws and an additive commutative group.
-/

namespace Tsumugi

universe u v w

class Module (R : Type u) (V : Type v) [Semiring R] [AddCommMonoid V]
    extends SMul R V where
  one_smul (x : V) : (1 : R) • x = x
  mul_smul (a b : R) (x : V) : (a*b) • x = a • (b • x)
  smul_add (a : R) (x y : V) : a • (x+y) = a • x + a • y
  add_smul (a b : R) (x : V) : (a+b) • x = a • x + b • x
  zero_smul (x : V) : (0 : R) • x = 0
  smul_zero (a : R) : a • (0 : V) = 0

export Module (one_smul mul_smul smul_add add_smul zero_smul smul_zero)

/-- Scalar multiplication by -1 recovers additive inverses. Use this
locally when a theorem only mentions the underlying monoid. A global
instance would ask typeclass search to guess a scalar ring from V. -/
@[instance_reducible] def Module.addCommGroupOfRing (R : Type u) [CommRing R] (V : Type v)
    [AddCommMonoid V] [Module R V] : AddCommGroup V where
  neg x := (-1 : R) • x
  neg_add_cancel x := by
    change (-1 : R) • x + x = 0
    calc
      _ = (-1 : R) • x + (1 : R) • x := by rw [one_smul]
      _ = 0 := by rw [← add_smul, neg_add_cancel, zero_smul]

abbrev VectorSpace (K : Type u) (V : Type v) [CommRing K] [IsField K] [AddCommGroup V] :=
  Module K V

instance selfModule (R : Type u) [Semiring R] : Module R R where
  smul := (· * ·)
  one_smul := one_mul
  mul_smul := mul_assoc
  smul_add := mul_add
  add_smul := add_mul
  zero_smul := zero_mul
  smul_zero := mul_zero

theorem smul_eq_mul {R : Type u} [Semiring R] (a b : R) : a • b = a * b := rfl

section
variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

theorem neg_smul (a : R) (x : V) : -a • x = -(a • x) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← add_smul, add_neg_cancel, zero_smul]

theorem smul_neg {R : Type u} [Semiring R] [Module R V] (a : R) (x : V) : a • -x = -(a • x) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← smul_add, add_neg_cancel, smul_zero]

theorem neg_one_smul (R : Type u) [CommRing R] [Module R V] (x : V) :
    (-1 : R) • x = -x := by
  rw [neg_smul, one_smul]

end

section
variable {K : Type u} {V : Type v} [Field K] [AddCommMonoid V] [Module K V]

theorem inv_smul_smul (a : K) (h : a ≠ 0) (x : V) :
    Field.inv a h • (a • x) = x := by
  rw [← mul_smul, inv_mul_cancel, one_smul]

end

section
variable {K : Type u} {V : Type v} [CommRing K] [IsField K] [AddCommMonoid V] [Module K V]

theorem smul_left_cancel {a : K} (ha : a ≠ 0) {x y : V} (h : a • x = a • y) : x = y := by
  obtain ⟨r, hr⟩ := IsField.exists_inv a ha
  have e : r • (a • x) = r • (a • y) := congrArg (fun z => r • z) h
  rwa [← mul_smul, ← mul_smul, mul_comm r a, hr, one_smul, one_smul] at e

end

/-! Pointwise structure. No hypothesis on the index type, even for the empty space. -/

instance functionAddCommMonoid (ι : Type w) (V : Type v) [AddCommMonoid V] :
    AddCommMonoid (ι → V) where
  zero := fun _ => 0
  add x y i := x i + y i
  add_assoc x y z := funext fun i => add_assoc (x i) (y i) (z i)
  add_comm x y := funext fun i => add_comm (x i) (y i)
  zero_add x := funext fun i => zero_add (x i)

instance functionAddCommGroup (ι : Type w) (V : Type v) [AddCommGroup V] :
    AddCommGroup (ι → V) where
  neg x i := -x i
  neg_add_cancel x := funext fun i => neg_add_cancel (x i)

instance functionModule (ι : Type w) (R : Type u) (V : Type v)
    [Semiring R] [AddCommMonoid V] [Module R V] : Module R (ι → V) where
  smul a x i := a • x i
  one_smul x := funext fun i => one_smul (R := R) (x i)
  mul_smul a b x := funext fun i => mul_smul a b (x i)
  smul_add a x y := funext fun i => smul_add a (x i) (y i)
  add_smul a b x := funext fun i => add_smul a b (x i)
  zero_smul x := funext fun i => zero_smul (R := R) (x i)
  smul_zero a := funext fun _ => smul_zero (V := V) a

end Tsumugi
