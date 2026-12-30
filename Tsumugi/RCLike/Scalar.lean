import Tsumugi.RCLike.Star
import Tsumugi.Algebra.Module

/-!
# Restricting scalars and measuring without coordinates

The scalar map need not be injective. Its action is local, so the same
ring can be studied over different bases. The two graphs do not ask for a
basis, a total square root, or a choice of imaginary unit.
-/

namespace Tsumugi.RCLike

universe u v w

/-- A unital ring map. Preservation of zero and negatives follows from addition. -/
structure ScalarMap (R : Type u) (K : Type v) [CommRing R] [CommRing K] where
  toFun : R → K
  map_add (a b : R) : toFun (a+b) = toFun a + toFun b
  map_mul (a b : R) : toFun (a*b) = toFun a * toFun b
  map_one : toFun 1 = 1

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K]

namespace ScalarMap

instance : CoeFun (ScalarMap R K) (fun _ => R → K) := ⟨toFun⟩

def identity (R : Type u) [CommRing R] : ScalarMap R R where
  toFun a := a
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_one := rfl

variable (s : ScalarMap R K)

theorem map_zero : s 0 = 0 := by
  apply add_left_cancel (a := s 0)
  rw [← s.map_add, add_zero, add_zero]

theorem map_neg (a : R) : s (-a) = -s a := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← s.map_add, add_neg_cancel, s.map_zero]

@[instance_reducible] def restrict (V : Type w)
    [AddCommMonoid V] [Module K V] : Module R V where
  smul a x := s a • x
  one_smul x := by
    change s 1 • x = x
    rw [s.map_one, one_smul]
  mul_smul a b x := by
    change s (a*b) • x = s a • s b • x
    rw [s.map_mul, mul_smul]
  smul_add a x y := smul_add (s a) x y
  add_smul a b x := by
    change s (a+b) • x = s a • x + s b • x
    rw [s.map_add, add_smul]
  zero_smul x := by
    change s 0 • x = 0
    rw [s.map_zero, zero_smul]
  smul_zero a := smul_zero (s a)

@[instance_reducible] def module : Module R K := s.restrict K

end ScalarMap

/-- Doubling is cancellable. This needs neither halves nor an inverse operation. -/
def CancelDouble (R : Type u) [Add R] : Prop := ∀ ⦃a b : R⦄, a + a = b + b → a = b

theorem cancelDouble_iff {A : Type u} [AddCommGroup A] :
    CancelDouble A ↔ ∀ a : A, a+a = 0 → a = 0 := by
  constructor
  · exact fun two a e => two (e.trans (add_zero _).symm)
  · intro hz a b e
    apply (add_neg_eq_zero_iff a b).mp
    apply hz
    rw [add_add_add_comm, ← neg_add, e, add_neg_cancel]

theorem cancelDouble_of_isField [IsField R] (h : (1 : R) + 1 ≠ 0) : CancelDouble R := by
  intro a b e
  apply mul_left_cancel₀ h
  rw [add_mul, add_mul, one_mul, one_mul, e]

/-- Coordinate-free graph of the real part. In characteristic two this
equation alone need not determine a value. -/
def IsRe (s : ScalarMap R K) (c : Conjugation K) (x : K) (a : R) : Prop :=
  s (a+a) = x + c x

/-- Graph for the squared length, expressed by the conjugation product. -/
def IsNormSq (s : ScalarMap R K) (c : Conjugation K) (x : K) (a : R) : Prop :=
  s a = x * c x

variable {s : ScalarMap R K} {c : Conjugation K} {x y : K} {a b : R}

theorem IsRe.unique (inj : Function.Injective s) (two : CancelDouble R)
    (h : IsRe s c x a) (k : IsRe s c x b) : a = b :=
  two (inj (h.trans k.symm))

theorem IsRe.add (h : IsRe s c x a) (k : IsRe s c y b) : IsRe s c (x+y) (a+b) := by
  unfold IsRe
  rw [add_add_add_comm a b, s.map_add, h, k, c.map_add, add_add_add_comm x]

theorem IsRe.scalar (h : IsRe s c x a) (fix : c (s b) = s b) :
    IsRe s c (s b * x) (b*a) := by
  unfold IsRe
  rw [← mul_add, s.map_mul, h, c.map_mul, fix, mul_add]

theorem IsNormSq.unique (inj : Function.Injective s)
    (h : IsNormSq s c x a) (k : IsNormSq s c x b) : a = b :=
  inj (h.trans k.symm)

theorem IsNormSq.mul (h : IsNormSq s c x a) (k : IsNormSq s c y b) :
    IsNormSq s c (x*y) (a*b) := by
  unfold IsNormSq
  rw [s.map_mul, h, k, c.map_mul, mul_mul_mul_comm]

theorem IsNormSq.conj (h : IsNormSq s c x a) : IsNormSq s c (c x) a := by
  unfold IsNormSq
  rw [c.involutive, mul_comm, h]

end Tsumugi.RCLike
