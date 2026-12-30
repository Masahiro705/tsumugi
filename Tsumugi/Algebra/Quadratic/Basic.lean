import Tsumugi.RCLike.Scalar

/-!
# The free quadratic algebra with a specified generator

The coefficients are indices, so two presentations do not compete for
multiplication instances. The relation is u² = t u − n. All signs are in
the additive group. No numeral for two, division or zero test is used.
-/

namespace Tsumugi
open RCLike
universe u v

-- Lean's generated mk.injEq uses propext. Supply the two directions
-- and the iff form below, keeping the whole module axiom-free.
set_option genInjectivity false in
structure Quadratic {R : Type u} (t n : R) where
  const : R
  coeff : R

namespace Quadratic
variable {R : Type u} {t n : R}

theorem ext {x y : Quadratic t n} (a : x.const = y.const) (b : x.coeff = y.coeff) :
    x = y := by cases x; cases y; cases a; cases b; rfl

theorem mk.inj {a b c d : R} (h : (⟨a,b⟩ : Quadratic t n) = ⟨c,d⟩) :
    a = c ∧ b = d := ⟨congrArg const h, congrArg coeff h⟩

theorem mk.inj_iff {a b c d : R} :
    (⟨a,b⟩ : Quadratic t n) = ⟨c,d⟩ ↔ a = c ∧ b = d :=
  ⟨mk.inj, fun h => ext h.1 h.2⟩

instance [DecidableEq R] : DecidableEq (Quadratic t n) := fun x y =>
  if a : x.const = y.const then
    if b : x.coeff = y.coeff then isTrue (ext a b)
    else isFalse (fun e => b (congrArg coeff e))
  else isFalse (fun e => a (congrArg const e))

def ofScalar [Zero R] (a : R) : Quadratic t n := ⟨a, 0⟩
def gen [Zero R] [One R] : Quadratic t n := ⟨0, 1⟩

instance [Zero R] : Zero (Quadratic t n) := ⟨ofScalar 0⟩
instance [Zero R] [One R] : One (Quadratic t n) := ⟨ofScalar 1⟩
instance [Neg R] : Neg (Quadratic t n) := ⟨fun x => ⟨-x.const, -x.coeff⟩⟩
instance [Add R] : Add (Quadratic t n) :=
  ⟨fun x y => ⟨x.const+y.const, x.coeff+y.coeff⟩⟩

theorem scalar_injective [Zero R] : Function.Injective (ofScalar (t := t) (n := n)) :=
  fun _ _ e => congrArg const e

variable [CommRing R]

instance : Mul (Quadratic t n) :=
  ⟨fun x y => ⟨x.const*y.const + -(n*(x.coeff*y.coeff)),
    x.const*y.coeff + x.coeff*y.const + t*(x.coeff*y.coeff)⟩⟩

theorem const_mul (x y : Quadratic t n) :
    (x*y).const = x.const*y.const + -(n*(x.coeff*y.coeff)) := rfl

theorem coeff_mul (x y : Quadratic t n) :
    (x*y).coeff = x.const*y.coeff + x.coeff*y.const + t*(x.coeff*y.coeff) := rfl

private theorem prod_comm (x y : Quadratic t n) : x*y = y*x := by
  apply ext
  · rw [const_mul, const_mul, mul_comm x.const, mul_comm x.coeff]
  · rw [coeff_mul, coeff_mul, mul_comm x.const, mul_comm x.coeff y.const,
      mul_comm x.coeff y.coeff, add_comm (y.coeff*x.const)]

private theorem prod_assoc (x y z : Quadratic t n) : x*y*z = x*(y*z) := by
  apply ext
  · conv =>
      congr <;> simp only [const_mul, coeff_mul, add_mul, mul_add, neg_mul, mul_neg,
        neg_add, mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm]
  · conv =>
      congr <;> simp only [const_mul, coeff_mul, add_mul, mul_add, neg_mul, mul_neg,
        mul_assoc, mul_left_comm, mul_comm, add_assoc, add_left_comm, add_comm]

private theorem prod_add (x y z : Quadratic t n) : x*(y+z) = x*y + x*z := by
  apply ext
  · change x.const*(y.const+z.const) + -(n*(x.coeff*(y.coeff+z.coeff))) =
      (x*y).const + (x*z).const
    rw [const_mul, const_mul, mul_add, mul_add, mul_add, neg_add, add_add_add_comm]
  · change x.const*(y.coeff+z.coeff) + x.coeff*(y.const+z.const) +
      t*(x.coeff*(y.coeff+z.coeff)) = (x*y).coeff + (x*z).coeff
    rw [coeff_mul, coeff_mul, mul_add, mul_add, mul_add, mul_add,
      add_add_add_comm (x.const*y.coeff), add_add_add_comm (_+_)]

theorem scalar_mul (a : R) (x : Quadratic t n) :
    ofScalar a * x = ⟨a*x.const, a*x.coeff⟩ := by
  apply ext
  · change a*x.const + -(n*(0*x.coeff)) = a*x.const
    rw [zero_mul, mul_zero, neg_zero, add_zero]
  · change a*x.coeff + 0*x.const + t*(0*x.coeff) = a*x.coeff
    rw [zero_mul, zero_mul, mul_zero, add_zero, add_zero]

private theorem one_prod (x : Quadratic t n) : 1*x = x := by
  rw [show (1 : Quadratic t n) = ofScalar 1 from rfl, scalar_mul, one_mul, one_mul]

private theorem zero_prod (x : Quadratic t n) : 0*x = 0 := by
  rw [show (0 : Quadratic t n) = ofScalar 0 from rfl, scalar_mul, zero_mul, zero_mul]
  rfl

instance instCommRing : CommRing (Quadratic t n) where
  add_assoc x y z := ext (add_assoc x.const y.const z.const) (add_assoc x.coeff y.coeff z.coeff)
  add_comm x y := ext (add_comm x.const y.const) (add_comm x.coeff y.coeff)
  zero_add x := ext (zero_add x.const) (zero_add x.coeff)
  neg_add_cancel x := ext (neg_add_cancel x.const) (neg_add_cancel x.coeff)
  mul_assoc := prod_assoc
  one_mul := one_prod
  mul_one x := (prod_comm x 1).trans (one_prod x)
  mul_add := prod_add
  add_mul x y z := by rw [prod_comm, prod_add, prod_comm z x, prod_comm z y]
  zero_mul := zero_prod
  mul_zero x := (prod_comm x 0).trans (zero_prod x)
  mul_comm := prod_comm

def scalar (t n : R) : ScalarMap R (Quadratic t n) where
  toFun := ofScalar
  map_add _ _ := ext rfl (zero_add 0).symm
  map_mul a b := by rw [scalar_mul]; exact ext rfl (mul_zero a).symm
  map_one := rfl

theorem decompose (x : Quadratic t n) :
    scalar t n x.const + scalar t n x.coeff * gen = x := by
  change ofScalar _ + ofScalar _ * gen = x
  rw [scalar_mul]
  exact ext ((congrArg (x.const + ·) (mul_zero x.coeff)).trans (add_zero _))
    ((zero_add _).trans (mul_one _))

def conj (x : Quadratic t n) : Quadratic t n := ⟨x.const + x.coeff*t, -x.coeff⟩
def trace (x : Quadratic t n) : R := x.const + x.const + x.coeff*t
def norm (x : Quadratic t n) : R :=
  x.const*x.const + t*(x.const*x.coeff) + n*(x.coeff*x.coeff)

theorem conj_conj (x : Quadratic t n) : x.conj.conj = x := by
  refine ext ?_ (neg_neg _)
  change x.const + x.coeff*t + -x.coeff*t = x.const
  rw [neg_mul, add_assoc, add_neg_cancel, add_zero]

theorem add_conj (x : Quadratic t n) : x + x.conj = scalar t n x.trace :=
  ext (add_assoc _ _ _).symm (add_neg_cancel _)

theorem mul_conj (x : Quadratic t n) : x*x.conj = scalar t n x.norm := by
  apply ext
  · change x.const*(x.const+x.coeff*t) + -(n*(x.coeff * -x.coeff)) = x.norm
    rw [norm, mul_add, mul_neg, mul_neg, neg_neg, ← mul_assoc, mul_comm _ t]
  · change x.const * -x.coeff + x.coeff*(x.const+x.coeff*t) +
      t*(x.coeff * -x.coeff) = 0
    rw [mul_neg, mul_add, mul_comm x.coeff x.const, neg_add_cancel_left,
      ← mul_assoc, mul_comm _ t, mul_neg, mul_neg, add_neg_cancel]

theorem characteristic (x : Quadratic t n) :
    x*x = scalar t n x.trace * x + -scalar t n x.norm := by
  rw [← add_conj, ← mul_conj, add_mul, mul_comm x.conj, add_assoc,
    add_neg_cancel, add_zero]

theorem trace_gen : (gen : Quadratic t n).trace = t := by
  change 0 + 0 + 1*t = t
  rw [zero_add, zero_add, one_mul]

theorem norm_gen : (gen : Quadratic t n).norm = n := by
  change 0*0 + t*(0*1) + n*(1*1) = n
  rw [zero_mul, zero_mul, mul_zero, one_mul, mul_one, zero_add, zero_add]

theorem gen_sq : (gen : Quadratic t n)*gen = scalar t n t * gen + -scalar t n n := by
  rw [characteristic, trace_gen, norm_gen]

end Quadratic
end Tsumugi
