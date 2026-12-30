import Tsumugi.Algebra.Quadratic.Basic

/-! Evaluation, the universal property, and the canonical involution.
Uniqueness is pointwise, including for a noninjective coefficient map. -/

namespace Tsumugi.Quadratic
open RCLike
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] {t n : R}

def eval (s : ScalarMap R S) (r : S) (x : Quadratic t n) : S :=
  s x.const + s x.coeff * r

theorem eval_scalar (s : ScalarMap R S) (r : S) (a : R) :
    eval s r (scalar t n a) = s a := by
  change s a + s 0 * r = s a
  rw [s.map_zero, zero_mul, add_zero]

theorem eval_gen (s : ScalarMap R S) (r : S) :
    eval s r (gen : Quadratic t n) = r := by
  change s 0 + s 1 * r = r
  rw [s.map_zero, s.map_one, one_mul, zero_add]

theorem eval_add (s : ScalarMap R S) (r : S) (x y : Quadratic t n) :
    eval s r (x+y) = eval s r x + eval s r y := by
  change s (x.const+y.const) + s (x.coeff+y.coeff)*r = _
  rw [s.map_add, s.map_add, add_mul, add_add_add_comm, eval, eval]

theorem eval_mul (s : ScalarMap R S) {r : S} (h : r*r = s t*r + -s n)
    (x y : Quadratic t n) : eval s r (x*y) = eval s r x * eval s r y := by
  unfold eval
  rw [const_mul, coeff_mul, s.map_add, s.map_neg, s.map_add, s.map_add,
    s.map_mul, s.map_mul, s.map_mul, s.map_mul, s.map_mul, s.map_mul, s.map_mul,
    mul_add (s x.const + _), add_mul (s x.const) _ (s y.const),
    add_mul (s x.const) _ (s y.coeff*r), mul_mul_mul_comm (s x.coeff) r (s y.coeff) r, h]
  conv =>
    congr <;> simp only [add_mul, mul_add, mul_neg, neg_mul, mul_assoc, mul_left_comm,
      mul_comm, add_assoc, add_left_comm, add_comm]

def lift (s : ScalarMap R S) (r : S) (h : r*r = s t*r + -s n) :
    ScalarMap (Quadratic t n) S where
  toFun := eval s r
  map_add := eval_add s r
  map_mul := eval_mul s h
  map_one := (eval_scalar s r 1).trans s.map_one

theorem lift_scalar (s : ScalarMap R S) {r : S} (h : r*r = s t*r + -s n) (a : R) :
    lift s r h (scalar t n a) = s a := eval_scalar s r a

theorem lift_gen (s : ScalarMap R S) {r : S} (h : r*r = s t*r + -s n) :
    lift s r h gen = r := eval_gen s r

theorem image_root (f : ScalarMap (Quadratic t n) S) {s : ScalarMap R S}
    (hs : ∀ a, f (scalar t n a) = s a) : f gen * f gen = s t * f gen + -s n := by
  rw [← f.map_mul, gen_sq, f.map_add, f.map_mul, f.map_neg, hs, hs]

theorem lift_unique (f : ScalarMap (Quadratic t n) S) {s : ScalarMap R S}
    (hs : ∀ a, f (scalar t n a) = s a) {r : S} (hr : f gen = r)
    (x : Quadratic t n) : f x = eval s r x := by
  exact (congrArg f (decompose x).symm).trans (by
    rw [f.map_add, f.map_mul, hs, hs, hr, eval])

theorem exists_lift_iff (s : ScalarMap R S) (r : S) :
    (∃ f : ScalarMap (Quadratic t n) S, (∀ a, f (scalar t n a) = s a) ∧ f gen = r) ↔
      r*r = s t*r + -s n := by
  constructor
  · rintro ⟨f, hs, rfl⟩
    exact image_root f hs
  · intro h
    exact ⟨lift s r h, lift_scalar s h, lift_gen s h⟩

/-- A change of coefficient ring, with no flatness condition. -/
def map (s : ScalarMap R S) : ScalarMap (Quadratic t n) (Quadratic (s t) (s n)) where
  toFun x := ⟨s x.const, s x.coeff⟩
  map_add x y := ext (s.map_add _ _) (s.map_add _ _)
  map_mul x y := by
    apply ext
    · change s (x*y).const = s x.const*s y.const + -(s n*(s x.coeff*s y.coeff))
      rw [const_mul, s.map_add, s.map_neg, s.map_mul, s.map_mul, s.map_mul]
    · change s (x*y).coeff = s x.const*s y.coeff + s x.coeff*s y.const +
        s t*(s x.coeff*s y.coeff)
      rw [coeff_mul, s.map_add, s.map_add, s.map_mul, s.map_mul, s.map_mul, s.map_mul]
  map_one := ext s.map_one s.map_zero

theorem map_trace (s : ScalarMap R S) (x : Quadratic t n) :
    (map s x).trace = s x.trace := by
  rw [trace, trace, s.map_add, s.map_add, s.map_mul]
  rfl

theorem map_norm (s : ScalarMap R S) (x : Quadratic t n) :
    (map s x).norm = s x.norm := by
  rw [norm, norm, s.map_add, s.map_add, s.map_mul, s.map_mul, s.map_mul, s.map_mul, s.map_mul]
  rfl

theorem map_conj (s : ScalarMap R S) (x : Quadratic t n) :
    (map s x).conj = map s x.conj := by
  refine ext ?_ (s.map_neg _).symm
  change s x.const + s x.coeff*s t = s (x.const+x.coeff*t)
  rw [s.map_add, s.map_mul]

theorem trace_conj (x : Quadratic t n) : x.conj.trace = x.trace := by
  apply scalar_injective (t := t) (n := n)
  change scalar t n _ = scalar t n _
  rw [← add_conj, ← add_conj, conj_conj, add_comm]

theorem norm_conj (x : Quadratic t n) : x.conj.norm = x.norm := by
  apply scalar_injective (t := t) (n := n)
  change scalar t n _ = scalar t n _
  rw [← mul_conj, ← mul_conj, conj_conj, mul_comm]

theorem conj_eval (x : Quadratic t n) :
    x.conj = eval (scalar t n) gen.conj x := by
  change x.conj = ofScalar x.const + ofScalar x.coeff * (gen : Quadratic t n).conj
  rw [scalar_mul]
  apply ext
  · change x.const + x.coeff*t = x.const + x.coeff*(0+1*t)
    rw [one_mul, zero_add]
  · change -x.coeff = 0 + x.coeff * -1
    rw [zero_add, mul_neg, mul_one]

theorem conj_mul (x y : Quadratic t n) : (x*y).conj = x.conj*y.conj := by
  rw [conj_eval, conj_eval x, conj_eval y]
  apply eval_mul
  rw [characteristic, trace_conj, norm_conj, trace_gen, norm_gen]

theorem conj_add (x y : Quadratic t n) : (x+y).conj = x.conj+y.conj := by
  rw [conj_eval, conj_eval x, conj_eval y, eval_add]

def conjugation (t n : R) : Conjugation (Quadratic t n) :=
  ⟨conj, conj_add, conj_mul, conj_conj⟩

theorem norm_mul (x y : Quadratic t n) : (x*y).norm = x.norm*y.norm := by
  apply scalar_injective (t := t) (n := n)
  change scalar t n _ = scalar t n _
  rw [(scalar t n).map_mul, ← mul_conj, ← mul_conj, ← mul_conj, conj_mul, mul_mul_mul_comm]

theorem trace_add (x y : Quadratic t n) : (x+y).trace = x.trace + y.trace := by
  apply scalar_injective (t := t) (n := n)
  change scalar t n _ = scalar t n _
  rw [(scalar t n).map_add, ← add_conj, ← add_conj, ← add_conj, conj_add, add_add_add_comm]

end Tsumugi.Quadratic
