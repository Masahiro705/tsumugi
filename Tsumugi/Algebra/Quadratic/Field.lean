import Tsumugi.Algebra.Quadratic.Universal

/-! Units, regular elements and fields. In particular the converse
descends the field property, even when no base field was assumed. -/

namespace Tsumugi.Quadratic
universe u
variable {R : Type u} {t n : R}

/-- Used on commutative rings, where one product suffices. -/
def IsUnit {A : Type u} [Mul A] [One A] (a : A) : Prop := ∃ b, a*b = 1

/-- Injectivity of multiplication, including over rings with zero divisors. -/
def Regular {A : Type u} [Mul A] (a : A) : Prop := ∀ ⦃b c : A⦄, a*b = a*c → b = c

variable [CommRing R]

theorem norm_one : (1 : Quadratic t n).norm = 1 := by
  change 1*1 + t*(1*0) + n*(0*0) = 1
  rw [mul_zero, mul_zero, mul_zero, mul_zero, one_mul, add_zero, add_zero]

theorem unit_iff (x : Quadratic t n) : IsUnit x ↔ IsUnit x.norm := by
  constructor
  · rintro ⟨y,h⟩
    exact ⟨y.norm, by rw [← norm_mul, h, norm_one]⟩
  · rintro ⟨a,h⟩
    exact ⟨x.conj * scalar t n a, by
      rw [← mul_assoc, mul_conj, ← (scalar t n).map_mul, h, (scalar t n).map_one]⟩

theorem regular_iff (x : Quadratic t n) : Regular x ↔ Regular x.norm := by
  constructor
  · intro h a b e
    have eq := congrArg (scalar t n) e
    rw [(scalar t n).map_mul, (scalar t n).map_mul, ← mul_conj, mul_assoc, mul_assoc] at eq
    have k := congrArg conj (h eq)
    rw [conj_mul, conj_mul, conj_conj] at k
    exact scalar_injective (t := t) (n := n) ((conjugation t n).injective (h k))
  · intro h a b e
    have k := congrArg (fun z => x.conj*z) e
    change x.conj*(x*a) = x.conj*(x*b) at k
    rw [← mul_assoc, ← mul_assoc, mul_comm x.conj, mul_conj] at k
    change ofScalar x.norm * a = ofScalar x.norm * b at k
    rw [scalar_mul, scalar_mul] at k
    exact ext (h (congrArg const k)) (h (congrArg coeff k))

theorem unit_scalar_iff (a : R) : IsUnit (scalar t n a) ↔ IsUnit a := by
  constructor
  · rintro ⟨x,h⟩
    change ofScalar a * x = 1 at h
    rw [scalar_mul] at h
    exact ⟨x.const, congrArg const h⟩
  · rintro ⟨b,h⟩
    exact ⟨scalar t n b, by rw [← (scalar t n).map_mul, h, (scalar t n).map_one]⟩

theorem base_isField (h : IsField (Quadratic t n)) : IsField R where
  zero_ne_one e := h.zero_ne_one (congrArg (scalar t n) e)
  exists_inv a ha := (unit_scalar_iff (t := t) (n := n) a).mp
    (h.exists_inv _ (fun e => ha (congrArg const e)))

def NoRoot (t n : R) : Prop := ∀ r : R, r*r ≠ t*r + -n

/-- The norm of u − r detects a root over any commutative ring. -/
theorem root_iff (r : R) :
    r*r = t*r + -n ↔ (⟨-r,1⟩ : Quadratic t n).norm = 0 := by
  change _ ↔ -r * -r + t*(-r*1) + n*(1*1) = 0
  rw [neg_mul, mul_neg, neg_neg, mul_one, mul_neg, one_mul, mul_one]
  constructor
  · intro h
    rw [h, add_comm (t*r), add_assoc (-n), add_neg_cancel, add_zero, neg_add_cancel]
  · intro h
    have k := (neg_eq_of_add_eq_zero (by rw [add_comm n]; exact h :
      n + (r*r + -(t*r)) = 0)).symm
    rw [← k, add_left_comm, add_neg_cancel, add_zero]

theorem noRoot_of_isField (h : IsField (Quadratic t n)) : NoRoot t n := by
  intro r hr
  have nz : (⟨-r,1⟩ : Quadratic t n) ≠ 0 :=
    fun e => (base_isField h).zero_ne_one (congrArg coeff e).symm
  obtain ⟨b,hb⟩ := (unit_iff _).mp (h.exists_inv _ nz)
  rw [(root_iff r).mp hr, zero_mul] at hb
  exact (base_isField h).zero_ne_one hb

/-- Under the putative zero norm the second coefficient must be
nonzero. Thus no case split on equality and no stable-zero axiom is needed. -/
theorem norm_ne_zero [IsField R] (h : NoRoot t n) {x : Quadratic t n}
    (hx : x ≠ 0) : x.norm ≠ 0 := by
  intro he
  have hb : x.coeff ≠ 0 := by
    intro e
    have ha : x.const ≠ 0 := fun k => hx (ext k e)
    rw [norm, e, mul_zero, mul_zero, mul_zero, mul_zero, add_zero, add_zero] at he
    exact mul_ne_zero ha ha he
  obtain ⟨b,eb⟩ := IsField.exists_inv x.coeff hb
  apply h (-(b*x.const))
  apply (root_iff _).mpr
  have eq : (⟨- -(b*x.const),1⟩ : Quadratic t n) = ofScalar b * x := by
    rw [scalar_mul, neg_neg, mul_comm b x.coeff, eb]
  rw [eq, norm_mul, he, mul_zero]

theorem isField_iff : IsField (Quadratic t n) ↔ IsField R ∧ NoRoot t n := by
  constructor
  · exact fun h => ⟨base_isField h, noRoot_of_isField h⟩
  · rintro ⟨h,hn⟩
    exact { zero_ne_one := fun e => h.zero_ne_one (congrArg const e)
            exists_inv := fun x hx => (unit_iff x).mpr
              (h.exists_inv _ (norm_ne_zero hn hx)) }

section Computation
variable {K : Type u} [Field K] {p q : K}

/-- No selector is needed when the base supplies inverse data. -/
def reciprocal (h : NoRoot p q) (x : Quadratic p q) (hx : x ≠ 0) : Quadratic p q :=
  x.conj * scalar p q (Field.inv x.norm (norm_ne_zero h hx))

theorem mul_reciprocal (h : NoRoot p q) (x : Quadratic p q) (hx : x ≠ 0) :
    x * reciprocal h x hx = 1 := by
  rw [reciprocal, ← mul_assoc, mul_conj, ← (scalar p q).map_mul,
    mul_inv_cancel, (scalar p q).map_one]

/-- Explicit to avoid competing global instances. -/
@[instance_reducible] def fieldOfNoRoot (h : NoRoot p q) : Field (Quadratic p q) where
  toCommRing := instCommRing
  zero_ne_one e := zero_ne_one (congrArg const e)
  inv := reciprocal h
  mul_inv_cancel := mul_reciprocal h

end Computation
end Tsumugi.Quadratic
