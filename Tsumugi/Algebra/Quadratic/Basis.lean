import Tsumugi.Algebra.Quadratic.Field
import Tsumugi.RCLike.Model

/-!
# Changing generators

For v = a + b u, substitution from the presentation (Tr v, N v) is
always an algebra map. It is an isomorphism precisely for b a unit.
An actual inverse takes a witness d with b d = 1, never a choice function.
-/

namespace Tsumugi.Quadratic
open RCLike
universe u
variable {R : Type u} [CommRing R] {t n p q : R}

theorem eval_coords (v : Quadratic t n) (x : Quadratic p q) :
    eval (scalar t n) v x = ⟨x.const + x.coeff*v.const, x.coeff*v.coeff⟩ := by
  change ofScalar x.const + ofScalar x.coeff * v = _
  rw [scalar_mul]
  exact ext rfl (zero_add _)

def rebase (v : Quadratic t n) : ScalarMap (Quadratic v.trace v.norm) (Quadratic t n) :=
  lift (scalar t n) v (characteristic v)

theorem rebase_gen (v : Quadratic t n) : rebase v gen = v := lift_gen _ _

theorem rebase_scalar (v : Quadratic t n) (a : R) :
    rebase v (scalar v.trace v.norm a) = scalar t n a := lift_scalar _ _ a

theorem rebase_coords (v : Quadratic t n) (x : Quadratic v.trace v.norm) :
    rebase v x = ⟨x.const + x.coeff*v.const, x.coeff*v.coeff⟩ := eval_coords v x

/-- Even a noninvertible substitution intertwines the canonical involutions. -/
theorem rebase_conj (v : Quadratic t n) (x : Quadratic v.trace v.norm) :
    rebase v x.conj = (rebase v x).conj := by
  rw [rebase_coords, rebase_coords]
  apply ext
  · change x.const + x.coeff*(v.const+v.const+v.coeff*t) + -x.coeff*v.const =
      x.const + x.coeff*v.const + x.coeff*v.coeff*t
    rw [mul_add, mul_add, neg_mul, ← mul_assoc, add_assoc, add_assoc,
      add_comm (x.coeff*v.coeff*t) _, add_assoc (x.coeff*v.const), ← add_assoc (x.coeff*v.const) (-(x.coeff*v.const)),
      add_neg_cancel, zero_add, add_assoc]
  · exact neg_mul _ _

theorem rebase_trace (v : Quadratic t n) (x : Quadratic v.trace v.norm) :
    (rebase v x).trace = x.trace := by
  apply scalar_injective (t := t) (n := n)
  change scalar t n _ = scalar t n _
  rw [← add_conj, ← rebase_conj, ← (rebase v).map_add, add_conj, rebase_scalar]

theorem rebase_norm (v : Quadratic t n) (x : Quadratic v.trace v.norm) :
    (rebase v x).norm = x.norm := by
  apply scalar_injective (t := t) (n := n)
  change scalar t n _ = scalar t n _
  rw [← mul_conj, ← rebase_conj, ← (rebase v).map_mul, mul_conj, rebase_scalar]

def coordinates (v : Quadratic t n) (d : R) (x : Quadratic t n) :
    Quadratic v.trace v.norm := ⟨x.const + -(x.coeff*d*v.const), x.coeff*d⟩

theorem rebase_coordinates (v : Quadratic t n) {d : R} (h : v.coeff*d = 1)
    (x : Quadratic t n) : rebase v (coordinates v d x) = x := by
  rw [rebase_coords]
  apply ext
  · change x.const + -(x.coeff*d*v.const) + x.coeff*d*v.const = x.const
    rw [add_assoc, neg_add_cancel, add_zero]
  · change x.coeff*d*v.coeff = x.coeff
    rw [mul_assoc, mul_comm d, h, mul_one]

theorem coordinates_rebase (v : Quadratic t n) {d : R} (h : v.coeff*d = 1)
    (x : Quadratic v.trace v.norm) : coordinates v d (rebase v x) = x := by
  rw [rebase_coords]
  have e : x.coeff*v.coeff*d = x.coeff := by rw [mul_assoc, h, mul_one]
  refine ext ?_ e
  change x.const + x.coeff*v.const + -(x.coeff*v.coeff*d*v.const) = x.const
  rw [e, add_assoc, add_neg_cancel, add_zero]

theorem rebase_injective (v : Quadratic t n) (h : IsUnit v.coeff) :
    Function.Injective (rebase v) := by
  obtain ⟨d,hd⟩ := h
  intro x y e
  exact (coordinates_rebase v hd x).symm.trans
    ((congrArg (coordinates v d) e).trans (coordinates_rebase v hd y))

def inverse (v : Quadratic t n) {d : R} (h : v.coeff*d = 1) :
    ScalarMap (Quadratic t n) (Quadratic v.trace v.norm) where
  toFun := coordinates v d
  map_add x y := by
    apply rebase_injective v ⟨d,h⟩
    rw [(rebase v).map_add, rebase_coordinates v h, rebase_coordinates v h,
      rebase_coordinates v h]
  map_mul x y := by
    apply rebase_injective v ⟨d,h⟩
    rw [(rebase v).map_mul, rebase_coordinates v h, rebase_coordinates v h,
      rebase_coordinates v h]
  map_one := rebase_injective v ⟨d,h⟩ ((rebase_coordinates v h 1).trans (rebase v).map_one.symm)

theorem rebase_surjective_iff (v : Quadratic t n) :
    Function.Surjective (rebase v) ↔ IsUnit v.coeff := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := h gen
    rw [rebase_coords] at hx
    exact ⟨x.coeff, (mul_comm _ _).trans (congrArg coeff hx)⟩
  · rintro ⟨d,h⟩ x
    exact ⟨coordinates v d x, rebase_coordinates v h x⟩

theorem rebase_bijective_iff (v : Quadratic t n) :
    (Function.Injective (rebase v) ∧ Function.Surjective (rebase v)) ↔ IsUnit v.coeff :=
  ⟨fun h => (rebase_surjective_iff v).mp h.2,
   fun h => ⟨rebase_injective v h, (rebase_surjective_iff v).mpr h⟩⟩

theorem basis_iff (v : Quadratic t n) : (scalar t n).HasBasis [v] ↔ IsUnit v.coeff := by
  refine ScalarMap.hasBasis_singleton_iff.trans (Iff.trans ?_ (rebase_bijective_iff v))
  constructor
  · intro h
    constructor
    · intro x y e
      have eq : (⟨x.const,x.coeff⟩ : AdjoinI R) = ⟨y.const,y.coeff⟩ :=
        (h (rebase v y)).unique e rfl
      exact ext (congrArg AdjoinI.re eq) (congrArg AdjoinI.im eq)
    · intro y
      obtain ⟨x,hx⟩ := (h y).exists_witness
      exact ⟨⟨x.re,x.im⟩,hx⟩
  · intro h y
    constructor
    · obtain ⟨x,hx⟩ := h.2 y
      exact ⟨⟨x.const,x.coeff⟩,hx⟩
    · intro x z hx hz
      have eq : (⟨x.re,x.im⟩ : Quadratic v.trace v.norm) = ⟨z.re,z.im⟩ :=
        h.1 (hx.trans hz.symm)
      exact AdjoinI.ext (congrArg const eq) (congrArg coeff eq)

theorem basis (t n : R) : (scalar t n).HasBasis [gen] :=
  (basis_iff _).mpr ⟨1, one_mul 1⟩

end Tsumugi.Quadratic
