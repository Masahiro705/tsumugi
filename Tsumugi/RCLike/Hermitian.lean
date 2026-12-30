import Tsumugi.RCLike.Star
import Tsumugi.Linear.Subspace

/-!
# Hermitian pairings over a semiring with conjugation

Only the second slot has a linearity field. Conjugate symmetry determines
the first slot. Positivity, a real subring and coordinates play no role.

The projection argument is isolated at the level of a single functional.
A left inverse of one scalar suffices, even over a noncommutative semiring.
-/

namespace Tsumugi

universe u v w
variable {K : Type u} {V : Type v}

namespace LinearMap

section
variable [Semiring K] [AddCommMonoid V] [Module K V] (f : LinearMap K V K)

/-- The operator x ↦ f(x) • u, possibly zero. -/
def rankOne (u : V) : LinearMap K V V where
  toFun x := f x • u
  map_add x y := by rw [f.map_add, add_smul]
  map_smul a x := by rw [f.map_smul, smul_eq_mul, mul_smul]

theorem map_rankOne (u x : V) : f (f.rankOne u x) = f x * f u :=
  f.map_smul (f x) u

theorem rankOne_idempotent {u : V} (hu : f u = 1) (x : V) :
    f.rankOne u (f.rankOne u x) = f.rankOne u x :=
  congrArg (fun a : K => a • u) (by rw [f.map_rankOne, hu, mul_one] : f (f.rankOne u x) = f x)

end
end LinearMap

/-- Nondegeneracy at zero of the trace pairing, expressed without division. -/
def Conjugation.TraceSeparates [Semiring K] (c : Conjugation K) : Prop :=
  ∀ z : K, (∀ a : K, a*z + c (a*z) = 0) → z = 0

/-- One test scalar suffices if doubling a squared norm reflects zero. -/
theorem Conjugation.traceSeparates_of_norm [CommSemiring K] (c : Conjugation K)
    (h : ∀ z : K, z * c z + z * c z = 0 → z = 0) : c.TraceSeparates := by
  intro z hz
  have e := hz (c z)
  rw [mul_comm (c z) z, c.fixed_norm] at e
  exact h z e

/-- An arbitrary twist in the first slot. No symmetry or involution is
needed to specify a sesquilinear pairing between two different modules. -/
structure SesquilinearForm [Semiring K] (σ : K → K) (V : Type v) (W : Type w)
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W] where
  pair : V → LinearMap K W K
  add_left (x y : V) (z : W) : pair (x+y) z = pair x z + pair y z
  smul_left (a : K) (x : V) (y : W) : pair (a • x) y = σ a * pair x y

theorem SesquilinearForm.smul_pair {W : Type w} [Semiring K]
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    {σ : K → K} (B : SesquilinearForm σ V W) (a b : K) (x : V) (y : W) :
    B.pair (a • x) (b • y) = σ a * (b * B.pair x y) := by
  rw [B.smul_left, (B.pair x).map_smul, smul_eq_mul]

/-- A Hermitian form is allowed to be degenerate. -/
structure HermitianForm [Semiring K] (c : Conjugation K) (V : Type v)
    [AddCommMonoid V] [Module K V] where
  pair : V → LinearMap K V K
  symm (x y : V) : pair x y = c (pair y x)

namespace HermitianForm

section
variable [Semiring K] {c : Conjugation K} [AddCommMonoid V] [Module K V]
  (B : HermitianForm c V)

theorem conj_pair (x y : V) : c (B.pair x y) = B.pair y x := (B.symm y x).symm

theorem add_left (x y z : V) : B.pair (x + y) z = B.pair x z + B.pair y z := by
  rw [B.symm, (B.pair z).map_add, c.map_add, B.conj_pair, B.conj_pair]

theorem smul_left (a : K) (x y : V) : B.pair (a • x) y = c a * B.pair x y := by
  rw [B.symm, (B.pair y).map_smul, smul_eq_mul, c.map_mul, B.conj_pair]

def toSesquilinear : SesquilinearForm c V V :=
  ⟨B.pair, B.add_left, B.smul_left⟩

theorem diagonal_smul (a : K) (x : V) :
    B.pair (a • x) (a • x) = (c a * a) * B.pair x x := by
  rw [B.smul_left, (B.pair x).map_smul, smul_eq_mul, mul_assoc]

theorem zero_left (x : V) : B.pair 0 x = 0 := by
  rw [B.symm, (B.pair x).map_zero, c.map_zero]

theorem orthogonal_symm {x y : V} (h : B.pair x y = 0) : B.pair y x = 0 := by
  rw [B.symm, h, c.map_zero]

/-- The cross term is a trace. This identity uses no subtraction. -/
theorem diagonal_add (x y : V) :
    B.pair (x+y) (x+y) =
      (B.pair x x + B.pair y y) + (B.pair x y + c (B.pair x y)) := by
  rw [B.add_left, (B.pair x).map_add, (B.pair y).map_add, B.conj_pair,
    add_comm (B.pair y x) (B.pair y y), add_add_add_comm]

theorem pythagoras {x y : V} (h : B.pair x y = 0) :
    B.pair (x+y) (x+y) = B.pair x x + B.pair y y := by
  rw [B.diagonal_add, h, c.map_zero, add_zero, add_zero]

def perp (S : Subspace K V) : Subspace K V where
  carrier x := ∀ y ∈ S, B.pair y x = 0
  zero_mem y _ := (B.pair y).map_zero
  add_mem := by
    intro x z hx hz y hy
    rw [(B.pair y).map_add, hx y hy, hz y hy, zero_add]
  smul_mem := by
    intro a x hx y hy
    rw [(B.pair y).map_smul, hx y hy, smul_zero]

theorem le_perp_perp (S : Subspace K V) : S ≤ B.perp (B.perp S) :=
  fun {_} hx _ hy => B.orthogonal_symm (hy _ hx)

/-- Project using a supplied left inverse of the self-pairing. -/
def projectionWith (u : V) (b : K) (_hb : b * B.pair u u = 1) : LinearMap K V V :=
  (B.pair u).rankOne (b • u)

theorem pair_projectionWith (u : V) (b : K) (hb : b * B.pair u u = 1) (x : V) :
    B.pair u (B.projectionWith u b hb x) = B.pair u x := by
  rw [projectionWith, LinearMap.map_rankOne, (B.pair u).map_smul, smul_eq_mul, hb, mul_one]

theorem projectionWith_idempotent (u : V) (b : K) (hb : b * B.pair u u = 1) (x : V) :
    B.projectionWith u b hb (B.projectionWith u b hb x) = B.projectionWith u b hb x :=
  (B.pair u).rankOne_idempotent (((B.pair u).map_smul b u).trans hb) x

/-- A single Pythagorean equality tests just the trace of the pairing.
Only cancellation against the sum of the two specified diagonal values
is needed. In a ring use `fun h => add_left_cancel (h.trans (add_zero _).symm)`. -/
theorem pythagoras_iff_trace_zero (x y : V)
    (cancel : ∀ {z : K}, (B.pair x x + B.pair y y) + z = B.pair x x + B.pair y y → z = 0) :
    B.pair (x+y) (x+y) = B.pair x x + B.pair y y ↔ B.pair x y + c (B.pair x y) = 0 := by
  rw [B.diagonal_add]
  exact ⟨cancel, fun h => by rw [h, add_zero]⟩

/-- Testing all scalar multiples detects orthogonality whenever the trace
pairing separates zero. The vectors need no additive inverses. -/
theorem orthogonal_iff_pythagoras_smul
    (cancel : ∀ {w z : K}, w + z = w → z = 0) (sep : c.TraceSeparates) (x y : V) :
    B.pair x y = 0 ↔ ∀ a : K,
      B.pair (x + a • y) (x + a • y) = B.pair x x + B.pair (a • y) (a • y) := by
  constructor
  · intro h a
    exact B.pythagoras (by rw [(B.pair x).map_smul, h, smul_zero])
  · intro h
    apply sep
    intro a
    have e := (B.pythagoras_iff_trace_zero x (a • y) cancel).mp (h a)
    rwa [(B.pair x).map_smul, smul_eq_mul] at e

end

/-- The residual is orthogonal whenever the vector type supports subtraction. -/
theorem pair_residual [Semiring K] {c : Conjugation K} [AddCommGroup V] [Module K V]
    (B : HermitianForm c V) (u : V) (b : K) (hb : b * B.pair u u = 1) (x : V) :
    B.pair u (x + -B.projectionWith u b hb x) = 0 := by
  rw [(B.pair u).map_add]
  exact (congrArg (fun a : K => a + B.pair u (-B.projectionWith u b hb x))
    (B.pair_projectionWith u b hb x).symm).trans (by
      rw [← (B.pair u).map_add, add_neg_cancel, (B.pair u).map_zero])

section
variable [CommSemiring K] (c : Conjugation K)

/-- The standard pairing on the scalar line. -/
def scalar : HermitianForm c K where
  pair x :=
    { toFun y := c x * y
      map_add := mul_add (c x)
      map_smul a y := mul_left_comm (c x) a y }
  symm x y := by
    change c x * y = c (c y * x)
    rw [c.map_mul, c.involutive, mul_comm]

/-- Finite sums include the empty family. -/
def dot (n : Nat) : HermitianForm c (Fin n → K) where
  pair x :=
    { toFun y := fsum fun i => c (x i) * y i
      map_add y z := by
        change fsum (fun i => c (x i) * (y i + z i)) = _
        simp only [mul_add, fsum_add]
      map_smul a y := by
        change fsum (fun i => c (x i) * (a * y i)) = a * _
        rw [mul_fsum]
        exact congrArg fsum (funext fun i => mul_left_comm (c (x i)) a (y i)) }
  symm x y := by
    change fsum (fun i => c (x i) * y i) = c (fsum (fun i => c (y i) * x i))
    rw [fsum_hom c c.map_zero c.map_add]
    apply congrArg fsum
    funext i
    rw [c.map_mul, c.involutive, mul_comm]

end
end HermitianForm
end Tsumugi
