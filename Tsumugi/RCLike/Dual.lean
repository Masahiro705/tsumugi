import Tsumugi.RCLike.Orientation
import Tsumugi.Linear.Basic

/-!
# Reconstructing a scalar-valued linear functional from its real part

An algebraic step used in passing from real to complex extension theorems.
The inverse formula is valid over a commutative base ring. Neither an
order nor division by two is used. No analytic extension theorem is assumed.
-/

namespace Tsumugi.RCLike

universe u v w
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K]
  {V : Type w} [AddCommMonoid V] [Module K V]

abbrev BaseDual (s : ScalarMap R K) (V : Type w) [AddCommMonoid V] [Module K V] :=
  letI := s.restrict V
  LinearMap R V R

namespace Frame
variable {s : ScalarMap R K} (F : Frame s)

def realPart (f : LinearMap K V K) : BaseDual s V :=
  letI := s.restrict V
  { toFun := fun x => F.re (f x)
    map_add := fun x y => by rw [f.map_add, F.re_add]
    map_smul := fun a x => by
      change F.re (f (s a • x)) = a * F.re (f x)
      rw [f.map_smul, smul_eq_mul, F.re_smul] }

variable (g : BaseDual s V)

def liftValue (x : V) : K := s (g x) + s (-g (F.I • x)) * F.I

theorem re_liftValue (x : V) : F.re (F.liftValue g x) = g x := by
  rw [liftValue, F.re_add, F.re_scalar, F.re_smul, F.re_I, mul_zero, add_zero]

theorem im_liftValue (x : V) : F.im (F.liftValue g x) = -g (F.I • x) := by
  rcases F.alternatives with ⟨h, hz⟩ | ⟨_, hr⟩
  · letI := s.restrict V
    rw [hz, h, zero_smul, g.map_zero, neg_zero]
  · exact congrArg AdjoinI.im (hr ⟨g x, -g (F.I • x)⟩)

private theorem re_mul_liftValue (a : K) (x : V) :
    F.re (a * F.liftValue g x) = g (a • x) := by
  letI := s.restrict V
  have h (r : R) (v : V) : g (s r • v) = r * g v := g.map_smul r v
  have e := congrArg (fun b => g (b • x)) (F.decompose a)
  change g ((s (F.re a) + s (F.im a) * F.I) • x) = g (a • x) at e
  rw [add_smul, mul_smul, g.map_add, h, h] at e
  rw [F.re_mul, F.re_liftValue, F.im_liftValue, mul_neg, neg_neg, e]

def lift (g : BaseDual s V) : LinearMap K V K where
  toFun := F.liftValue g
  map_add x y := by
    letI := s.restrict V
    apply F.ext
    · rw [F.re_liftValue, g.map_add, F.re_add, F.re_liftValue, F.re_liftValue]
    · rw [F.im_liftValue, smul_add, g.map_add, neg_add, F.im_add, F.im_liftValue, F.im_liftValue]
  map_smul a x := by
    change F.liftValue g (a • x) = a * F.liftValue g x
    apply F.ext
    · rw [F.re_liftValue, F.re_mul_liftValue]
    · rw [F.im_liftValue, F.im_eq_neg_re_mul_I, mul_comm _ F.I, ← mul_assoc,
        F.re_mul_liftValue, mul_smul]

theorem realPart_lift (x : V) : F.realPart (F.lift g) x = g x := F.re_liftValue g x

theorem lift_realPart (f : LinearMap K V K) (x : V) : F.lift (F.realPart f) x = f x := by
  change F.liftValue (F.realPart f) x = _
  apply F.ext
  · exact F.re_liftValue _ _
  · rw [F.im_liftValue]
    change -F.re (f (F.I • x)) = _
    rw [f.map_smul, smul_eq_mul, mul_comm, F.re_mul_I, neg_neg]

theorem lift_unique (f : LinearMap K V K) (h : ∀ x, F.re (f x) = g x) (x : V) :
    F.lift g x = f x := by
  have e := F.lift_realPart f x
  change s (F.re (f x)) + s (-F.re (f (F.I • x))) * F.I = f x at e
  rw [h, h] at e
  exact e

theorem lift_independent (G : Frame s) (two : CancelDouble R) (x : V) :
    F.lift g x = G.lift g x :=
  F.lift_unique g (G.lift g)
    (fun v => (F.re_independent G two _).trans (G.realPart_lift g v)) x

theorem lift_flip (x : V) : F.flip.lift g x = F.lift g x :=
  F.flip.lift_unique g (F.lift g) (fun v => (F.flip_re _).trans (F.realPart_lift g v)) x

end Frame
end Tsumugi.RCLike
