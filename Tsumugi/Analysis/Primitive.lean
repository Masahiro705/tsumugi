import Tsumugi.Analysis.Riemann
import Tsumugi.Analysis.Interval

/-!
# A concrete primitive with a certified derivative

The function is extended constantly on the two exterior rays for the
relative derivative API. At endpoints we only differentiate inside the
interval. The slope is unique on the whole interval as soon as a < b,
even when equality with an endpoint is unknown.
-/

namespace Tsumugi.Real
open RealCut.LocatedCut

variable {a b x : Real} {f : Real → Real}

/-- Integrate from a up to the clamped endpoint. -/
def primitive (f : Real → Real) (a b : Real) (hab : a ≤ b)
    (h : UniformContinuousOn f (Icc a b)) (x : Real) : Real :=
  (realRiemannIntegral a (clamp a b x)).eval f
    (h.riemannIntegrable (clamp_mem hab x).1
      (fun _ l r => ⟨l,le_trans r (clamp_mem hab x).2⟩))

theorem integral_primitive (hab : a ≤ b) (h : UniformContinuousOn f (Icc a b))
    (hx : Icc a b x) : HasRiemannIntegral f a x (primitive f a b hab h x) := by
  have t : HasRiemannIntegral f a (clamp a b x) (primitive f a b hab h x) :=
    (realRiemannIntegral_graph ..).mp ⟨_,rfl⟩
  rwa [clamp_eq hx] at t

theorem primitive_spec (hab : a ≤ b) (h : UniformContinuousOn f (Icc a b)) :
    HasRiemannPrimitiveOn (primitive f a b hab h) f (Icc a b) :=
  hasRiemannPrimitiveOn_of_accumulation (fun _ hx => integral_primitive hab h hx)

theorem primitive_uniformDerivativeOn (hab : a ≤ b) (h : UniformContinuousOn f (Icc a b)) :
    UniformDerivativeOn (primitive f a b hab h) f (Icc a b) :=
  (primitive_spec hab h).uniformDerivativeOn (Icc.convex a b) h

theorem primitive_derivWithin (hab : a < b) (h : UniformContinuousOn f (Icc a b))
    (hx : Icc a b x) :
    (derivWithin (primitive f a b (le_of_lt hab) h) (Icc a b) description).Graph x (f x) :=
  (derivWithin_graph_iff description (regularApproach_Icc hab hx)).mpr
    ((primitive_uniformDerivativeOn (le_of_lt hab) h).hasDerivWithinAt hx)

end Tsumugi.Real
