import Tsumugi.Analysis.Complex
import Tsumugi.Analysis.Series
import Tsumugi.Analysis.RiemannContinuous
import Tsumugi.RCLike.Intrinsic

/-! Coordinate tests for ordered sums and integration along a real interval. -/

namespace Tsumugi.Complex
open AdjoinI

theorem hasSeries_iff {f : Nat → Complex} {z : Complex} :
    HasSeries f z ↔ HasSeries (fun n => (f n).re) z.re ∧ HasSeries (fun n => (f n).im) z.im := by
  have r := funext (prefixSum_map f re rfl re_add)
  have i := funext (prefixSum_map f im rfl im_add)
  unfold HasSeries
  rw [r,i]
  exact AdjoinI.converges_iff

def series : PartialMap (Nat → Complex) Complex := seriesSum description

theorem series_graph {f : Nat → Complex} {z : Complex} :
    series.Graph f z ↔ HasSeries f z := seriesSum_graph description

theorem series_defined_iff (f : Nat → Complex) :
    series.Defined f ↔ Cauchy (prefixSum f) Filter.atTop := by
  rw [cauchy_iff Filter.atTop_neBot]
  exact ⟨fun h => ⟨_,series_graph.mp (series.graph_eval f h)⟩,
    fun ⟨z,h⟩ => ((series_graph (z := z) (f := f)).mpr h).elim fun k _ => k⟩

/-- Use the same action as restriction along the canonical scalar map.
Activate it locally with `open scoped Tsumugi.Complex`. -/
scoped instance realModule : Module Real Complex := (RCLike.extension Real).module

theorem re_smul (x : Real) (z : Complex) : (x • z).re = x • z.re := by
  change x*z.re + -(0*z.im) = x*z.re
  rw [zero_mul,neg_zero,add_zero]

theorem im_smul (x : Real) (z : Complex) : (x • z).im = x • z.im := by
  change x*z.im + 0*z.re = x*z.im
  rw [zero_mul,add_zero]

variable {a b : Real} {f : Real → Complex} {z : Complex}

theorem hasRiemannIntegral_iff :
    HasRiemannIntegral f a b z ↔
      HasRiemannIntegral (fun x => (f x).re) a b z.re ∧
      HasRiemannIntegral (fun x => (f x).im) a b z.im := by
  have r := funext (Riemann.Partition.sum_map (a := a) (b := b) re re_add re_smul f)
  have i := funext (Riemann.Partition.sum_map (a := a) (b := b) im im_add im_smul f)
  unfold HasRiemannIntegral
  rw [r,i,AdjoinI.tendsto_iff]
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,⟨h.1,h.2.2⟩⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩

theorem riemannIntegrable_iff :
    RiemannIntegrable f a b ↔
      RiemannIntegrable (fun x => (f x).re) a b ∧ RiemannIntegrable (fun x => (f x).im) a b := by
  constructor
  · rintro ⟨z,h⟩
    have k := hasRiemannIntegral_iff.mp h
    exact ⟨⟨_,k.1⟩,⟨_,k.2⟩⟩
  · rintro ⟨⟨x,h⟩,⟨y,k⟩⟩
    exact ⟨⟨x,y⟩,hasRiemannIntegral_iff.mpr ⟨h,k⟩⟩

theorem riemannIntegrable_of_uniformContinuous (hab : a ≤ b)
    (hr : UniformContinuousOn (fun x => (f x).re) (fun x => a ≤ x ∧ x ≤ b))
    (hi : UniformContinuousOn (fun x => (f x).im) (fun x => a ≤ x ∧ x ≤ b)) :
    RiemannIntegrable f a b :=
  riemannIntegrable_iff.mpr ⟨riemannIntegrable_of_uniformContinuousOn hab hr,
    riemannIntegrable_of_uniformContinuousOn hab hi⟩

def integral (a b : Real) : PartialMap (Real → Complex) Complex :=
  riemannIntegral a b description

theorem integral_graph : (integral a b).Graph f z ↔ HasRiemannIntegral f a b z :=
  (riemannIntegral_graph ..)

end Tsumugi.Complex
