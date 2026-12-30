import Tsumugi.Analysis.RiemannSlope
import Tsumugi.Analysis.Complete

/-!
# Uniform continuity implies Riemann integrability

Compare two arbitrary fine tagged divisions by pairing each cell of
one with each cell of the other. Their overlap lengths are mixed
differences of binary joins. This avoids sorting the combined list
of endpoints, which would require comparisons of arbitrary reals.

The mixed differences telescope in both directions. On each overlap
the two tags are within twice the mesh. The final error is bounded
by the oscillation times the total length, independently of the cell
counts. Cauchy completeness constructs the integral.
-/

namespace Tsumugi

open RealCut.LocatedCut

namespace Riemann

variable {x y z u v t w a b : Real} {δ ε : Rational}

private theorem join_left (h : y ≤ x) : sup2 x y = x :=
  le_antisymm (sup2_le (le_refl _) h) (le_sup2_left _ _)

private theorem join_right (h : x ≤ y) : sup2 x y = y :=
  le_antisymm (sup2_le h (le_refl _)) (le_sup2_right _ _)

/-- Length of [x,y] ∩ [u,v] for x ≤ y and u ≤ v. -/
def overlap (x y u v : Real) : Real :=
  (sup2 y u + -sup2 x u) + -(sup2 y v + -sup2 x v)

private theorem telescope (a b c : Real) :
    (b + -a) + (c + -b) = c + -a := by
  rw [add_comm (b + -a), add_assoc, neg_add_cancel_left]

private theorem telescope' (a b c : Real) :
    (a + -b) + (b + -c) = a + -c := by
  rw [add_assoc,neg_add_cancel_left]

theorem overlap_add (x y z u v : Real) :
    overlap x y u v + overlap y z u v = overlap x z u v := by
  unfold overlap
  rw [add_add_add_comm, ← neg_add, telescope, telescope]

theorem overlap_eq_width (h : a ≤ u) (k : u ≤ v) (l : v ≤ b) :
    overlap a b u v = v + -u := by
  unfold overlap
  rw [join_left (le_trans k l), join_left l, join_right h, join_right (le_trans h k),
    neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add, add_comm]

theorem overlap_left (h : x ≤ y) (k : y ≤ u) (l : u ≤ v) :
    overlap x y u v = 0 := by
  unfold overlap
  rw [join_right k, join_right (le_trans h k), join_right (le_trans k l),
    join_right (le_trans h (le_trans k l)), add_neg_cancel, add_neg_cancel, add_neg_cancel]

theorem overlap_right (h : x ≤ y) (k : v ≤ x) (l : u ≤ v) :
    overlap x y u v = 0 := by
  unfold overlap
  rw [join_left (le_trans l (le_trans k h)), join_left (le_trans l k),
    join_left (le_trans k h), join_left k, add_neg_cancel]

theorem overlap_nonneg (h : x ≤ y) (k : u ≤ v) : 0 ≤ overlap x y u v := by
  apply nonneg_width
  apply le_of_not_lt
  intro bad
  have lo : v ≤ y := by
    apply le_of_not_lt
    intro hi
    have a := le_of_lt hi
    rw [join_right a, join_right (le_trans h a), add_neg_cancel] at bad
    exact lt_irrefl _ (lt_of_le_of_lt
      (nonneg_width (sup2_le (le_trans h (le_sup2_left y u)) (le_sup2_right _ _))) bad)
  rw [join_left lo, join_left (le_trans k lo), add_lt_add_left] at bad
  have t : sup2 x u ≤ sup2 x v := sup2_le (le_sup2_left _ _) (le_trans k (le_sup2_right _ _))
  exact lt_irrefl _ (lt_of_le_of_lt (neg_antitone t) bad)

private theorem width_bound (h : x ≤ t) (k : y + -x ≤ ofRat δ) : y ≤ t + ofRat δ := by
  have l := Axis.add k (le_refl x)
  rw [add_assoc, neg_add_cancel, add_zero, add_comm (ofRat δ)] at l
  exact le_trans l (add_mono h (le_refl _))

private theorem near_tags (hx : x ≤ t) (hy : t ≤ y) (hu : u ≤ w) (hv : w ≤ v)
    (hd : y + -x ≤ ofRat δ) (he : v + -u ≤ ofRat δ)
    (h : overlap x y u v ≠ 0) : Close (δ+δ) t w := by
  have xv := le_of_not_lt (fun k => h (overlap_right (le_trans hx hy) (le_of_lt k)
    (le_trans hu hv)))
  have uy := le_of_not_lt (fun k => h (overlap_left (le_trans hx hy) (le_of_lt k)
    (le_trans hu hv)))
  constructor
  · have l := le_trans hy (le_trans (width_bound xv hd)
      (add_mono (width_bound hu he) (le_refl _)))
    rwa [add_assoc, ← ofRat_add] at l
  · have l := le_trans hv (le_trans (width_bound uy he)
      (add_mono (width_bound hx hd) (le_refl _)))
    rwa [add_assoc, ← ofRat_add] at l

/-- It suffices to bound a difference under a nonvanishing hypothesis
on its weight. An assumed strict violation forces that hypothesis. -/
private theorem weighted_error {m r : Real} (pos : 0 ≤ m)
    (h : m ≠ 0 → ErrorLE r x y) : ErrorLE (m*r) (m*x) (m*y) := by
  have aux {p q : Real} (l : m ≠ 0 → p ≤ q+r) : m*p ≤ m*q + m*r := by
    rw [← mul_add]
    apply le_of_not_lt
    intro bad
    have hn : m ≠ 0 := by
      rintro rfl
      rw [zero_mul,zero_mul] at bad
      exact lt_irrefl _ bad
    exact lt_irrefl _ (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (l hn) pos) bad)
  exact ⟨aux (fun k => (h k).1), aux (fun k => (h k).2)⟩

namespace Partition

/-- Contribution retained to the right of the cut u, preserving the
old tag even when the cut lies inside the cell. This is an algebraic
device, not a new tagged division. -/
def rightSum (f : Real → Real) (u : Real) : {x y : Real} → Partition x y → Real
  | _, _, .nil _ => 0
  | _, _, .cell (a := x) (b := y) t _ _ r =>
      (sup2 y u + -sup2 x u)*f t + rightSum f u r

theorem rightSum_of_le (f : Real → Real) (r : Partition a b) (h : u ≤ a) :
    r.rightSum f u = r.sum f := by
  induction r with
  | nil => rfl
  | cell t h₁ h₂ tail ih =>
    have k := le_trans h (le_trans h₁ h₂)
    rw [rightSum, sum, join_left k, join_left h, ih k, smul_eq_mul]

theorem rightSum_of_ge (f : Real → Real) (r : Partition a b) (h : b ≤ u) :
    r.rightSum f u = 0 := by
  induction r with
  | nil => rfl
  | cell t h₁ h₂ tail ih =>
    have k := le_trans tail.ordered h
    have l := le_trans (le_trans h₁ h₂) k
    rw [rightSum, join_right k, join_right l, add_neg_cancel, zero_mul, ih h, zero_add]

variable {s : Real → Prop} {f : Real → Real}

/-- Sum over the first division with one cell [u,v] of the second
division held fixed. -/
private theorem one_cell (k : ∀ i, s i → ∀ j, s j → Close (δ+δ) i j → Close ε (f i) (f j))
    (r : Partition x y) (hr : r.Fine δ) (hs : ∀ i, x ≤ i → i ≤ y → s i)
    (hu : u ≤ w) (hv : w ≤ v) (hw : s w) (hd : v + -u ≤ ofRat δ) :
    ErrorLE (overlap x y u v * ofRat ε)
      (r.rightSum f u + -r.rightSum f v) (overlap x y u v * f w) := by
  induction r with
  | nil =>
    rw [overlap, add_neg_cancel, add_neg_cancel, add_neg_cancel, zero_mul, zero_mul,
      rightSum, rightSum, add_neg_cancel, ErrorLE, zero_add]
    exact ⟨le_refl _,le_refl _⟩
  | @cell i j z p h₁ h₂ tail ih =>
    have ij := le_trans h₁ h₂
    have hp := hs p h₁ (le_trans h₂ tail.ordered)
    have cell : ErrorLE (overlap i j u v * ofRat ε) (overlap i j u v * f p)
        (overlap i j u v * f w) :=
      weighted_error (overlap_nonneg ij (le_trans hu hv))
        (fun hn => k p hp w hw (near_tags h₁ h₂ hu hv hr.1 hd hn))
    have e := cell.add (ih hr.2 (fun l hl => hs l (le_trans ij hl)))
    rw [← add_mul, ← add_mul, overlap_add] at e
    rw [rightSum, rightSum, neg_add, add_add_add_comm, ← neg_mul, ← add_mul]
    exact e

/-- Sum over the second division. The first one is kept fixed and
covers the full interval. -/
private theorem across (k : ∀ i, s i → ∀ j, s j → Close (δ+δ) i j → Close ε (f i) (f j))
    (r : Partition a b) (hr : r.Fine δ) (hs : ∀ i, a ≤ i → i ≤ b → s i)
    (p : Partition x y) (hp : p.Fine δ) (ha : a ≤ x) (hb : y ≤ b) :
    ErrorLE ((y + -x) * ofRat ε) (r.rightSum f x + -r.rightSum f y) (p.sum f) := by
  induction p with
  | nil =>
    rw [sum, add_neg_cancel, add_neg_cancel, zero_mul, ErrorLE, zero_add]
    exact ⟨le_refl _,le_refl _⟩
  | @cell i j z t h₁ h₂ tail ih =>
    have ij := le_trans h₁ h₂
    have jb := le_trans tail.ordered hb
    have ht := hs t (le_trans ha h₁) (le_trans h₂ jb)
    have e := one_cell k r hr hs h₁ h₂ ht hp.1
    rw [overlap_eq_width ha ij jb] at e
    have total := e.add (ih hp.2 (le_trans ha ij) hb)
    rw [← add_mul, telescope, telescope'] at total
    exact total

/-- Comparing *any* two divisions meeting the same mesh bound. -/
theorem sum_error_pair (k : ∀ i, s i → ∀ j, s j → Close (δ+δ) i j → Close ε (f i) (f j))
    (r p : Partition a b) (hr : r.Fine δ) (hp : p.Fine δ)
    (hs : ∀ i, a ≤ i → i ≤ b → s i) :
    ErrorLE ((b + -a) * ofRat ε) (r.sum f) (p.sum f) := by
  have e := across k r hr hs p hp (le_refl _) (le_refl _)
  rwa [rightSum_of_le f r (le_refl _), rightSum_of_ge f r (le_refl _), neg_zero, add_zero] at e

end Partition
end Riemann

open Riemann

/-- Every uniformly continuous real-valued function on an ordered
closed interval has a Riemann integral. -/
theorem UniformContinuousOn.riemannIntegrable {a b : Real} {s : Real → Prop}
    {f : Real → Real} (h : UniformContinuousOn f s) (hab : a ≤ b)
    (hs : ∀ i, a ≤ i → i ≤ b → s i) : RiemannIntegrable f a b := by
  apply (riemannIntegrable_iff_cauchy f hab).mpr
  intro ε he
  obtain ⟨η,hη,hw⟩ := small_multiple (b + -a) he
  obtain ⟨d,hd,k⟩ := h η hη
  obtain ⟨δ,hδ,rfl⟩ := Rational.half_exists hd
  exact ⟨fun r => r.Fine δ,⟨δ,hδ,fun _ hr => hr⟩,fun r p hr hp =>
    (r.sum_error_pair k p hr hp hs).mono hw⟩

theorem riemannIntegrable_of_uniformContinuousOn {a b : Real} {f : Real → Real}
    (hab : a ≤ b) (h : UniformContinuousOn f (fun x => a ≤ x ∧ x ≤ b)) :
    RiemannIntegrable f a b :=
  h.riemannIntegrable hab (fun _ l u => ⟨l,u⟩)

end Tsumugi
