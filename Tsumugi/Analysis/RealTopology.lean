import Tsumugi.Algebra.RealCuts.Basic
import Tsumugi.Analysis.Limit

/-! Rational radii suffice even for irrational centers. Closed bounds compose
without slack. Arbitrarily small radii recover the order by roundedness. -/

namespace Tsumugi
namespace Rational

theorem half_exists {e : Rational} (h : 0 < e) :
    ∃ d : Rational, 0 < d ∧ d+d = e := by
  refine ⟨midpoint 0 e, (midpoint_between h).1, ?_⟩
  unfold midpoint
  rw [← add_mul, show frac 1 2 (by decide) + frac 1 2 (by decide) = 1 by decide,
      one_mul, zero_add]

theorem common_radius {d e : Rational} (hd : 0 < d) (he : 0 < e) :
    ∃ r : Rational, 0 < r ∧ r ≤ d ∧ r ≤ e :=
  (le_total d e).elim (fun h => ⟨d,hd,le_refl _,h⟩) (fun h => ⟨e,he,h,le_refl _⟩)

end Rational
namespace RealCut.LocatedCut

variable {x y z w : Real} {d e : Rational}

def Close (ε : Rational) (x y : Real) : Prop :=
  x ≤ y + ofRat ε ∧ y ≤ x + ofRat ε

theorem Close.symm (h : Close e x y) : Close e y x := ⟨h.2,h.1⟩

theorem Close.refl (x : Real) (h : 0 ≤ e) : Close e x x := by
  have k := add_mono (le_refl x) (ofRat_le.mpr h)
  rw [ofRat_zero, add_zero] at k
  exact ⟨k,k⟩

theorem Close.mono (h : Close d x y) (k : d ≤ e) : Close e x y :=
  ⟨le_trans h.1 (add_mono (le_refl y) (ofRat_le.mpr k)),
   le_trans h.2 (add_mono (le_refl x) (ofRat_le.mpr k))⟩

theorem Close.trans (h : Close d x y) (k : Close e y z) : Close (d+e) x z := by
  constructor
  · have t := le_trans h.1 (add_mono k.1 (le_refl _))
    rwa [add_assoc, add_comm (ofRat e), ← ofRat_add] at t
  · have t := le_trans k.2 (add_mono h.2 (le_refl _))
    rwa [add_assoc, ← ofRat_add] at t

theorem Close.add (h : Close d x y) (k : Close e z w) : Close (d+e) (x+z) (y+w) := by
  constructor
  · have t := add_mono h.1 k.1
    rwa [add_add_add_comm y, ← ofRat_add] at t
  · have t := add_mono h.2 k.2
    rwa [add_add_add_comm x, ← ofRat_add] at t

theorem Close.neg (h : Close e x y) : Close e (-x) (-y) := by
  have step {a b : Real} (k : b ≤ a + ofRat e) : -a ≤ -b + ofRat e := by
    have l := add_mono (neg_antitone k) (le_refl (ofRat e))
    rwa [neg_add, add_assoc, neg_add_cancel, add_zero] at l
  exact ⟨step h.2, step h.1⟩

theorem le_of_forall_error (h : ∀ e : Rational, 0 < e → x ≤ y + ofRat e) : x ≤ y := by
  intro p hp
  obtain ⟨q,hq,hpq⟩ := x.val.rounded hp
  have he := (Rational.add_lt_add_right (-p)).mpr hpq
  rw [add_neg_cancel] at he
  obtain ⟨a,b,ha,hb,hab⟩ := RealCut.mem_add.mp (h _ he hq)
  have k := (Rational.add_lt_add_right p).mpr (RealCut.mem_ofRat.mp hb)
  rw [add_assoc q, neg_add_cancel, add_zero, ← hab, add_comm a,
    Rational.add_lt_add_left] at k
  exact y.val.downward k ha

theorem eq_of_close (h : ∀ e : Rational, 0 < e → Close e x y) : x = y :=
  le_antisymm (le_of_forall_error fun e he => (h e he).1)
    (le_of_forall_error fun e he => (h e he).2)

instance : Neighborhood Real where
  nhds x := {
    eventually := fun p => ∃ e : Rational, 0 < e ∧ ∀ y, Close e y x → p y
    univ := ⟨1,by decide,fun _ _ => trivial⟩
    mono h := fun ⟨e,he,k⟩ => ⟨e,he,fun y hy => h y (k y hy)⟩
    inter := by
      rintro p q ⟨d,hd,h⟩ ⟨e,he,k⟩
      obtain ⟨r,hr,hrd,hre⟩ := Rational.common_radius hd he
      exact ⟨r,hr,fun y hy => ⟨h y (hy.mono hrd),k y (hy.mono hre)⟩⟩
  }
  pure := fun ⟨_,he,h⟩ => h _ (Close.refl _ (Rational.lt_iff.mp he).1)

theorem eventually_iff {p : Real → Prop} :
    (nhds x).eventually p ↔ ∃ ε : Rational, 0 < ε ∧ ∀ y, Close ε y x → p y := Iff.rfl

theorem eventually_close (x : Real) (he : 0 < e) :
    (nhds x).eventually fun y => Close e y x := ⟨e,he,fun _ h => h⟩

instance : Separated Real where
  neighborhoods_inter := by
    intro x y h
    apply eq_of_close
    intro e he
    obtain ⟨d,hd,rfl⟩ := Rational.half_exists he
    obtain ⟨m,hx,hy⟩ := h _ _ (eventually_close x hd) (eventually_close y hd)
    exact hx.symm.trans hy

instance : ContinuousNeg Real where
  neg := by
    rintro x p ⟨e,he,h⟩
    exact ⟨e,he,fun y hy => h _ hy.neg⟩

instance : ContinuousAdd Real where
  add := by
    rintro x y p ⟨e,he,h⟩
    obtain ⟨d,hd,rfl⟩ := Rational.half_exists he
    exact ⟨_,_,eventually_close x hd,eventually_close y hd,fun _ _ a b => h _ (a.add b)⟩

theorem tendsto_iff {ι : Type _} {F : Filter ι} {f : ι → Real} :
    Tendsto f F (nhds x) ↔ ∀ e : Rational, 0 < e → F.eventually (fun i => Close e (f i) x) :=
  ⟨fun h _ he => h (eventually_close x he),
   fun h {_} ⟨_,he,k⟩ => F.mono (fun _ hi => k _ hi) (h _ he)⟩

theorem converges_iff {f : Nat → Real} : Converges f x ↔
    ∀ e : Rational, 0 < e → ∃ n, ∀ m, n ≤ m → Close e (f m) x := tendsto_iff

end RealCut.LocatedCut
end Tsumugi
