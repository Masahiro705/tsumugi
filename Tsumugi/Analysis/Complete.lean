import Tsumugi.Algebra.RealCuts.Sup
import Tsumugi.Analysis.RealTopology

/-!
# Cauchy completeness, including nonsequential limits

Take the union of all eventual lower bounds. On a set of oscillation ≤ d
each value gives two bounds on this union, by translation by ±d. The
bounds force the union to be located. No sequence of approximants, choice
principle or arbitrary located supremum is needed.
-/

namespace Tsumugi.RealCut.LocatedCut
universe u
variable {ι : Type u} {f : ι → Real} {F : Filter ι} {x : Real}

def Cauchy (f : ι → Real) (F : Filter ι) : Prop :=
  ∀ d : Rational, 0 < d → ∃ p, F.eventually p ∧
    ∀ i j, p i → p j → Close d (f i) (f j)

theorem cauchy_atTop_iff {s : Nat → Real} : Cauchy s Filter.atTop ↔
    ∀ d : Rational, 0 < d → ∃ n, ∀ i j, n ≤ i → n ≤ j → Close d (s i) (s j) := by
  constructor
  · intro h d hd
    obtain ⟨p,⟨n,hn⟩,k⟩ := h d hd
    exact ⟨n,fun i j hi hj => k i j (hn i hi) (hn j hj)⟩
  · intro h d hd
    obtain ⟨n,hn⟩ := h d hd
    exact ⟨(n ≤ ·),⟨n,fun _ hi => hi⟩,hn⟩

theorem cauchy_of_tendsto (h : Tendsto f F (nhds x)) : Cauchy f F := by
  intro d hd
  obtain ⟨r,hr,rfl⟩ := Rational.half_exists hd
  exact ⟨_,h (eventually_close x hr),fun _ _ hi hj => hi.trans hj.symm⟩

namespace Cauchy

private def lows (f : ι → Real) (F : Filter ι) (c : RealCut) : Prop :=
  F.eventually fun i => c ≤ (f i).val

private theorem lower {d : Rational} {p : ι → Prop} (hp : F.eventually p)
    (k : ∀ i j, p i → p j → Close d (f i) (f j)) {i : ι} (hi : p i) :
    lows f F (f i + -ofRat d).val := by
  apply F.mono _ hp
  intro j hj
  have h := add_mono (k i j hi hj).1 (le_refl (-ofRat d))
  rw [add_assoc, add_neg_cancel, add_zero] at h
  exact h

private theorem upper (hF : F.NeBot) {d : Rational} {p : ι → Prop} (hp : F.eventually p)
    (k : ∀ i j, p i → p j → Close d (f i) (f j)) {i : ι} (hi : p i) :
    RealCut.UpperBound (lows f F) (f i + ofRat d).val := by
  intro c hc
  obtain ⟨j,hj,h⟩ := hF (F.inter hp hc)
  exact RealCut.le_trans h (k j i hj hi).1

private theorem bounded (h : Cauchy f F) (hF : F.NeBot) :
    (∃ c, lows f F c) ∧ ∃ u, RealCut.UpperBound (lows f F) u := by
  obtain ⟨p,hp,k⟩ := h 1 (by decide)
  obtain ⟨i,hi⟩ := hF hp
  exact ⟨⟨_,lower hp k hi⟩,⟨_,upper hF hp k hi⟩⟩

def cut (h : Cauchy f F) (hF : F.NeBot) : RealCut :=
  RealCut.sup (lows f F) (h.bounded hF).1 (h.bounded hF).2

theorem isLUB (h : Cauchy f F) (hF : F.NeBot) :
    RealCut.IsLUB (fun c => F.eventually fun i => c ≤ (f i).val) (h.cut hF) :=
  RealCut.isLUB_sup _ _ _

theorem sandwich (h : Cauchy f F) (hF : F.NeBot) {d : Rational} (hd : 0 < d) :
    F.eventually fun i =>
      (f i + -ofRat d).val ≤ h.cut hF ∧ h.cut hF ≤ (f i + ofRat d).val := by
  obtain ⟨p,hp,k⟩ := h d hd
  exact F.mono (fun _ hi => ⟨(h.isLUB hF).1 _ (lower hp k hi),
    (h.isLUB hF).2 _ (upper hF hp k hi)⟩) hp

theorem located (h : Cauchy f F) (hF : F.NeBot) : (h.cut hF).Located := by
  intro p q hpq
  obtain ⟨m,hpm,hmq⟩ := Rational.exists_between hpq
  have t := (Rational.add_lt_add_left (-p)).mpr hpm
  rw [neg_add_cancel] at t
  obtain ⟨d,hd,e⟩ := Rational.half_exists t
  have gap : p+d < q + -d := by
    apply (Rational.add_lt_add_right d).mp
    rw [add_assoc, e, ← add_assoc, add_neg_cancel, zero_add, add_assoc, neg_add_cancel, add_zero]
    exact hmq
  obtain ⟨i,lo,hi⟩ := hF (h.sandwich hF hd)
  cases (f i).2 _ _ gap with
  | inl yes =>
    left
    have k := (add_lt_add_right (-ofRat d)).mpr ((ofRat_lt_iff_mem (x := f i)).mpr yes)
    rw [ofRat_add,add_assoc,add_neg_cancel,add_zero] at k
    exact lo (ofRat_lt_iff_mem.mp k)
  | inr no =>
    right
    have k := (add_le_add_right (ofRat d)).mpr ((le_ofRat (x := f i)).mpr no)
    rw [ofRat_add,ofRat_neg,add_assoc,neg_add_cancel,add_zero] at k
    exact fun hq => le_ofRat.mp k (hi hq)

/-- Construct the value directly. No selector is an argument. -/
def limit (h : Cauchy f F) (hF : F.NeBot) : Real := ⟨h.cut hF,h.located hF⟩

theorem tendsto (h : Cauchy f F) (hF : F.NeBot) : Tendsto f F (nhds (h.limit hF)) := by
  apply tendsto_iff.mpr
  intro d hd
  refine F.mono ?_ (h.sandwich hF hd)
  rintro i ⟨lo,hi⟩
  have k := add_mono (show f i + -ofRat d ≤ h.limit hF from lo) (le_refl (ofRat d))
  rw [add_assoc,neg_add_cancel,add_zero] at k
  exact ⟨k,hi⟩

end Cauchy

theorem cauchy_iff (hF : F.NeBot) : Cauchy f F ↔ ∃ x, Tendsto f F (nhds x) :=
  ⟨fun h => ⟨_,h.tendsto hF⟩,fun ⟨_,h⟩ => cauchy_of_tendsto h⟩

def limitAlong (F : Filter ι) (hF : F.NeBot) : PartialMap (ι → Real) Real where
  Defined f := Cauchy f F
  eval _ h := h.limit hF

theorem limitAlong_graph (hF : F.NeBot) :
    (limitAlong F hF).Graph f x ↔ Tendsto f F (nhds x) := by
  constructor
  · rintro ⟨h,rfl⟩
    exact Cauchy.tendsto h hF
  · intro h
    exact ⟨cauchy_of_tendsto h,Tendsto.unique hF ((cauchy_of_tendsto h).tendsto hF) h⟩

end Tsumugi.RealCut.LocatedCut
