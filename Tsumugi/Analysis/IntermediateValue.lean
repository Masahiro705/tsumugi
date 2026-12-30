import Tsumugi.Analysis.Interval
import Tsumugi.Analysis.Continuous
import Tsumugi.Analysis.Supremum

/-!
# Intermediate values and the cost of taking a supremum

A single located sublevel set suffices. For a strictly increasing function,
testing at two interior rationals verifies this property without a choice
sequence or a comparison of arbitrary reals. For a general continuous
function we also provide a wrapper with explicit excluded middle.
-/

namespace Tsumugi.RealCut.LocatedCut

/-- Every neighborhood of a strong supremum contains a value of the family. -/
theorem IsSupremum.exists_mem {ι : Sort _} {g : ι → Real} {x : Real}
    (h : IsSupremum g x) {p : Real → Prop} (hp : (nhds x).eventually p) :
    ∃ i, p (g i) := by
  obtain ⟨e,he,k⟩ := eventually_iff.mp hp
  have l : x < x + ofRat e := by
    have w := (add_lt_add_left x).mpr (ofRat_lt.mpr he)
    rwa [ofRat_zero,add_zero] at w
  have u := (add_lt_add_right (-ofRat e)).mpr l
  rw [add_assoc,add_neg_cancel,add_zero] at u
  obtain ⟨i,hi⟩ := h.lt_iff.mp u
  have v := (add_lt_add_right (ofRat e)).mpr hi
  rw [add_assoc,neg_add_cancel,add_zero] at v
  exact ⟨i,k _ ⟨le_trans (h.1 i) (le_of_lt l),le_of_lt v⟩⟩

end Tsumugi.RealCut.LocatedCut

namespace Tsumugi.Real
open RealCut.LocatedCut

variable {a b c : Real} {f : Real → Real}

def sublevel (f : Real → Real) (a b c : Real) :
    {x : Real // Icc a b x ∧ f x ≤ c} → Real := fun x => x.val

theorem intermediateValue_of_located (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ c) (hb : c ≤ f b)
    (loc : LocatedAbove (sublevel f a b c)) : ∃ x, Icc a b x ∧ f x = c := by
  let start : {x : Real // Icc a b x ∧ f x ≤ c} := ⟨a,⟨le_refl _,hab⟩,ha⟩
  have bound : ∀ i, sublevel f a b c i ≤ b := fun i => i.property.1.2
  let x := sup (sublevel f a b c) ⟨start⟩ ⟨b,bound⟩ loc
  have hs : IsSupremum (sublevel f a b c) x := isSupremum_sup _ _ _ _
  have hx : Icc a b x := ⟨hs.1 start,hs.isLUB.2 b bound⟩
  have hc := hf x hx
  refine ⟨x,hx,le_antisymm (le_of_not_lt ?_) (le_of_not_lt ?_)⟩
  · intro bad
    have t := eventually_lt (tendsto_const _ c) hc bad
    obtain ⟨i,k⟩ := hs.exists_mem (Filter.eventually_within.mp t)
    exact lt_irrefl _ (lt_of_lt_of_le (k i.property.1) i.property.2)
  · intro bad
    have t := Filter.eventually_within.mp (eventually_lt hc (tendsto_const _ c) bad)
    have xb : x < b := by
      obtain ⟨e,he,k⟩ := eventually_iff.mp t
      have l := (add_lt_add_left x).mpr (ofRat_lt.mpr he)
      rw [ofRat_zero,add_zero] at l
      rcases lt_cotransitive l b with h | h
      · exact h
      · have v := k b ⟨le_of_lt h,le_trans hx.2 (Close.refl b (Rational.lt_iff.mp he).1).2⟩
          ⟨hab,le_refl _⟩
        exact (lt_irrefl _ (lt_of_lt_of_le v hb)).elim
    have u := eventually_lt (tendsto_id (nhds x)) (tendsto_const _ b) xb
    obtain ⟨y,⟨hy,k⟩,l,_⟩ := RegularApproach.exists_mem (regularApproach_right x)
      ((nhds x).inter u t)
    have m : Icc a b y := ⟨le_trans hx.1 (le_of_lt l),le_of_lt hy⟩
    exact lt_irrefl _ (lt_of_lt_of_le l (hs.1 ⟨y,m,le_of_lt (k m)⟩))

theorem intermediateValue (em : EM) (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ c) (hb : c ≤ f b) :
    ∃ x, Icc a b x ∧ f x = c :=
  intermediateValue_of_located hab hf ha hb (locatedAbove_of_em em _)

def StrictMonoOn (f : Real → Real) (s : Real → Prop) : Prop :=
  ∀ ⦃x y⦄, s x → s y → x < y → f x < f y

theorem StrictMonoOn.sublevel_located (h : StrictMonoOn f (Icc a b))
    (hab : a ≤ b) (ha : f a ≤ c) : LocatedAbove (sublevel f a b c) := by
  intro p q hpq
  obtain ⟨r,pr,rq⟩ := exists_rat_between (ofRat_lt.mpr hpq)
  obtain ⟨s,rs,sq⟩ := exists_rat_between rq
  rcases lt_cotransitive pr a with pa | ar
  · exact .inl ⟨⟨a,⟨le_refl _,hab⟩,ha⟩,pa⟩
  rcases lt_cotransitive sq b with sb | bq
  · have hr : Icc a b (ofRat r) := ⟨le_of_lt ar,le_of_lt (lt_trans rs sb)⟩
    have hs : Icc a b (ofRat s) := ⟨le_of_lt (lt_trans ar rs),le_of_lt sb⟩
    rcases lt_cotransitive (h hr hs rs) c with rc | cs
    · exact .inl ⟨⟨_,hr,le_of_lt rc⟩,pr⟩
    · refine .inr (fun i => le_of_not_lt (fun qi => ?_))
      exact lt_irrefl _ (lt_of_lt_of_le (lt_trans cs (h hs i.property.1 (lt_trans sq qi)))
        i.property.2)
  · exact .inr (fun i => le_trans i.property.1.2 (le_of_lt bq))

/-- In particular this includes endpoint values and degenerate intervals. -/
theorem StrictMonoOn.intermediateValue (h : StrictMonoOn f (Icc a b))
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (ha : f a ≤ c) (hb : c ≤ f b) :
    HasUnique (fun x => Icc a b x ∧ f x = c) := by
  refine ⟨intermediateValue_of_located hab hf ha hb (h.sublevel_located hab ha),?_⟩
  have bound {x y : Real} (hx : Icc a b x ∧ f x = c) (hy : Icc a b y ∧ f y = c) : x ≤ y := by
    apply le_of_not_lt
    intro bad
    have k := h hy.1 hx.1 bad
    rw [hx.2,hy.2] at k
    exact lt_irrefl _ k
  exact fun {_ _} hx hy => le_antisymm (bound hx hy) (bound hy hx)

end Tsumugi.Real
