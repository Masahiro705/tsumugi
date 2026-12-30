import Tsumugi.Logic.Choice
import Tsumugi.Analysis.RealTopology
import Tsumugi.Algebra.Real
import Tsumugi.Algebra.RealCuts.Sup

/-!
# Which increasing real sequences converge?

A bounded inhabited family of located cuts has a union in the space of
lower cuts. The union represents a real precisely when each rational gap
can be answered by an element above the lower endpoint or an upper bound
at the higher endpoint. We keep this positive approximation property
separate from the order-theoretic least upper bound.

For an increasing sequence the approximation property describes its limit
exactly. The proofs select no sequence of rational approximants.
-/

namespace Tsumugi.RealCut.LocatedCut
universe u

variable {ι : Sort u} {f : ι → Real} {x y : Real}

/-- A test with a gap, with an actual index in the first alternative. -/
def LocatedAbove (f : ι → Real) : Prop :=
  ∀ p q : Rational, p < q → (∃ i, ofRat p < f i) ∨ ∀ i, f i ≤ ofRat q

def IsLUB (f : ι → Real) (x : Real) : Prop :=
  (∀ i, f i ≤ x) ∧ ∀ y, (∀ i, f i ≤ y) → x ≤ y

/-- A least upper bound which also witnesses approximation from below. -/
def IsSupremum (f : ι → Real) (x : Real) : Prop :=
  (∀ i, f i ≤ x) ∧ ∀ p : Rational, ofRat p < x → ∃ i, ofRat p < f i

theorem IsSupremum.isLUB (h : IsSupremum f x) : IsLUB f x := by
  refine ⟨h.1,fun y hy p hp => ?_⟩
  obtain ⟨i,hi⟩ := h.2 p (ofRat_lt_iff_mem.mpr hp)
  exact hy i (ofRat_lt_iff_mem.mp hi)

theorem IsLUB.unique (h : IsLUB f x) (k : IsLUB f y) : x = y :=
  le_antisymm (h.2 y k.1) (k.2 x h.1)

theorem IsSupremum.nonempty (h : IsSupremum f x) : Nonempty ι := by
  obtain ⟨p,hp⟩ := x.val.inhabited
  obtain ⟨i,_⟩ := h.2 p (ofRat_lt_iff_mem.mpr hp)
  exact ⟨i⟩

theorem IsSupremum.located (h : IsSupremum f x) : LocatedAbove f := by
  intro p q hpq
  exact (x.2 p q hpq).imp (fun k => h.2 p (ofRat_lt_iff_mem.mpr k))
    (fun k i => le_trans (h.1 i) (le_ofRat.mpr k))

/-- Approximate above any real lower threshold, including irrational ones. -/
theorem IsSupremum.lt_iff (h : IsSupremum f x) : y < x ↔ ∃ i, y < f i := by
  constructor
  · intro t
    obtain ⟨p,lo,hi⟩ := exists_rat_between t
    obtain ⟨i,k⟩ := h.2 p hi
    exact ⟨i,lt_trans lo k⟩
  · exact fun ⟨i,k⟩ => lt_of_lt_of_le k (h.1 i)

private def cuts (f : ι → Real) (c : RealCut) : Prop := ∃ i, (f i).val = c

private theorem inhabited (ne : Nonempty ι) : ∃ c, cuts f c :=
  ne.elim fun i => ⟨_,i,rfl⟩

private theorem bounded (hb : ∃ b, ∀ i, f i ≤ b) : ∃ b, RealCut.UpperBound (cuts f) b := by
  obtain ⟨b,h⟩ := hb
  refine ⟨b.val,?_⟩
  rintro _ ⟨i,rfl⟩
  exact h i

private def unionCut (f : ι → Real) (ne : Nonempty ι) (hb : ∃ b, ∀ i, f i ≤ b) : RealCut :=
  RealCut.sup (cuts f) (inhabited ne) (bounded hb)

private theorem mem_union {ne : Nonempty ι} {hb : ∃ b, ∀ i, f i ≤ b} {p : Rational} :
    p ∈ unionCut f ne hb ↔ ∃ i, ofRat p < f i := by
  constructor
  · rintro ⟨_,⟨i,rfl⟩,k⟩
    exact ⟨i,ofRat_lt_iff_mem.mpr k⟩
  · rintro ⟨i,k⟩
    exact ⟨_,⟨i,rfl⟩,ofRat_lt_iff_mem.mp k⟩

def sup (f : ι → Real) (ne : Nonempty ι) (hb : ∃ b, ∀ i, f i ≤ b) (hl : LocatedAbove f) :
    Real :=
  ⟨unionCut f ne hb,by
    intro p q hpq
    exact (hl p q hpq).imp mem_union.mpr (fun h k => by
      obtain ⟨i,t⟩ := mem_union.mp k
      exact lt_irrefl _ (lt_of_lt_of_le t (h i)))⟩

theorem isSupremum_sup (f : ι → Real) (ne : Nonempty ι) (hb : ∃ b, ∀ i, f i ≤ b)
    (hl : LocatedAbove f) : IsSupremum f (sup f ne hb hl) :=
  ⟨fun i _ k => (mem_union (ne := ne) (hb := hb)).mpr ⟨i,ofRat_lt_iff_mem.mpr k⟩,
   fun _ k => (mem_union (ne := ne) (hb := hb)).mp (ofRat_lt_iff_mem.mp k)⟩

def supremum {α : Type u} : PartialMap (α → Real) Real where
  Defined f := Nonempty α ∧ (∃ b, ∀ i, f i ≤ b) ∧ LocatedAbove f
  eval f h := sup f h.1 h.2.1 h.2.2

theorem supremum_graph {α : Type u} {f : α → Real} : supremum.Graph f x ↔ IsSupremum f x := by
  constructor
  · rintro ⟨h,rfl⟩
    exact isSupremum_sup f h.1 h.2.1 h.2.2
  · intro h
    have d : supremum.Defined f := ⟨h.nonempty,⟨_,h.1⟩,h.located⟩
    exact ⟨d,(isSupremum_sup f d.1 d.2.1 d.2.2).isLUB.unique h.isLUB⟩

theorem locatedAbove_of_em (em : EM) (f : ι → Real) : LocatedAbove f := by
  intro p q hpq
  exact (em (∃ i, ofRat p < f i)).imp_right
    (fun h i => le_of_not_lt (fun k => h ⟨i,lt_trans (ofRat_lt.mpr hpq) k⟩))

theorem order_complete (em : EM) (f : ι → Real) (ne : Nonempty ι) (hb : ∃ b, ∀ i, f i ≤ b) :
    HasUnique (IsLUB f) :=
  ⟨⟨_,(isSupremum_sup f ne hb (locatedAbove_of_em em f)).isLUB⟩, fun a b => a.unique b⟩


variable {s : Nat → Real}

/-- Only the upper-bound direction requires monotonicity. -/
theorem exists_gt_of_converges (h : Converges s x) (k : y < x) : ∃ i, y < s i := by
  have t := (add_lt_add_left (-y)).mpr k
  rw [neg_add_cancel] at t
  obtain ⟨d,hd,l⟩ := exists_rat_between t
  obtain ⟨n,hn⟩ := converges_iff.mp h _ (ofRat_lt.mp hd)
  have a := (add_lt_add_left y).mpr l
  rw [← add_assoc,add_neg_cancel,zero_add] at a
  exact ⟨n,(add_lt_add_right _).mp (lt_of_lt_of_le a (hn n (Nat.le_refl _)).2)⟩

def Increasing (s : Nat → Real) : Prop := ∀ ⦃n m : Nat⦄, n ≤ m → s n ≤ s m

theorem converges_iff_supremum (hs : Increasing s) : Converges s x ↔ IsSupremum s x := by
  constructor
  · intro h
    refine ⟨fun i => le_of_forall_error (fun d hd => ?_),fun _ k => exists_gt_of_converges h k⟩
    obtain ⟨n,hn⟩ := converges_iff.mp h d hd
    exact le_trans (hs (Nat.le_max_left i n)) (hn _ (Nat.le_max_right i n)).1
  · intro h
    apply converges_iff.mpr
    intro d hd
    have a := (add_lt_add_left x).mpr (ofRat_lt.mpr hd)
    rw [ofRat_zero,add_zero] at a
    have b := (add_lt_add_right (-ofRat d)).mpr a
    rw [add_assoc,add_neg_cancel,add_zero] at b
    obtain ⟨i,hi⟩ := h.lt_iff.mp b
    refine ⟨i,fun m hm => ⟨le_trans (h.1 m) (le_of_lt a),?_⟩⟩
    have k := (add_le_add_right (ofRat d)).mpr (le_trans (le_of_lt hi) (hs hm))
    rwa [add_assoc,neg_add_cancel,add_zero] at k

theorem monotone_converges_iff (hs : Increasing s) :
    (∃ x, Converges s x) ↔ (∃ b, ∀ n, s n ≤ b) ∧ LocatedAbove s := by
  constructor
  · rintro ⟨x,k⟩
    have h := (converges_iff_supremum hs).mp k
    exact ⟨⟨x,h.1⟩,h.located⟩
  · rintro ⟨hb,hl⟩
    exact ⟨_,(converges_iff_supremum hs).mpr (isSupremum_sup s ⟨0⟩ hb hl)⟩

theorem monotone_convergence (em : EM) (hs : Increasing s) (hb : ∃ b, ∀ n, s n ≤ b) :
    ∃ x, Converges s x :=
  (monotone_converges_iff hs).mpr ⟨hb,locatedAbove_of_em em s⟩


/-- Requiring an approximating supremum for every inhabited bounded family
in Type 0 is equivalent to EM. This statement involves an index witness. -/
theorem all_suprema_iff_em :
    (∀ {α : Type} (g : α → Real), Nonempty α → (∃ b, ∀ i, g i ≤ b) →
      ∃ x, IsSupremum g x) ↔ EM := by
  constructor
  · intro h P
    let S := {r : Real // r = 0 ∨ (P ∧ r = 1)}
    have ne : Nonempty S := ⟨⟨0,.inl rfl⟩⟩
    have hb : ∃ b, ∀ i : S, i.val ≤ b := by
      refine ⟨1,?_⟩
      rintro ⟨_,rfl | ⟨_,rfl⟩⟩
      · exact le_of_lt zero_lt_one
      · exact le_refl _
    obtain ⟨x,hx⟩ := h (fun i : S => i.val) ne hb
    obtain ⟨d,hd,hd'⟩ := Rational.exists_between (by decide : (0 : Rational) < 1)
    rcases hx.located 0 d hd with ⟨i,k⟩ | k
    · left
      change (0 : Real) < i.val at k
      exact (i.2.resolve_left (fun e => by rw [e] at k; exact lt_irrefl _ k)).1
    · right
      intro hp
      exact hd' (ofRat_le.mp (k ⟨1,.inr ⟨hp,rfl⟩⟩))
  · exact fun em _ g ne hb => ⟨_,isSupremum_sup g ne hb (locatedAbove_of_em em g)⟩

end Tsumugi.RealCut.LocatedCut

namespace Tsumugi

/-- Limited principle of omniscience for binary sequences. -/
def LPO : Prop := ∀ b : Nat → Bool, (∃ n, b n = true) ∨ ∀ n, b n = false

namespace RealCut.LocatedCut

/-- Limits are real. Inputs and a bound are rational. -/
def RationalMonotoneConvergence : Prop :=
  ∀ f : Nat → Rational, (∀ ⦃i j⦄, i ≤ j → f i ≤ f j) → (∃ b, ∀ i, f i ≤ b) →
    ∃ x, Converges (fun i => ofRat (f i)) x

def MonotoneConvergence : Prop :=
  ∀ f : Nat → Real, Increasing f → (∃ b, ∀ i, f i ≤ b) → ∃ x, Converges f x

private theorem lift_monotone {f : Nat → Rational} (h : ∀ ⦃i j⦄, i ≤ j → f i ≤ f j) :
    Increasing (fun i => ofRat (f i)) := fun _ _ k => ofRat_le.mpr (h k)

private theorem lift_bound {f : Nat → Rational} (h : ∃ b, ∀ i, f i ≤ b) :
    ∃ b, ∀ i, ofRat (f i) ≤ b :=
  h.elim fun b hb => ⟨ofRat b,fun i => ofRat_le.mpr (hb i)⟩

theorem MonotoneConvergence.rational (h : MonotoneConvergence) : RationalMonotoneConvergence :=
  fun _ hm hb => h _ (lift_monotone hm) (lift_bound hb)

theorem rationalMonotoneConvergence_iff_lpo : RationalMonotoneConvergence ↔ LPO := by
  constructor
  · intro h b
    let f (n : Nat) : Rational := if ∃ k, k ≤ n ∧ b k = true then 1 else 0
    have hb : ∃ u, ∀ n, f n ≤ u := by
      refine ⟨1,fun n => ?_⟩
      unfold f
      split <;> decide
    have hm : ∀ ⦃i j⦄, i ≤ j → f i ≤ f j := by
      intro i j hij
      unfold f
      split
      · next he =>
          obtain ⟨k,hk,hk'⟩ := he
          rw [ite_eq_left (show ∃ m, m ≤ j ∧ b m = true from ⟨k,Nat.le_trans hk hij,hk'⟩)]
          exact Rational.le_refl _
      · split <;> decide
    have t := ((monotone_converges_iff (lift_monotone hm)).mp (h f hm hb)).2
    obtain ⟨d,hd,hd'⟩ := Rational.exists_between (by decide : (0 : Rational) < 1)
    rcases t 0 d hd with ⟨i,k⟩ | k
    · left
      have e := ofRat_lt.mp k
      unfold f at e
      split at e
      · next he => exact he.imp fun _ d => d.2
      · exact False.elim (Rational.lt_irrefl 0 e)
    · right
      intro i
      apply Bool.eq_false_iff.mpr
      intro hi
      have e : f i ≤ d := ofRat_le.mp (k i)
      unfold f at e
      rw [ite_eq_left (show ∃ m, m ≤ i ∧ b m = true from ⟨i,Nat.le_refl i,hi⟩)] at e
      exact hd' e
  · intro h f hm hb
    refine (monotone_converges_iff (lift_monotone hm)).mpr ⟨lift_bound hb,?_⟩
    intro p q hpq
    rcases h (fun i => decide (p < f i)) with ⟨i,k⟩ | k
    · exact .inl ⟨i,ofRat_lt.mpr (decide_eq_true_iff.mp k)⟩
    · exact .inr (fun i => ofRat_le.mpr (Rational.le_of_not_lt fun t =>
        Bool.eq_false_iff.mp (k i) (decide_eq_true_iff.mpr (Rational.lt_trans hpq t))))


theorem MonotoneConvergence.lpo (h : MonotoneConvergence) : LPO :=
  rationalMonotoneConvergence_iff_lpo.mp h.rational

/-- It suffices to choose bits for each single gap. This does not require
choosing a rational approximation scheme for each term. -/
theorem locatedAbove_of_tests {s : Nat → Real} (lpo : LPO)
    (test : ∀ p q : Rational, p < q → ∃ b : Nat → Bool, ∀ i,
      (b i = true → ofRat p < s i) ∧ (b i = false → s i ≤ ofRat q)) :
    LocatedAbove s := by
  intro p q hpq
  obtain ⟨b,h⟩ := test p q hpq
  rcases lpo b with ⟨i,k⟩ | k
  · exact .inl ⟨i,(h i).1 k⟩
  · exact .inr fun i => (h i).2 (k i)

/-- Only countable choice on the two-element type is used. Each bit
records one of the two admissible answers for a fixed rational gap.
This is required only by the proof from LPO to real convergence. -/
theorem monotoneConvergence_iff_lpo (cc : CountableChoiceOn Bool) :
    MonotoneConvergence ↔ LPO := by
  refine ⟨MonotoneConvergence.lpo,fun lpo s hm hb => ?_⟩
  refine (monotone_converges_iff hm).mpr ⟨hb,locatedAbove_of_tests lpo ?_⟩
  intro p q hpq
  refine cc (fun i v => (v = true → ofRat p < s i) ∧ (v = false → s i ≤ ofRat q)) (fun i => ?_)
  rcases (s i).2 p q hpq with h | h
  · exact ⟨true,fun _ => ofRat_lt_iff_mem.mpr h,fun e => Bool.noConfusion e⟩
  · exact ⟨false,fun e => Bool.noConfusion e,fun _ => le_ofRat.mpr h⟩

end RealCut.LocatedCut
