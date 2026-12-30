import Tsumugi.Analysis.RealProduct
import Tsumugi.Analysis.CalculusQuotient
import Tsumugi.Algebra.Real

/-!
# Continuity and differentiation of genuine partial reciprocals

For y near x, strict bounds on the reciprocal of x persist after multiplication
by y². This avoids a choice of sign for y or a fabricated value at zero.
-/

namespace Tsumugi
universe u v w

namespace PartialMap
section Operations
variable {α : Type u} {β : Type v} {γ : Type w}

/-- A total input function followed by a partial operation. -/
def after (g : PartialMap β γ) (f : α → β) : PartialMap α γ where
  Defined y := g.Defined (f y)
  eval y := g.eval (f y)

theorem graph_after (g : PartialMap β γ) (f : α → β) (x : α) (z : γ) :
    (g.after f).Graph x z ↔ g.Graph (f x) z := Iff.rfl

/-- A total factor times a partially defined function. The product retains
the full domain condition even when the total factor vanishes. -/
def mulLeft [Mul β] (g : PartialMap α β) (f : α → β) : PartialMap α β where
  Defined := g.Defined
  eval y hy := f y * g.eval y hy

theorem graph_mulLeft [Mul β] (g : PartialMap α β) (f : α → β) (x : α) (z : β) :
    (g.mulLeft f).Graph x z ↔ ∃ y, g.Graph x y ∧ f x * y = z := by
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨_,g.graph_eval x h,rfl⟩
  · rintro ⟨_,⟨h,rfl⟩,rfl⟩
    exact ⟨h,rfl⟩

end Operations

variable {R : Type u} {S : Type v} [Neighborhood R] [Neighborhood S]

/-- The map is defined on a neighborhood of x, and continuous there at x.
For continuity relative to a domain with boundary, this would be stronger
than checking only the points in that domain. -/
def ContinuousAt (f : PartialMap R S) (x : R) (hx : f.Defined x) : Prop :=
  ∀ ⦃p : S → Prop⦄, (nhds (f.eval x hx)).eventually p →
    (nhds x).eventually fun y => ∃ hy : f.Defined y, p (f.eval y hy)

theorem ContinuousAt.eventually_defined {f : PartialMap R S} {x : R} {hx : f.Defined x}
    (h : f.ContinuousAt x hx) : (nhds x).eventually f.Defined :=
  (nhds x).mono (fun _ k => k.elim fun hy _ => hy) (h (nhds _).univ)

/-- Local definedness and the derivative estimate are witnessed together. -/
def HasDerivAt [CommRing R] (f : PartialMap R R) (a x : R) (hx : f.Defined x) : Prop :=
  ∀ ⦃p : R → Prop⦄, (nhds a).eventually p →
    (nhds x).eventually fun y => ∃ hy : f.Defined y, ∃ m,
      p m ∧ f.eval y hy = f.eval x hx + (y + -x)*m

variable [CommRing R] {g : PartialMap R R} {f : R → R} {a b x : R}

/-- A total function that agrees locally with the partial map inherits the
same derivative, whatever it does outside that neighborhood. -/
theorem HasDerivAt.of_graph {hx : g.Defined x} (ha : g.HasDerivAt a x hx)
    (h : (nhds x).eventually fun y => g.Graph y (f y)) :
    Tsumugi.HasDerivAt f a x := by
  intro p hp
  obtain ⟨_,he⟩ := Neighborhood.pure h
  apply Filter.eventually_within.mpr
  refine (nhds x).mono ?_ ((nhds x).inter h (ha hp))
  rintro y ⟨⟨_,ey⟩,_,m,hm,e⟩ _
  exact ⟨m,hm,by rw [← ey, ← he]; exact e⟩

theorem HasDerivAt.unique [Separated R] {hx : g.Defined x}
    (ha : g.HasDerivAt a x hx) (hb : g.HasDerivAt b x hx)
    (h : RegularApproach (fun _ => True) x) : a = b := by
  apply Separated.neighborhoods_inter
  intro p q hp hq
  obtain ⟨y,⟨⟨_,m,hm,e⟩,⟨_,n,hn,k⟩⟩,_,hc⟩ := h.exists_mem ((nhds x).inter (ha hp) (hb hq))
  have he : m = n := hc (add_left_cancel (e.symm.trans k))
  exact ⟨m,hm,he.symm ▸ hn⟩

/-- For a local reciprocal, continuity and the inverse equation suffice to
obtain its derivative, without a field structure on the ambient ring. -/
theorem ContinuousAt.hasDerivAt_reciprocal [ContinuousMul R] [ContinuousNeg R]
    {hx : g.Defined x} (hg : g.ContinuousAt x hx)
    (hinv : ∀ y (hy : g.Defined y), y * g.eval y hy = 1) :
    g.HasDerivAt (-(g.eval x hx * g.eval x hx)) x hx := by
  intro p hp
  obtain ⟨_,_,ht,hr,hm⟩ := ContinuousMul.mul (ContinuousNeg.neg hp)
  refine (nhds x).mono ?_ (hg ht)
  rintro y ⟨hy,ky⟩
  refine ⟨hy, -(g.eval y hy * g.eval x hx), hm _ _ ky (Neighborhood.pure hr), ?_⟩
  have e : y = x + (y + -x)*1 := by rw [mul_one, add_left_comm, add_neg_cancel, add_zero]
  have k := reciprocal_increment e (hinv x hx) (hinv y hy)
  rwa [one_mul] at k

variable [ContinuousAdd R] [ContinuousMul R]

theorem HasDerivAt.continuousAt {hx : g.Defined x} (hg : g.HasDerivAt b x hx) :
    g.ContinuousAt x hx := by
  intro p hp
  have h : (nhds (g.eval x hx + (x + -x) * b)).eventually p := by
    rw [add_neg_cancel, zero_mul, add_zero]
    exact hp
  obtain ⟨_,_,hc,hd,hsum⟩ := ContinuousAdd.add h
  obtain ⟨_,_,he,ha,hprod⟩ := ContinuousMul.mul hd
  have ht := Tendsto.add (tendsto_id (nhds x)) (tendsto_const (nhds x) (-x)) he
  refine (nhds x).mono ?_ ((nhds x).inter ht (hg ha))
  rintro y ⟨hy,ky,m,hm,e⟩
  refine ⟨ky, ?_⟩
  rw [e]
  exact hsum _ _ (Neighborhood.pure hc) (hprod _ _ hy hm)


theorem HasDerivAt.after {h : g.Defined (f x)}
    (hf : Tsumugi.HasDerivAt f a x) (hg : g.HasDerivAt b (f x) h) :
    (g.after f).HasDerivAt (b*a) x h := by
  intro p hp
  obtain ⟨_,_,hb,ha,hprod⟩ := ContinuousMul.mul hp
  have hk := hf.continuousAt (hg hb)
  refine (nhds x).mono ?_ ((nhds x).inter (Filter.eventually_within.mp (hf ha)) hk)
  rintro y ⟨k,hy,n,hn,en⟩
  obtain ⟨m,hm,em⟩ := k trivial
  refine ⟨hy, n*m, hprod _ _ hn hm, en.trans ?_⟩
  rw [em, add_comm (f x), add_assoc, add_neg_cancel, add_zero, mul_assoc, mul_comm m]
  rfl

theorem HasDerivAt.mulLeft {h : g.Defined x}
    (hf : Tsumugi.HasDerivAt f a x) (hg : g.HasDerivAt b x h) :
    (g.mulLeft f).HasDerivAt (a*g.eval x h + f x*b) x h := by
  intro p hp
  obtain ⟨_,_,hl,hr,hsum⟩ := ContinuousAdd.add hp
  obtain ⟨_,_,ha,hg₀,hleft⟩ := ContinuousMul.mul hl
  obtain ⟨_,_,hf₀,hb,hright⟩ := ContinuousMul.mul hr
  refine (nhds x).mono ?_ ((nhds x).inter (Filter.eventually_within.mp (hf ha))
    ((nhds x).inter (hg hb) (hf.continuousAt hf₀)))
  rintro y ⟨k,⟨hy,n,hn,en⟩,hfy⟩
  obtain ⟨m,hm,em⟩ := k trivial
  refine ⟨hy, m*g.eval x h + f y*n, hsum _ _ (hleft _ _ hm (Neighborhood.pure hg₀))
    (hright _ _ hfy hn), ?_⟩
  calc
    f y * g.eval y hy = f y * g.eval x h + (y + -x)*(f y*n) := by
      rw [en, mul_add, mul_left_comm (f y)]
    _ = (f x + (y + -x)*m)*g.eval x h + (y + -x)*(f y*n) :=
      congrArg (fun z => z*g.eval x h + (y + -x)*(f y*n)) em
    _ = _ := by rw [add_mul, mul_assoc, add_assoc, mul_add]; rfl

end PartialMap

namespace RealCut.LocatedCut

variable {x y : Real}

theorem eventually_pos (h : 0 < x) : (nhds x).eventually fun y => 0 < y := by
  obtain ⟨r,hr,hx⟩ := exists_rat_between h
  refine ⟨r, ofRat_lt.mp hr, ?_⟩
  intro y hy
  apply (add_lt_add_right (ofRat r)).mp
  rw [zero_add]
  exact lt_of_lt_of_le hx hy.2

theorem eventually_lt {ι : Type u} {F : Filter ι} {f g : ι → Real}
    (hf : Tendsto f F (nhds x)) (hg : Tendsto g F (nhds y)) (h : x < y) :
    F.eventually fun i => f i < g i := by
  have k := (add_lt_add_right (-x)).mpr h
  rw [add_neg_cancel] at k
  refine F.mono ?_ (Tendsto.add hg (Tendsto.neg hf) (eventually_pos k))
  intro i hi
  apply (add_lt_add_right (-f i)).mp
  rw [add_neg_cancel]
  exact hi

theorem eventually_apart (hx : Apart x) : (nhds x).eventually Apart := by
  have k : 0 < x * inv x hx := by rw [mul_inv]; exact zero_lt_one
  have t := Tendsto.mul (tendsto_id (nhds x)) (tendsto_const (nhds x) (inv x hx))
    (eventually_pos k)
  exact (nhds x).mono (fun _ h => apart_of_mul_pos h) t

private theorem sq_inv_eq (hx : Apart x) : (x*x) * inv x hx = x := by
  rw [mul_assoc, mul_inv, mul_one]

/-- Near x the strict inequalities y²(u−ε) < y < y²(u+ε) hold for u = 1/x.
Cancelling the positive square gives the two desired bounds. -/
theorem continuousAt_reciprocal (hx : Apart x) : reciprocal.ContinuousAt x hx := by
  intro p hp
  obtain ⟨e,he,hp⟩ := eventually_iff.mp hp
  let u := inv x hx
  let r := ofRat e
  have hr : 0 < r := ofRat_lt.mpr he
  have lower : u + -r < u := by
    apply (add_lt_add_right r).mp
    rw [add_assoc, neg_add_cancel, add_zero]
    have a := (add_lt_add_left u).mpr hr
    rwa [add_zero] at a
  have upper := (add_lt_add_left u).mpr hr
  rw [add_zero] at upper
  have lo := mul_lt_mul_of_pos_left lower hx.sq_pos
  have hi := mul_lt_mul_of_pos_left upper hx.sq_pos
  rw [show x*x*u = x from sq_inv_eq hx] at lo hi
  have sq : Tendsto (fun y => y*y) (nhds x) (nhds (x*x)) :=
    Tendsto.mul (tendsto_id _) (tendsto_id _)
  have l := eventually_lt (sq.mul (tendsto_const _ (u + -r))) (tendsto_id _) lo
  have k := eventually_lt (tendsto_id _) (sq.mul (tendsto_const _ (u + r))) hi
  refine (nhds x).mono ?_ ((nhds x).inter (eventually_apart hx) ((nhds x).inter l k))
  rintro y ⟨hy,hl,hk⟩
  refine ⟨hy, hp _ ?_⟩
  change Close e (inv y hy) u
  constructor
  · apply le_of_not_lt
    intro h
    have t := mul_lt_mul_of_pos_left h hy.sq_pos
    rw [sq_inv_eq] at t
    exact lt_irrefl y (lt_trans hk t)
  · apply (add_le_add_right (-r)).mp
    change u + -r ≤ (inv y hy + r) + -r
    rw [add_assoc,add_neg_cancel,add_zero]
    apply le_of_not_lt
    intro h
    have t := mul_lt_mul_of_pos_left h hy.sq_pos
    rw [sq_inv_eq] at t
    exact lt_irrefl y (lt_trans t hl)

theorem hasDerivAt_reciprocal (hx : Apart x) :
    reciprocal.HasDerivAt (-(inv x hx * inv x hx)) x hx :=
  (continuousAt_reciprocal hx).hasDerivAt_reciprocal mul_inv

end RealCut.LocatedCut

namespace Real
open RealCut.LocatedCut

export RealCut.LocatedCut (continuousAt_reciprocal hasDerivAt_reciprocal eventually_apart)

/-- Pointwise division on precisely the domain where the denominator has a
reciprocal. A denominator which vanishes elsewhere is allowed. -/
def divide (f g : Real → Real) : PartialMap Real Real :=
  (reciprocal.after g).mulLeft f

theorem divide_graph (f g : Real → Real) (x q : Real) :
    (divide f g).Graph x q ↔ Apart (g x) ∧ g x * q = f x := by
  constructor
  · rintro ⟨h,rfl⟩
    change Apart (g x) at h
    refine ⟨h,?_⟩
    change g x * (f x * inv (g x) h) = f x
    rw [mul_left_comm, mul_inv, mul_one]
  · rintro ⟨h,k⟩
    refine ⟨h,?_⟩
    change f x * inv (g x) h = q
    rw [← k, mul_comm (g x), mul_assoc, mul_inv, mul_one]

theorem hasDerivAt_divide {f g : Real → Real} {a b x : Real}
    (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) (h : Apart (g x)) :
    (divide f g).HasDerivAt
      (a * inv (g x) h + f x * (-(inv (g x) h * inv (g x) h) * b)) x h :=
  PartialMap.HasDerivAt.mulLeft hf
    (PartialMap.HasDerivAt.after hg (hasDerivAt_reciprocal h))

/-- A locally specified quotient can also be differentiated without any
global assumption on the denominator. -/
theorem hasDerivAt_of_divide_eq {f g q : Real → Real} {a b x : Real}
    (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) (h : Apart (g x))
    (he : (nhds x).eventually fun y => g y * q y = f y) :
    HasDerivAt q (a * inv (g x) h + f x * (-(inv (g x) h * inv (g x) h) * b)) x := by
  apply (hasDerivAt_divide hf hg h).of_graph
  exact (nhds x).mono (fun y k => (divide_graph f g y (q y)).mpr k)
    ((nhds x).inter (hg.continuousAt (eventually_apart h)) he)

theorem divide_zero_undefined (f g : Real → Real) {x : Real} (h : g x = 0) :
    ¬ (divide f g).Defined x :=
  fun k => Apart.ne_zero (x := g x) k h

end Real
end Tsumugi
