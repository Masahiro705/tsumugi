import Tsumugi.Algebra.RealCuts.Basic
import Tsumugi.Algebra.RealCuts.ProductCone
import Tsumugi.Algebra.Numbers.AdjoinI

/-!
# Multiplication of signed located cuts

An additive operation on the nonnegative cone extends to a group
homomorphism. Applying this twice extends the cone product. The definition
uses positive parts, but its value is independent of the presentation as a
difference. In particular it never branches on the sign of a real number.
-/

namespace Tsumugi.RealCut.LocatedCut

namespace Product

private theorem sub_eq_sub {a b c d : LocatedCut} :
    a + -b = c + -d ↔ a + d = c + b := by
  have rearrange (x y z : LocatedCut) : (x + -y) + (y+z) = x+z := by
    rw [add_assoc, neg_add_cancel_left]
  constructor
  · intro h
    rw [← rearrange a b d, h, add_comm b d, rearrange]
  · intro h
    apply add_right_cancel (a := b+d)
    rw [rearrange, add_comm b d, rearrange, h]

private theorem plus {x y : LocatedCut} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x+y :=
  ConeProduct.add_nonneg (y := x.val) (z := y.val) hx hy

private theorem pp (x : LocatedCut) : 0 ≤ posPart x := le_sup2_right x 0

private abbrev OnCone := ∀ x : LocatedCut, 0 ≤ x → LocatedCut

private theorem onCone_congr {f : OnCone} {x y : LocatedCut} {hx : 0 ≤ x} {hy : 0 ≤ y}
    (e : x = y) : f x hx = f y hy := by cases e; rfl

private def PreservesAdd (f : OnCone) : Prop :=
  ∀ (x y : LocatedCut) (hx : 0 ≤ x) (hy : 0 ≤ y), f (x+y) (plus hx hy) = f x hx + f y hy

private def extend (f : OnCone) (x : LocatedCut) : LocatedCut :=
  f (posPart x) (pp x) + -f (posPart (-x)) (pp (-x))

private theorem extend_diff {f : OnCone} (hf : PreservesAdd f) {x y : LocatedCut}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : extend f (x + -y) = f x hx + -f y hy := by
  let z := x + -y
  have h : posPart z + y = x + posPart (-z) := sub_eq_sub.mp (posPart_sub z)
  apply sub_eq_sub.mpr
  rw [← hf, ← hf]
  exact onCone_congr (f := f) h

private theorem extend_agree {f : OnCone} (hf : PreservesAdd f) {x : LocatedCut} (hx : 0 ≤ x) :
    extend f x = f x hx := by
  have hz : f 0 (le_refl _) = 0 := by
    apply add_left_cancel (a := f 0 (le_refl _))
    rw [add_zero, ← hf]
    exact onCone_congr (f := f) (zero_add _)
  have e := extend_diff hf hx (le_refl 0)
  rwa [hz, neg_zero, add_zero, add_zero] at e

private theorem extend_add {f : OnCone} (hf : PreservesAdd f) (x y : LocatedCut) :
    extend f (x+y) = extend f x + extend f y := by
  have e : x + y = (posPart x + posPart y) + -(posPart (-x) + posPart (-y)) := by
    rw [neg_add, add_add_add_comm, posPart_sub, posPart_sub]
  rw [e, extend_diff hf (plus (pp x) (pp y)) (plus (pp (-x)) (pp (-y))),
      hf, hf, neg_add, add_add_add_comm]
  rfl

private def unsigned (x : LocatedCut) (hx : 0 ≤ x) : OnCone := fun y hy =>
  ⟨coneProduct x.val y.val hx hy, ConeProduct.located x.2 y.2⟩

private theorem unsigned_comm {x y : LocatedCut} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    unsigned x hx y hy = unsigned y hy x hx :=
  ext (ConeProduct.comm (x := x.val) (y := y.val) hx hy)

private theorem unsigned_add {x : LocatedCut} (hx : 0 ≤ x) : PreservesAdd (unsigned x hx) :=
  fun y z hy hz => ext (ConeProduct.distrib (x := x.val) (y := y.val) (z := z.val) hx hy hz)

private def scale (y : LocatedCut) : OnCone := fun x hx => extend (unsigned x hx) y

private theorem scale_add (y : LocatedCut) : PreservesAdd (scale y) := by
  intro x z hx hz
  unfold scale extend
  rw [unsigned_comm (plus hx hz) (pp y), unsigned_add (pp y) x z hx hz,
    unsigned_comm (plus hx hz) (pp (-y)), unsigned_add (pp (-y)) x z hx hz,
    unsigned_comm (pp y) hx, unsigned_comm (pp y) hz,
    unsigned_comm (pp (-y)) hx, unsigned_comm (pp (-y)) hz, neg_add, add_add_add_comm]

end Product

open Product

instance : Mul LocatedCut := ⟨fun x y => extend (scale y) x⟩

namespace Product

private theorem agrees {x y : LocatedCut} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*y = unsigned x hx y hy :=
  (extend_agree (scale_add y) hx).trans (extend_agree (unsigned_add hx) hy)

private theorem left_add (x y z : LocatedCut) : (x+y)*z = x*z + y*z :=
  extend_add (scale_add z) x y

private theorem right_add (x y z : LocatedCut) : x*(y+z) = x*y + x*z := by
  change extend (scale (y+z)) x = extend (scale y) x + extend (scale z) x
  unfold extend scale
  rw [extend_add (unsigned_add (pp x)), extend_add (unsigned_add (pp (-x))),
    neg_add, add_add_add_comm]

/-- Agreement on the cone suffices for two additive maps. -/
private theorem by_cone {f g : LocatedCut → LocatedCut}
    (hf : ∀ x y, f (x+y) = f x + f y) (hg : ∀ x y, g (x+y) = g x + g y)
    (h : ∀ x, 0 ≤ x → f x = g x) (x : LocatedCut) : f x = g x := by
  have e : x + posPart (-x) = posPart x := by
    calc
      _ = posPart x + -posPart (-x) + posPart (-x) :=
        congrArg (· + posPart (-x)) (posPart_sub x).symm
      _ = _ := by rw [add_assoc, neg_add_cancel, add_zero]
  apply add_right_cancel (a := f (posPart (-x)))
  rw [← hf, h _ (pp (-x)), ← hg, e, h _ (pp x)]

private theorem comm (x y : LocatedCut) : x*y = y*x := by
  refine by_cone (f := (· * y)) (g := (y * ·))
    (fun a b => left_add a b y) (right_add y) (fun a ha => ?_) x
  refine by_cone (f := (a * ·)) (g := (· * a))
    (right_add a) (fun b c => left_add b c a) (fun b hb => ?_) y
  rw [agrees ha hb, agrees hb ha, unsigned_comm ha hb]

private theorem nonnegative {x y : LocatedCut} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x*y := by
  rw [agrees hx hy]
  exact ConeProduct.nonneg (x := x.val) (y := y.val) hx hy


private theorem cone_congr {x y u v : RealCut} {hx : 0 ≤ x} {hy : 0 ≤ y} {hu : 0 ≤ u}
    {hv : 0 ≤ v} (e : x = u) (f : y = v) : coneProduct x y hx hy = coneProduct u v hu hv := by
  cases e
  cases f
  rfl

private theorem assoc (x y z : LocatedCut) : x*y*z = x*(y*z) := by
  refine by_cone (f := fun a => a*y*z) (g := (· * (y*z)))
    (fun a b => by rw [left_add, left_add]) (fun a b => left_add a b _)
    (fun a ha => ?_) x
  refine by_cone (f := fun b => a*b*z) (g := fun b => a*(b*z))
    (fun u v => by rw [right_add, left_add]) (fun u v => by rw [left_add, right_add])
    (fun b hb => ?_) y
  refine by_cone (f := ((a*b) * ·)) (g := fun c => a*(b*c))
    (right_add _) (fun u v => by rw [right_add, right_add]) (fun c hc => ?_) z
  rw [agrees (nonnegative ha hb) hc, agrees ha (nonnegative hb hc)]
  apply ext
  have h₁ : (a*b).val = coneProduct a.val b.val ha hb := congrArg val (agrees ha hb)
  have h₂ : (b*c).val = coneProduct b.val c.val hb hc := congrArg val (agrees hb hc)
  exact (cone_congr (hx := nonnegative ha hb) (hy := hc) h₁ rfl).trans ((ConeProduct.assoc (x := a.val) (y := b.val) (z := c.val)
      ha hb hc).trans (cone_congr (hu := ha) (hv := nonnegative hb hc) rfl h₂.symm))

private theorem one (x : LocatedCut) : 1*x = x := by
  refine by_cone (f := (1 * ·)) (g := id) (right_add 1) (fun _ _ => rfl) (fun a ha => ?_) x
  have ho : (0 : Real) ≤ 1 := ofRat_le.mpr (by decide)
  rw [agrees ho ha]
  exact ext (ConeProduct.one (x := a.val) ha)

private theorem zero (x : LocatedCut) : 0*x = 0 := by
  have e := left_add 0 0 x
  rw [zero_add] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

end Product

instance commRing : CommRing LocatedCut where
  mul_assoc := Product.assoc
  mul_comm := Product.comm
  add_mul := left_add
  mul_add := right_add
  one_mul := Product.one
  mul_one x := (Product.comm x 1).trans (Product.one x)
  zero_mul := Product.zero
  mul_zero x := (Product.comm x 0).trans (Product.zero x)

instance nontrivial : NontrivialSemiring LocatedCut where
  zero_ne_one h := (by decide : (0 : Rational) ≠ 1) (ofRat_inj.mp h)


variable {x y z : Real}

/-- The restriction to nonnegative reals is exactly the lower-cut product. -/
theorem val_mul_of_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x*y).val = coneProduct x.val y.val hx hy :=
  congrArg val (agrees hx hy)

theorem mul_nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x*y := nonnegative hx hy

theorem mul_pos (hx : 0 < x) (hy : 0 < y) : 0 < x*y := by
  rw [agrees (le_of_lt hx) (le_of_lt hy)]
  exact ConeProduct.pos (x := x.val) (y := y.val)
    (hx := le_of_lt hx) (hy := le_of_lt hy) hx hy

theorem mul_le_mul_of_nonneg_left (h : x ≤ y) (hz : 0 ≤ z) : z*x ≤ z*y := by
  have e := (add_le_add_left (-x)).mpr h
  rw [neg_add_cancel] at e
  have k := mul_nonneg hz e
  rw [mul_add, mul_neg, ← neg_add_cancel (z*x), add_le_add_left] at k
  exact k

theorem mul_lt_mul_of_pos_left (h : x < y) (hz : 0 < z) : z*x < z*y := by
  have e := (add_lt_add_left (-x)).mpr h
  rw [neg_add_cancel] at e
  have k := mul_pos hz e
  rw [mul_add, mul_neg, ← neg_add_cancel (z*x), add_lt_add_left] at k
  exact k

private theorem rat_neg_nonneg {a : Rational} (h : a ≤ 0) : 0 ≤ -a := by
  have e := (Rational.add_le_add_left (-a)).mpr h
  rwa [neg_add_cancel, add_zero] at e

private theorem map_mul_nonneg {a b : Rational} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ofRat (a*b) = ofRat a * ofRat b := by
  rw [agrees (ofRat_le.mpr ha) (ofRat_le.mpr hb)]
  exact ext (ConeProduct.ofRat ha hb).symm

theorem ofRat_mul (a b : Rational) : ofRat (a*b) = ofRat a * ofRat b := by
  have aux {u : Rational} (hu : 0 ≤ u) : ofRat (u*b) = ofRat u * ofRat b := by
    rcases Rational.le_total 0 b with hb | hb
    · exact map_mul_nonneg hu hb
    have t := map_mul_nonneg hu (rat_neg_nonneg hb)
    rw [mul_neg, ofRat_neg, ofRat_neg, mul_neg] at t
    exact (neg_neg _).symm.trans ((congrArg Neg.neg t).trans (neg_neg _))
  rcases Rational.le_total 0 a with ha | ha
  · exact aux ha
  have t := aux (rat_neg_nonneg ha)
  rw [neg_mul, ofRat_neg, ofRat_neg, neg_mul] at t
  exact (neg_neg _).symm.trans ((congrArg Neg.neg t).trans (neg_neg _))


/-- Non-strict order on located cuts is stable, even though comparing cuts
by a disjunction requires more information. -/
theorem le_of_not_lt (h : ¬ x < y) : y ≤ x := by
  intro p hp
  obtain ⟨q,hq,k⟩ := y.val.rounded hp
  exact (x.2 p q k).resolve_right (fun e => h ⟨q,e,hq⟩)

theorem sq_nonneg (a : Real) : 0 ≤ a*a := by
  apply le_of_not_lt
  intro k
  have t : a ≤ 0 := le_of_not_lt (fun h => lt_irrefl _ (lt_trans (mul_pos h h) k))
  have s := neg_antitone t
  rw [neg_zero] at s
  have e := mul_nonneg s s
  rw [neg_mul, mul_neg, neg_neg] at e
  exact lt_irrefl _ (lt_of_le_of_lt e k)

theorem sq_eq_zero_iff (a : Real) : a*a = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply le_antisymm
    · exact le_of_not_lt (fun t => lt_irrefl _ (h ▸ mul_pos t t : (0 : Real) < 0))
    · apply le_of_not_lt
      intro t
      have u := (add_lt_add_left (-a)).mpr t
      rw [neg_add_cancel,add_zero] at u
      have v := mul_pos u u
      rw [neg_mul,mul_neg,neg_neg,h] at v
      exact lt_irrefl _ v
  · rintro rfl
    exact zero_mul _

private theorem eq_zero_of_sum (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y = 0) : x = 0 := by
  have k := (add_le_add_left x).mpr hy
  rw [h, add_zero] at k
  exact le_antisymm k hx

instance anisotropic : AnisotropicSumSquares Real where
  eq_zero {a b} h := ⟨(sq_eq_zero_iff a).mp (eq_zero_of_sum (sq_nonneg a) (sq_nonneg b) h),
    (sq_eq_zero_iff b).mp (eq_zero_of_sum (sq_nonneg b) (sq_nonneg a) ((add_comm _ _).trans h))⟩

end Tsumugi.RealCut.LocatedCut
