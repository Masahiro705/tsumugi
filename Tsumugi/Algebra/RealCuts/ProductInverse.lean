import Tsumugi.Algebra.RealCuts.Product

/-!
# The domain of reciprocation on located reals

For a positive real x the open ray defined by x·q < 1 is a located cut.
For x apart from zero, x·(1/x²) uses that same construction without having
to select a sign. Merely ruling out equality with zero requires a separate
principle to give the conventional field interface.
-/

namespace Tsumugi.RealCut.LocatedCut

variable {x y z : Real}

/-- The sign is known in Prop. No test of equality is needed. -/
def Apart (x : Real) : Prop := 0 < x ∨ x < 0

theorem Apart.ne_zero (h : Apart x) : x ≠ 0 := by
  rintro rfl
  exact h.elim (lt_irrefl 0) (lt_irrefl 0)

theorem apart_of_ne_zero (em : EM) (h : x ≠ 0) : Apart x := by
  apply em.byContradiction
  intro k
  exact h (le_antisymm (le_of_not_lt (fun t => k (.inl t)))
    (le_of_not_lt (fun t => k (.inr t))))

theorem Apart.sq_pos (h : Apart x) : 0 < x*x := by
  rcases h with h | h
  · exact mul_pos h h
  · have k := (add_lt_add_left (-x)).mpr h
    rw [neg_add_cancel, add_zero] at k
    have p := mul_pos k k
    rwa [neg_mul, mul_neg, neg_neg] at p

theorem lt_cotransitive (h : x < y) (z : Real) : x < z ∨ z < y := by
  obtain ⟨p,hp,hq⟩ := h
  obtain ⟨q,k,l⟩ := y.val.rounded hq
  exact (z.2 p q l).imp (fun e => ⟨p,hp,e⟩) (fun e => ⟨q,e,k⟩)

private theorem rat_div {a b : Rational} (ha : 0 < a) (hb : 0 < b) :
    ∃ r, 0 < r ∧ a*r = b := by
  let r := quotient b a (Ne.symm (Rational.lt_iff.mp ha).2)
  have eq := (quotient_eq_iff b a (Ne.symm (Rational.lt_iff.mp ha).2) r).mp rfl
  refine ⟨r,fun h => ?_,eq⟩
  have k := Rational.mul_le_mul_of_nonneg_left h (Rational.lt_iff.mp ha).1
  rw [mul_zero,eq] at k
  exact hb k

/-- A positive increment sufficiently small for multiplication by x. -/
theorem exists_pos_mul_step (hx : 0 < x) (h : y < z) : ∃ e : Real, 0 < e ∧ y + x*e < z := by
  obtain ⟨n,hn⟩ := RealCut.exists_int_gt x.val
  have hu : x < ofRat (Rational.ofInt n) := hn
  have t := (add_lt_add_left (-y)).mpr h
  rw [neg_add_cancel] at t
  obtain ⟨b,hb,k⟩ := exists_rat_between t
  obtain ⟨r,hr,eq⟩ := rat_div (ofRat_lt.mp (lt_trans hx hu)) (ofRat_lt.mp hb)
  have he := ofRat_lt.mpr hr
  refine ⟨ofRat r,he,?_⟩
  have s := mul_lt_mul_of_pos_left hu he
  rw [mul_comm, mul_comm _ (ofRat (Rational.ofInt n)), ← ofRat_mul, eq] at s
  have u := (add_lt_add_left y).mpr (lt_trans s k)
  rwa [← add_assoc, add_neg_cancel, zero_add] at u

theorem zero_lt_one : (0 : Real) < 1 := ofRat_lt.mpr (by decide)

namespace Recip

private theorem higher (hx : 0 < x) (h : x*y < z) :
    ∃ r : Rational, y < ofRat r ∧ x * ofRat r < z := by
  obtain ⟨e,he,k⟩ := exists_pos_mul_step hx h
  rw [← mul_add] at k
  have t := (add_lt_add_left y).mpr he
  rw [add_zero] at t
  obtain ⟨r,hr,u⟩ := exists_rat_between t
  exact ⟨r,hr,lt_trans (mul_lt_mul_of_pos_left u hx) k⟩

private theorem lower (hx : 0 < x) (h : z < x*y) :
    ∃ r : Rational, ofRat r < y ∧ z < x * ofRat r := by
  obtain ⟨e,he,k⟩ := exists_pos_mul_step hx h
  have s := (add_lt_add_right (-(x*e))).mpr k
  rw [add_assoc,add_neg_cancel,add_zero,← mul_neg,← mul_add] at s
  have t := (add_lt_add_left (-e)).mpr he
  rw [add_zero,neg_add_cancel] at t
  have v := (add_lt_add_left y).mpr t
  rw [add_zero] at v
  obtain ⟨r,u,hr⟩ := exists_rat_between v
  exact ⟨r,hr,lt_trans s (mul_lt_mul_of_pos_left u hx)⟩

private def ray (x : Real) (hx : 0 < x) : RealCut where
  lower p := x * ofRat p < 1
  inhabited := ⟨0, by rw [ofRat_zero,mul_zero]; exact zero_lt_one⟩
  proper := by
    obtain ⟨a,ha,k⟩ := exists_rat_between hx
    obtain ⟨r,hr,eq⟩ := rat_div (ofRat_lt.mp ha) (by decide : (0 : Rational) < 1)
    have e := mul_lt_mul_of_pos_left k (ofRat_lt.mpr hr)
    rw [mul_comm, ← ofRat_mul, eq, mul_comm _ x] at e
    exact ⟨r,fun h => lt_irrefl _ (lt_trans e h)⟩
  downward h k := lt_trans (mul_lt_mul_of_pos_left (ofRat_lt.mpr h) hx) k
  rounded := by
    intro p h
    obtain ⟨q,hq,k⟩ := higher hx h
    exact ⟨q,k,ofRat_lt.mp hq⟩

private def positive (x : Real) (hx : 0 < x) : Real :=
  ⟨ray x hx, fun _ _ h => (lt_cotransitive (mul_lt_mul_of_pos_left (ofRat_lt.mpr h) hx) 1).imp_right
    (fun t k => lt_irrefl _ (lt_trans t k))⟩

private theorem mul_positive (x : Real) (hx : 0 < x) : x * positive x hx = 1 := by
  apply le_antisymm
  · apply le_of_not_lt
    intro h
    obtain ⟨r,hr,k⟩ := lower hx h
    have e : x * ofRat r < 1 := ofRat_lt_iff_mem.mp hr
    exact lt_irrefl _ (lt_trans k e)
  · apply le_of_not_lt
    intro h
    obtain ⟨r,hr,k⟩ := higher hx h
    have e : ofRat r < positive x hx := ofRat_lt_iff_mem.mpr k
    exact lt_irrefl _ (lt_trans hr e)

end Recip

def inv (x : Real) (h : Apart x) : Real := x * Recip.positive (x*x) h.sq_pos

theorem mul_inv (x : Real) (h : Apart x) : x * inv x h = 1 := by
  rw [inv, ← mul_assoc, Recip.mul_positive]

@[instance_reducible] def field (em : EM) : Field Real where
  toCommRing := commRing
  zero_ne_one := zero_ne_one
  inv x h := inv x (apart_of_ne_zero em h)
  mul_inv_cancel x h := mul_inv x (apart_of_ne_zero em h)

namespace Recip

private theorem of_pos_part {a b : Real} (h : 0 < posPart a * posPart b) : 0 < a := by
  have k := (ofRat_lt_iff_mem (p := 0)).mp h
  unfold posPart at k
  rw [val_mul_of_nonneg (le_sup2_right a 0) (le_sup2_right b 0)] at k
  obtain ⟨r,s,hr,_,t⟩ := ConeProduct.mem.mp k
  have m : 0 < r := Rational.lt_iff.mpr ⟨hr.1, by
    intro e
    rw [← e,zero_mul] at t
    exact Rational.lt_irrefl _ t⟩
  exact ofRat_lt_iff_mem.mpr ((hr.2 m).resolve_right (Rational.lt_irrefl _))

private theorem expand (a b c d : Real) :
    (a + -b) * (c + -d) + (a*d + b*c) = a*c + b*d := by
  rw [mul_add, add_mul, add_mul, neg_mul, neg_mul, mul_neg, mul_neg, neg_neg,
    add_comm (-(a*d)) (b*d), add_add_add_comm (a*c),
    add_comm (-(b*c)), ← neg_add, add_assoc, neg_add_cancel, add_zero]

private theorem bound (x y : Real) :
    x*y ≤ posPart x * posPart y + posPart (-x) * posPart (-y) := by
  have e := expand (posPart x) (posPart (-x)) (posPart y) (posPart (-y))
  rw [posPart_sub, posPart_sub] at e
  rw [← e]
  have u := add_mono (mul_nonneg (le_sup2_right x 0) (le_sup2_right (-y) 0))
    (mul_nonneg (le_sup2_right (-x) 0) (le_sup2_right y 0))
  rw [zero_add] at u
  have t := (add_le_add_left (x*y)).mpr u
  rwa [add_zero] at t

end Recip

theorem apart_of_mul_pos (h : 0 < x*y) : Apart x := by
  have k := lt_of_lt_of_le h (Recip.bound x y)
  rcases lt_cotransitive k (posPart x * posPart y) with a | b
  · exact .inl (Recip.of_pos_part a)
  · have c : 0 < posPart (-x) * posPart (-y) := (add_lt_add_left (posPart x * posPart y)).mp
      (show posPart x * posPart y + 0 < _ by rw [add_zero]; exact b)
    have d := (add_lt_add_left x).mpr (Recip.of_pos_part c)
    rw [add_zero,add_neg_cancel] at d
    exact .inr d

theorem apart_iff_exists_inv : Apart x ↔ ∃ y, x*y = 1 := by
  refine ⟨fun h => ⟨_,mul_inv x h⟩, ?_⟩
  rintro ⟨y,e⟩
  exact apart_of_mul_pos (y := y) (by rw [e]; exact zero_lt_one)

/-- Invertibility on exactly the apartness domain. -/
def reciprocal : PartialMap Real Real where
  Defined := Apart
  eval := inv

theorem reciprocal_graph : reciprocal.Graph x y ↔ x*y = 1 := by
  constructor
  · rintro ⟨h,rfl⟩
    exact mul_inv x h
  · intro k
    have h := apart_iff_exists_inv.mpr ⟨y,k⟩
    refine ⟨h, ?_⟩
    change inv x h = y
    calc
      _ = inv x h * (x*y) := by rw [k, mul_one]
      _ = _ := by rw [← mul_assoc, mul_comm _ x, mul_inv, one_mul]

theorem isField_iff : IsField Real ↔ ∀ x : Real, x ≠ 0 → Apart x :=
  ⟨fun h x hx => apart_iff_exists_inv.mpr (h.exists_inv x hx),
    fun h => {exists_inv := fun x hx => apart_iff_exists_inv.mp (h x hx)}⟩

end Tsumugi.RealCut.LocatedCut
