import Tsumugi.Algebra.RealCuts.ProductInverse

/-!
# Nonnegative square roots

The lower ray of the root contains the negative rationals and the rationals
whose squares are strictly below the radicand. Constructing the ray directly
avoids a sequence of choices or a supremum principle. The domain proof is
mandatory, so no value is assigned at a negative real.
-/

namespace Tsumugi.RealCut.LocatedCut

variable {x y z : Real}

theorem sq_lt_sq (hx : 0 ≤ x) (h : x < y) : x*x < y*y := by
  have a := mul_le_mul_of_nonneg_left (le_of_lt h) hx
  have b := mul_lt_mul_of_pos_left h (lt_of_le_of_lt hx h)
  rw [mul_comm x y] at a
  exact lt_of_le_of_lt a b

theorem sq_le_sq (hx : 0 ≤ x) (h : x ≤ y) : x*x ≤ y*y := by
  have t := mul_le_mul_of_nonneg_left h hx
  rw [mul_comm x y] at t
  exact le_trans t (mul_le_mul_of_nonneg_left h (le_trans hx h))

theorem le_of_sq_le {a b : Real} (hb : 0 ≤ b) (h : a*a ≤ b*b) : a ≤ b :=
  le_of_not_lt fun k => lt_irrefl _ (lt_of_lt_of_le (sq_lt_sq hb k) h)

theorem sq_injective (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x*x = y*y) : x = y :=
  le_antisymm (le_of_sq_le hy (h ▸ le_refl _)) (le_of_sq_le hx (h ▸ le_refl _))

namespace Root

private theorem add_pos (hx : 0 ≤ x) (hy : 0 < y) : 0 < x+y := by
  have h := (add_lt_add_left x).mpr hy
  rw [add_zero] at h
  exact lt_of_le_of_lt hx h

private theorem bounded_step (he : 0 < x) (hy : 0 < y) :
    ∃ d : Real, 0 < d ∧ d ≤ x ∧ d ≤ y := by
  obtain ⟨a,ha,k⟩ := exists_rat_between he
  obtain ⟨b,hb,l⟩ := exists_rat_between hy
  rcases Rational.le_total a b with t | t
  · exact ⟨_,ha,le_of_lt k,le_trans (ofRat_le.mpr t) (le_of_lt l)⟩
  · exact ⟨_,hb,le_trans (ofRat_le.mpr t) (le_of_lt k),le_of_lt l⟩

private theorem expand (a d : Real) : (a+d)*(a+d) = a*a + (a+a+d)*d := by
  rw [add_mul, mul_add, mul_add, mul_comm d a, add_mul, add_mul, add_assoc, add_assoc]

private theorem higher (hx : 0 ≤ x) (h : x*x < y) :
    ∃ r : Rational, x < ofRat r ∧ ofRat r * ofRat r < y := by
  have hh := add_mono hx hx
  rw [zero_add] at hh
  have hp := add_pos hh zero_lt_one
  obtain ⟨e,he,k⟩ := exists_pos_mul_step hp h
  obtain ⟨d,hd,l,u⟩ := bounded_step he zero_lt_one
  have t := mul_le_mul_of_nonneg_left ((add_le_add_left (x+x)).mpr u) (le_of_lt hd)
  rw [mul_comm, mul_comm d] at t
  have v := le_trans t (mul_le_mul_of_nonneg_left l (le_of_lt hp))
  have b := lt_of_le_of_lt ((add_le_add_left (x*x)).mpr v) k
  rw [← expand] at b
  have w := (add_lt_add_left x).mpr hd
  rw [add_zero] at w
  obtain ⟨r,hr,m⟩ := exists_rat_between w
  exact ⟨r,hr,lt_trans (sq_lt_sq (le_trans hx (le_of_lt hr)) m) b⟩


private theorem lower (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y < x*x) :
    ∃ r : Rational, 0 ≤ ofRat r ∧ ofRat r < x ∧ y < ofRat r * ofRat r := by
  have hp : 0 < x := (apart_of_mul_pos (lt_of_le_of_lt hy h)).resolve_right
    (fun t => lt_irrefl _ (lt_of_le_of_lt hx t))
  obtain ⟨e,he,k⟩ := exists_pos_mul_step (add_pos hx hp) h
  obtain ⟨d,hd,l,u⟩ := bounded_step he hp
  have v := mul_le_mul_of_nonneg_left l (le_of_lt (add_pos hx hp))
  have b := lt_of_le_of_lt ((add_le_add_left y).mpr v) k
  have s := (add_lt_add_right (-((x+x)*d))).mpr b
  rw [add_assoc,add_neg_cancel,add_zero] at s
  have j := (add_le_add_left (x*x + -((x+x)*d))).mpr (sq_nonneg d)
  have eq : (x + -d)*(x + -d) = x*x + -((x+x)*d) + d*d := by
    rw [expand, add_mul, mul_neg, neg_mul, mul_neg, neg_neg, add_assoc]
  rw [add_zero, ← eq] at j
  have m := (add_le_add_right (-d)).mpr u
  rw [add_neg_cancel] at m
  have t := (add_lt_add_left (-d)).mpr hd
  rw [add_zero,neg_add_cancel] at t
  have w := (add_lt_add_left x).mpr t
  rw [add_zero] at w
  obtain ⟨r,i,o⟩ := exists_rat_between w
  exact ⟨r,le_trans m (le_of_lt i),o,lt_trans (lt_of_lt_of_le s j) (sq_lt_sq m i)⟩

private def ray (x : Real) : RealCut where
  lower p := p < 0 ∨ ofRat p * ofRat p < x
  inhabited := by
    obtain ⟨p,hp⟩ := Rational.exists_lt 0
    exact ⟨p, .inl hp⟩
  proper := by
    obtain ⟨a,ha⟩ := (sup2 x 1).val.proper
    have u := le_ofRat.mpr ha
    have h := le_trans (le_sup2_right _ _) u
    have k := le_of_lt (lt_of_lt_of_le zero_lt_one h)
    have t := mul_le_mul_of_nonneg_left h k
    rw [mul_one] at t
    have e := le_trans (le_trans (le_sup2_left _ _) u) t
    exact ⟨a,fun m => m.elim (fun l => l (ofRat_le.mp k))
      (fun l => lt_irrefl _ (lt_of_lt_of_le l e))⟩
  downward := by
    rintro p q h (k | k)
    · exact .inl (Rational.lt_trans h k)
    by_cases hp : p < 0
    · exact .inl hp
    · exact .inr (lt_trans (sq_lt_sq (ofRat_le.mpr (Rational.le_of_not_lt hp))
        (ofRat_lt.mpr h)) k)
  rounded := by
    intro p hp
    by_cases h : p < 0
    · obtain ⟨r,k,t⟩ := Rational.exists_between h
      exact ⟨r,.inl t,k⟩
    · obtain ⟨r,k,t⟩ := higher (ofRat_le.mpr (Rational.le_of_not_lt h)) (hp.resolve_left h)
      exact ⟨r,.inr t,ofRat_lt.mp k⟩

private theorem located (x : Real) : (ray x).Located := by
  intro p q h
  by_cases hp : p < 0
  · exact .inl (.inl hp)
  have t := Rational.le_of_not_lt hp
  have k := sq_lt_sq (ofRat_le.mpr t) (ofRat_lt.mpr h)
  rcases lt_cotransitive k x with l | l
  · exact .inl (.inr l)
  · exact .inr (fun v => v.elim (fun m => m (Rational.lt_iff.mp
      (Rational.lt_of_le_of_lt t h)).1) (fun m => lt_irrefl _ (lt_trans l m)))

end Root


/-- Square root as a located cut on the nonnegative domain. -/
def sqrt (x : Real) (_hx : 0 ≤ x) : Real := ⟨Root.ray x, Root.located x⟩

theorem sqrt_nonneg (x : Real) (hx : 0 ≤ x) : 0 ≤ sqrt x hx := fun _ h => .inl h

theorem sqrt_sq (x : Real) (hx : 0 ≤ x) : sqrt x hx * sqrt x hx = x := by
  apply le_antisymm
  · apply le_of_not_lt
    intro h
    obtain ⟨p,hp,t,k⟩ := Root.lower (sqrt_nonneg x hx) hx h
    have v := ofRat_lt_iff_mem.mp t
    exact v.elim (fun l => l (ofRat_le.mp hp)) (fun l => lt_irrefl _ (lt_trans k l))
  · apply le_of_not_lt
    intro h
    obtain ⟨p,hp,t⟩ := Root.higher (sqrt_nonneg x hx) h
    have k : ofRat p < sqrt x hx := ofRat_lt_iff_mem.mpr (.inr t)
    exact lt_irrefl _ (lt_trans hp k)

theorem sqrt_eq_iff (hx : 0 ≤ x) : sqrt x hx = y ↔ 0 ≤ y ∧ y*y = x :=
  ⟨fun h => h ▸ And.intro (sqrt_nonneg x hx) (sqrt_sq x hx),
    fun h => sq_injective (sqrt_nonneg x hx) h.1 ((sqrt_sq x hx).trans h.2.symm)⟩

theorem sqrt_mul_self (hx : 0 ≤ x) : sqrt (x*x) (sq_nonneg x) = x :=
  (sqrt_eq_iff _).mpr ⟨hx,rfl⟩

theorem sqrt_zero : sqrt 0 (le_refl _) = 0 :=
  (sqrt_eq_iff _).mpr ⟨le_refl _,zero_mul _⟩

theorem sqrt_one : sqrt 1 (le_of_lt zero_lt_one) = 1 :=
  (sqrt_eq_iff _).mpr ⟨le_of_lt zero_lt_one,one_mul _⟩

theorem sqrt_mono {hx : 0 ≤ x} {hy : 0 ≤ y} (h : x ≤ y) : sqrt x hx ≤ sqrt y hy :=
  le_of_sq_le (sqrt_nonneg y hy) (by rw [sqrt_sq, sqrt_sq]; exact h)

theorem sqrt_mul (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sqrt (x*y) (mul_nonneg hx hy) = sqrt x hx * sqrt y hy :=
  (sqrt_eq_iff _).mpr ⟨mul_nonneg (sqrt_nonneg _ _) (sqrt_nonneg _ _),
    by rw [mul_mul_mul_comm, sqrt_sq, sqrt_sq]⟩

def squareRoot : PartialMap Real Real where
  Defined x := 0 ≤ x
  eval := sqrt

theorem squareRoot_graph : squareRoot.Graph x y ↔ 0 ≤ y ∧ y*y = x := by
  constructor
  · rintro ⟨h,k⟩
    exact (sqrt_eq_iff h).mp k
  · intro h
    have k : 0 ≤ x := h.2 ▸ sq_nonneg y
    exact ⟨k,(sqrt_eq_iff k).mpr h⟩

end Tsumugi.RealCut.LocatedCut
