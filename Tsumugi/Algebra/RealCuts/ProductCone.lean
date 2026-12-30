import Tsumugi.Algebra.RealCuts.Located

/-!
# Multiplication on the nonnegative cone of Dedekind cuts

Approximate from below by nonnegative rationals, always allowing zero.
This convention works at a zero factor. Only the locatedness proof needs
located input. No representatives of cuts, comparisons of cuts, or
sequences of rational approximants are chosen.
-/

namespace Tsumugi.RealCut

namespace ConeProduct

variable {a b c d p q : Rational} {x y z : RealCut}

def Below (x : RealCut) (a : Rational) : Prop := 0 ≤ a ∧ ofRat a ≤ x

theorem below_zero (hx : 0 ≤ x) : Below x 0 := ⟨Rational.le_refl _, hx⟩

theorem below_gt (hx : 0 ≤ x) (h : p ∈ x) : ∃ a, Below x a ∧ p < a := by
  by_cases hp : p < 0
  · exact ⟨_, below_zero hx, hp⟩
  obtain ⟨a, ha, k⟩ := x.rounded h
  exact ⟨a, ⟨Rational.le_trans (Rational.le_of_not_lt hp) (Rational.lt_iff.mp k).1,
    le_of_lt (ofRat_lt_iff_mem.mpr ha)⟩, k⟩

theorem Below.le (ha : Below x a) (hb : b ∉ x) : a ≤ b :=
  Rational.le_of_not_lt fun h => hb (ha.2 h)

private theorem prod_le (ha : 0 ≤ a) (hd : 0 ≤ d) (hac : a ≤ c) (hbd : b ≤ d) :
    a*b ≤ c*d := by
  refine Rational.le_trans (Rational.mul_le_mul_of_nonneg_left hbd ha) ?_
  rw [mul_comm a, mul_comm c]
  exact Rational.mul_le_mul_of_nonneg_left hac hd

private theorem pos_prod (ha : 0 < a) (hb : 0 < b) : 0 < a*b := by
  have h := Rational.mul_lt_mul_of_pos_left hb ha
  rwa [mul_zero] at h

private theorem div_lt (ha : 0 < a) (p b : Rational) :
    quotient p a (Ne.symm (Rational.lt_iff.mp ha).2) < b ↔ p < a*b := by
  have eq := (quotient_eq_iff p a (Ne.symm (Rational.lt_iff.mp ha).2) _).mp rfl
  constructor
  · intro h
    have t := Rational.mul_lt_mul_of_pos_left h ha
    rwa [eq] at t
  · intro h k
    have t := Rational.mul_le_mul_of_nonneg_left k (Rational.lt_iff.mp ha).1
    rw [eq] at t
    exact h t

end ConeProduct

open ConeProduct

def coneProduct (x y : RealCut) (hx : 0 ≤ x) (hy : 0 ≤ y) : RealCut where
  lower p := ∃ a b : Rational, Below x a ∧ Below y b ∧ p < a*b
  inhabited := by
    obtain ⟨p,hp⟩ := Rational.exists_lt (0*0)
    exact ⟨p,0,0,below_zero hx,below_zero hy,hp⟩
  proper := by
    obtain ⟨a,ha⟩ := x.proper
    obtain ⟨b,hb⟩ := y.proper
    refine ⟨a*b, ?_⟩
    rintro ⟨c,d,hc,hd,k⟩
    exact k (prod_le hc.1 ((below_zero hy).le hb) (hc.le ha) (hd.le hb))
  downward := by
    rintro p q e ⟨a,b,ha,hb,h⟩
    exact ⟨a,b,ha,hb,Rational.lt_trans e h⟩
  rounded := by
    rintro p ⟨a,b,ha,hb,h⟩
    obtain ⟨q,l,u⟩ := Rational.exists_between h
    exact ⟨q,⟨a,b,ha,hb,u⟩,l⟩

namespace ConeProduct

variable {a b c d p q : Rational} {x y z : RealCut}
variable {hx : 0 ≤ x} {hy : 0 ≤ y} {hz : 0 ≤ z}

theorem mem : p ∈ coneProduct x y hx hy ↔
    ∃ a b : Rational, Below x a ∧ Below y b ∧ p < a*b := Iff.rfl

theorem nonneg (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ coneProduct x y hx hy := by
  intro p hp
  exact ⟨0,0,below_zero hx,below_zero hy, by rw [mul_zero]; exact hp⟩

theorem comm (hx : 0 ≤ x) (hy : 0 ≤ y) : coneProduct x y hx hy = coneProduct y x hy hx := by
  apply ext
  intro p
  constructor <;> rintro ⟨a,b,ha,hb,h⟩ <;>
    exact ⟨b,a,hb,ha, by rw [mul_comm]; exact h⟩

theorem zero (hx : 0 ≤ x) : coneProduct 0 x (le_refl _) hx = 0 := by
  apply le_antisymm _ (nonneg _ _)
  rintro p ⟨a,b,ha,hb,h⟩
  have e := Rational.le_antisymm (ha.le (b := 0) (Rational.lt_irrefl _)) ha.1
  rw [e,zero_mul] at h
  exact h

theorem pos (sx : 0 < x) (sy : 0 < y) : 0 < coneProduct x y hx hy := by
  obtain ⟨a,ha,h⟩ := below_gt hx (ofRat_lt_iff_mem.mp sx)
  obtain ⟨b,hb,k⟩ := below_gt hy (ofRat_lt_iff_mem.mp sy)
  exact ofRat_lt_iff_mem.mpr ⟨a,b,ha,hb,pos_prod h k⟩

theorem Below.prod (ha : Below x a) (hb : Below y b) :
    Below (coneProduct x y hx hy) (a*b) :=
  ⟨Rational.mul_nonneg ha.1 hb.1,fun _ h => ⟨a,b,ha,hb,h⟩⟩


theorem ofRat (ha : 0 ≤ a) (hb : 0 ≤ b) :
    coneProduct (RealCut.ofRat a) (RealCut.ofRat b) (ofRat_le.mpr ha) (ofRat_le.mpr hb) =
      RealCut.ofRat (a*b) := by
  apply le_antisymm
  · rintro p ⟨c,d,hc,hd,k⟩
    exact Rational.lt_of_lt_of_le k
      (prod_le hc.1 hb (ofRat_le.mp hc.2) (ofRat_le.mp hd.2))
  · exact (Below.prod (hx := ofRat_le.mpr ha) (hy := ofRat_le.mpr hb)
      (a := a) (b := b) ⟨ha,le_refl _⟩ ⟨hb,le_refl _⟩).2

theorem one (hx : 0 ≤ x) :
    coneProduct 1 x (ofRat_le.mpr (by decide : (0 : Rational) ≤ 1)) hx = x := by
  apply le_antisymm
  · rintro p ⟨a,b,ha,hb,k⟩
    have h := prod_le ha.1 hb.1 (ofRat_le.mp ha.2) (Rational.le_refl _)
    rw [one_mul] at h
    exact hb.2 (Rational.lt_of_lt_of_le k h)
  · intro p hp
    obtain ⟨b,hb,k⟩ := below_gt hx hp
    exact ⟨1,b,⟨by decide, le_refl _⟩,hb,by rw [one_mul]; exact k⟩

private theorem assoc_le (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    coneProduct x (coneProduct y z hy hz) hx (nonneg hy hz) ≤
      coneProduct (coneProduct x y hx hy) z (nonneg hx hy) hz := by
  rintro p ⟨a,d,ha,hd,h⟩
  by_cases he : a = 0
  · rw [he,zero_mul] at h
    exact nonneg _ _ h
  have hp := Rational.lt_iff.mpr ⟨ha.1,Ne.symm he⟩
  obtain ⟨b,c,hb,hc,k⟩ := mem.mp (hd.2 ((div_lt hp p d).mpr h))
  exact ⟨a*b,c,ha.prod hb,hc,by rw [mul_assoc]; exact (div_lt hp p _).mp k⟩

theorem assoc (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    coneProduct (coneProduct x y hx hy) z (nonneg hx hy) hz =
      coneProduct x (coneProduct y z hy hz) hx (nonneg hy hz) := by
  apply le_antisymm _ (assoc_le hx hy hz)
  rw [comm (nonneg hx hy), comm hx (nonneg hy hz)]
  simp only [comm hx hy, comm hy hz]
  exact assoc_le hz hy hx

theorem add_nonneg (hy : 0 ≤ y) (hz : 0 ≤ z) : 0 ≤ y+z := by
  have k := add_mono hy hz
  rwa [zero_add] at k

theorem Below.sum (ha : Below x a) (hb : Below y b) : Below (x+y) (a+b) := by
  have k := (Rational.add_le_add_left a).mpr hb.1
  rw [add_zero] at k
  exact ⟨Rational.le_trans ha.1 k,by rw [ofRat_add]; exact add_mono ha.2 hb.2⟩

private theorem add_le (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    coneProduct x (y+z) hx (add_nonneg hy hz) ≤
      coneProduct x y hx hy + coneProduct x z hx hz := by
  rintro p ⟨a,d,ha,hd,h⟩
  by_cases he : a = 0
  · rw [he,zero_mul] at h
    exact add_nonneg (nonneg _ _) (nonneg _ _) h
  have hp := Rational.lt_iff.mpr ⟨ha.1,Ne.symm he⟩
  obtain ⟨r,s,hr,hs,e⟩ := mem_add.mp (hd.2 ((div_lt hp p d).mpr h))
  obtain ⟨b,hb,rb⟩ := below_gt hy hr
  obtain ⟨c,hc,sc⟩ := below_gt hz hs
  have k := Rational.add_lt_add rb sc
  rw [e, div_lt hp, mul_add] at k
  exact (Below.sum (Below.prod (hx := hx) (hy := hy) ha hb)
    (Below.prod (hx := hx) (hy := hz) ha hc)).2 k

private theorem le_add (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    coneProduct x y hx hy + coneProduct x z hx hz ≤
      coneProduct x (y+z) hx (add_nonneg hy hz) := by
  rintro _ ⟨r,s,⟨a,b,ha,hb,h⟩,⟨d,c,hd,hc,k⟩,rfl⟩
  have aux (a' : Rational) (ha' : Below x a') (l : a ≤ a') (u : d ≤ a') :
      r+s ∈ coneProduct x (y+z) hx (add_nonneg hy hz) := by
    refine ⟨a',b+c,ha',hb.sum hc,?_⟩
    rw [mul_add]
    exact Rational.add_lt_add
      (Rational.lt_of_lt_of_le h (prod_le ha.1 hb.1 l (Rational.le_refl _)))
      (Rational.lt_of_lt_of_le k (prod_le hd.1 hc.1 u (Rational.le_refl _)))
  rcases Rational.le_total a d with h | h
  · exact aux d hd h (Rational.le_refl _)
  · exact aux a ha (Rational.le_refl _) h

theorem distrib (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    coneProduct x (y+z) hx (add_nonneg hy hz) =
      coneProduct x y hx hy + coneProduct x z hx hz :=
  le_antisymm (add_le hx hy hz) (le_add hx hy hz)


private theorem narrow {u v : Rational} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : p < q) :
    ∃ r : Rational, 0 < r ∧ p + (v+u)*r < q := by
  have h₀ := (Rational.add_le_add_left v).mpr hu
  rw [add_zero] at h₀
  have h₁ := (Rational.add_lt_add_left (v+u)).mpr (by decide : (0 : Rational) < 1)
  rw [add_zero] at h₁
  have hd := Rational.lt_of_le_of_lt (Rational.le_trans hv h₀) h₁
  have hq := (Rational.add_lt_add_right (-p)).mpr h
  rw [add_neg_cancel] at hq
  let r := quotient (q + -p) (v+u+1) (Ne.symm (Rational.lt_iff.mp hd).2)
  have he := (quotient_eq_iff (q + -p) (v+u+1) (Ne.symm (Rational.lt_iff.mp hd).2) r).mp rfl
  have hr : 0 < r := by
    intro hk
    have t := Rational.mul_le_mul_of_nonneg_left hk (Rational.lt_iff.mp hd).1
    rw [mul_zero, he] at t
    exact hq t
  have k := Rational.mul_lt_mul_of_pos_left h₁ hr
  rw [mul_comm r, mul_comm r, he] at k
  have l := (Rational.add_lt_add_left p).mpr k
  rw [add_comm q, ← add_assoc p, add_neg_cancel, zero_add] at l
  exact ⟨r, hr, l⟩

private theorem approx (hx : 0 ≤ x) (lx : x.Located) {r : Rational} (hr : 0 < r) :
    ∃ a, Below x a ∧ a+r ∉ x := by
  obtain ⟨a,ha,k⟩ := lx.bracket r hr
  rcases Rational.le_total 0 a with h | h
  · exact ⟨a,⟨h,le_of_lt (ofRat_lt_iff_mem.mpr ha)⟩,k⟩
  · refine ⟨0,below_zero hx,fun t => k (x.downward_le ?_ t)⟩
    rw [add_comm a, add_comm (0 : Rational), Rational.add_le_add_left]
    exact h

private theorem add_le_add (hab : a ≤ b) (hcd : c ≤ d) : a+c ≤ b+d := by
  refine Rational.le_trans ((Rational.add_le_add_left a).mpr hcd) ?_
  rw [add_comm a,add_comm b,Rational.add_le_add_left]
  exact hab

/-- In the expansion c*d ≤ c*(b+r) ≤ (a+r)*b+u*r we only use bounds
on lower approximations. Thus the error is linear even for a wide bracket. -/
private theorem estimate {r u v : Rational} (hr : 0 ≤ r) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (cu : c ≤ u) (bv : b ≤ v) (ca : c ≤ a+r) (db : d ≤ b+r) :
    c*d ≤ a*b + (v+u)*r := by
  refine Rational.le_trans (Rational.mul_le_mul_of_nonneg_left db hc) ?_
  rw [mul_add,add_mul v,← add_assoc]
  apply add_le_add
  · have k := Rational.mul_le_mul_of_nonneg_left ca hb
    rw [mul_comm b, mul_comm b, add_mul, mul_comm r] at k
    exact Rational.le_trans k ((Rational.add_le_add_left _).mpr
      (prod_le hb hr bv (Rational.le_refl _)))
  · exact prod_le hc hr cu (Rational.le_refl _)

theorem located (lx : x.Located) (ly : y.Located) :
    (coneProduct x y hx hy).Located := by
  intro p q h
  obtain ⟨u,hu⟩ := x.proper
  obtain ⟨v,hv⟩ := y.proper
  obtain ⟨r,hr,k⟩ := narrow ((below_zero hx).le hu) ((below_zero hy).le hv) h
  obtain ⟨a,ha,ea⟩ := approx hx lx hr
  obtain ⟨b,hb,eb⟩ := approx hy ly hr
  by_cases hp : p < a*b
  · exact .inl ⟨a,b,ha,hb,hp⟩
  right
  rintro ⟨c,d,hc,hd,l⟩
  have e := estimate (Rational.lt_iff.mp hr).1 hb.1 hc.1
    (hc.le hu) (hb.le hv) (hc.le ea) (hd.le eb)
  exact l (Rational.le_trans e (Rational.le_trans
    (add_le_add (Rational.le_of_not_lt hp) (Rational.le_refl _)) (Rational.lt_iff.mp k).1))

end ConeProduct
end Tsumugi.RealCut
