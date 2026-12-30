import Tsumugi.Algebra.RealCuts.Order

/-!
# Addition and open reflection of lower cuts

A sum consists of all sums of members. For the negative, reflect the
complement and take its open lower closure. Reflecting the complement by
itself would give a closed endpoint at rational cuts.
-/

namespace Tsumugi.RealCut

private theorem sub_lt {a b c : Rational} : a + -b < c ↔ a < c+b := by
  rw [← Rational.add_lt_add_right b, add_assoc, neg_add_cancel, add_zero]

private theorem sub_add (a b : Rational) : a + -b + b = a := by
  rw [add_assoc, neg_add_cancel, add_zero]

instance : Zero RealCut := ⟨ofRat 0⟩
instance : One RealCut := ⟨ofRat 1⟩

instance : Add RealCut where
  add x y := {
    lower := fun p => ∃ a b : Rational, a ∈ x ∧ b ∈ y ∧ a+b = p
    inhabited := by
      obtain ⟨a,ha⟩ := x.inhabited
      obtain ⟨b,hb⟩ := y.inhabited
      exact ⟨_, a, b, ha, hb, rfl⟩
    proper := by
      obtain ⟨a,ha⟩ := x.proper
      obtain ⟨b,hb⟩ := y.proper
      refine ⟨a+b, ?_⟩
      rintro ⟨c,d,hc,hd,he⟩
      exact (Rational.lt_iff.mp (Rational.add_lt_add
        (x.separated hc ha) (y.separated hd hb))).2 he
    downward := by
      rintro p _ h ⟨a,b,ha,hb,rfl⟩
      exact ⟨_, b, x.downward (sub_lt.mpr h) ha, hb, sub_add p b⟩
    rounded := by
      rintro _ ⟨a,b,ha,hb,rfl⟩
      obtain ⟨c,hc,lt⟩ := x.rounded ha
      exact ⟨_, ⟨c,b,hc,hb,rfl⟩, (Rational.add_lt_add_right b).mpr lt⟩
  }

theorem mem_add {p : Rational} {x y : RealCut} :
    p ∈ x+y ↔ ∃ a b : Rational, a ∈ x ∧ b ∈ y ∧ a+b = p := Iff.rfl

instance additiveMonoid : AddCommMonoid RealCut where
  add_assoc x y z := by
    apply ext
    intro p
    constructor
    · rintro ⟨_, c, ⟨a,b,ha,hb,rfl⟩, hc, rfl⟩
      exact ⟨a, _, ha, ⟨b,c,hb,hc,rfl⟩, (add_assoc a b c).symm⟩
    · rintro ⟨a, _, ha, ⟨b,c,hb,hc,rfl⟩, rfl⟩
      exact ⟨_, c, ⟨a,b,ha,hb,rfl⟩, hc, add_assoc a b c⟩
  add_comm x y := by
    apply ext
    intro p
    constructor <;> rintro ⟨a,b,ha,hb,rfl⟩ <;> exact ⟨b,a,hb,ha,add_comm b a⟩
  zero_add x := by
    apply ext
    intro p
    constructor
    · rintro ⟨a,b,ha,hb,rfl⟩
      have h := (Rational.add_lt_add_right b).mpr (mem_ofRat.mp ha)
      rw [zero_add] at h
      exact x.downward h hb
    · intro hp
      obtain ⟨b,hb,lt⟩ := x.rounded hp
      have e : p + -b < 0 := sub_lt.mpr (by rw [zero_add]; exact lt)
      exact ⟨_, b, e, hb, sub_add p b⟩

theorem add_mono {x y z w : RealCut} (h : x ≤ y) (k : z ≤ w) : x+z ≤ y+w := by
  rintro _ ⟨a,b,ha,hb,rfl⟩
  exact ⟨a,b,h ha,k hb,rfl⟩

theorem ofRat_add (a b : Rational) : ofRat (a+b) = ofRat a + ofRat b := by
  apply ext
  intro q
  constructor
  · intro h
    obtain ⟨c,lo,hi⟩ := Rational.exists_between (sub_lt.mpr (mem_ofRat.mp h))
    have k : q + -c < b := sub_lt.mpr ((add_comm c b) ▸ sub_lt.mp lo)
    exact ⟨c, _, hi, k, (add_comm _ _).trans (sub_add q c)⟩
  · rintro ⟨_,_,h,k,rfl⟩
    exact Rational.add_lt_add h k

instance : Neg RealCut where
  neg x := {
    lower := fun p => ∃ a : Rational, a ∉ x ∧ p < -a
    inhabited := by
      obtain ⟨a,ha⟩ := x.proper
      obtain ⟨b,hb⟩ := Rational.exists_lt (-a)
      exact ⟨b,a,ha,hb⟩
    proper := by
      obtain ⟨a,ha⟩ := x.inhabited
      exact ⟨-a, fun ⟨_,hb,lt⟩ => hb (x.downward (Rational.neg_lt_neg.mp lt) ha)⟩
    downward := by
      rintro _ _ h ⟨a,ha,k⟩
      exact ⟨a,ha,Rational.lt_trans h k⟩
    rounded := by
      rintro _ ⟨a,ha,k⟩
      obtain ⟨b,lo,hi⟩ := Rational.exists_between k
      exact ⟨b, ⟨a,ha,hi⟩, lo⟩
  }

theorem mem_neg {p : Rational} {x : RealCut} :
    p ∈ -x ↔ ∃ a : Rational, a ∉ x ∧ p < -a := Iff.rfl

theorem neg_antitone {x y : RealCut} (h : x ≤ y) : -y ≤ -x := by
  rintro _ ⟨a,ha,k⟩
  exact ⟨a, fun e => ha (h e), k⟩

theorem ofRat_neg (a : Rational) : ofRat (-a) = -ofRat a := by
  apply ext
  intro p
  constructor
  · exact fun h => ⟨a, Rational.lt_irrefl a, h⟩
  · rintro ⟨b,hb,h⟩
    exact Rational.lt_of_lt_of_le h
      (Rational.le_of_not_lt fun k => hb (Rational.neg_lt_neg.mp k))

theorem add_neg_le_zero (x : RealCut) : x + -x ≤ 0 := by
  rintro _ ⟨a,b,ha,⟨c,hc,h⟩,rfl⟩
  have e := Rational.add_lt_add (x.separated ha hc) h
  rw [add_neg_cancel] at e
  exact e

end Tsumugi.RealCut
