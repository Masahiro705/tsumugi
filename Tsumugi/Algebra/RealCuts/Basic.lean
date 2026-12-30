import Tsumugi.Algebra.RealCuts.Located

/-! The located real line. Strict comparison carries a separating rational. -/
namespace Tsumugi
abbrev Real := RealCut.LocatedCut
namespace RealCut.LocatedCut

instance : LE Real := ⟨fun x y => x.val ≤ y.val⟩
instance : LT Real := ⟨fun x y => x.val < y.val⟩
instance : One Real := ⟨⟨1, located_ofRat 1⟩⟩

def ofRat (p : Rational) : Real := ⟨RealCut.ofRat p, located_ofRat p⟩

variable {x y z w : Real} {p q : Rational}

theorem ofRat_zero : ofRat 0 = 0 := rfl
theorem ofRat_one : ofRat 1 = 1 := rfl
theorem ofRat_inj : ofRat p = ofRat q ↔ p = q :=
  ⟨fun h => RealCut.ofRat_inj.mp (congrArg val h), congrArg _⟩
theorem ofRat_le : ofRat p ≤ ofRat q ↔ p ≤ q := RealCut.ofRat_le
theorem ofRat_lt : ofRat p < ofRat q ↔ p < q := RealCut.ofRat_lt
theorem ofRat_add (a b : Rational) : ofRat (a+b) = ofRat a + ofRat b :=
  ext (RealCut.ofRat_add a b)
theorem ofRat_neg (a : Rational) : ofRat (-a) = -ofRat a := ext (RealCut.ofRat_neg a)

theorem le_refl (x : Real) : x ≤ x := RealCut.le_refl _
theorem le_trans (h : x ≤ y) (k : y ≤ z) : x ≤ z := RealCut.le_trans h k
theorem le_antisymm (h : x ≤ y) (k : y ≤ x) : x = y := ext (RealCut.le_antisymm h k)
theorem le_of_lt (h : x < y) : x ≤ y := RealCut.le_of_lt h
theorem lt_irrefl (x : Real) : ¬ x < x := RealCut.lt_irrefl _
theorem lt_of_lt_of_le (h : x < y) (k : y ≤ z) : x < z := by
  obtain ⟨p,hp,hq⟩ := h
  exact ⟨p,hp,k hq⟩
theorem lt_of_le_of_lt (h : x ≤ y) (k : y < z) : x < z := by
  obtain ⟨p,hp,hq⟩ := k
  exact ⟨p,fun e => hp (h e),hq⟩
theorem lt_trans (h : x < y) (k : y < z) : x < z := lt_of_lt_of_le h (le_of_lt k)

theorem ofRat_lt_iff_mem : ofRat p < x ↔ p ∈ x.val := RealCut.ofRat_lt_iff_mem
theorem le_ofRat : x ≤ ofRat p ↔ p ∉ x.val :=
  ⟨fun h k => Rational.lt_irrefl p (h k), fun h _ k => x.val.separated k h⟩

theorem exists_rat_between (h : x < y) : ∃ q, x < ofRat q ∧ ofRat q < y :=
  RealCut.exists_rat_between h

theorem add_mono (h : x ≤ y) (k : z ≤ w) : x+z ≤ y+w := RealCut.add_mono h k
theorem neg_antitone (h : x ≤ y) : -y ≤ -x := RealCut.neg_antitone h

theorem add_le_add_left (z : Real) : z+x ≤ z+y ↔ x ≤ y := by
  refine ⟨fun h => ?_, add_mono (le_refl z)⟩
  have t := add_mono (le_refl (-z)) h
  rwa [neg_add_cancel_left, neg_add_cancel_left] at t

theorem add_le_add_right (z : Real) : x+z ≤ y+z ↔ x ≤ y := by
  rw [add_comm x, add_comm y, add_le_add_left]

private theorem translate_lt (z : Real) (h : x < y) : z+x < z+y := by
  obtain ⟨p,hp,hy⟩ := h
  obtain ⟨q,hq,hpq⟩ := y.val.rounded hy
  have hd := (Rational.add_lt_add_right (-p)).mpr hpq
  rw [add_neg_cancel] at hd
  obtain ⟨a,ha,hb⟩ := z.2.bracket _ hd
  refine ⟨a+q, ?_, a,q,ha,hq,rfl⟩
  rintro ⟨b,c,hzb,hxc,he⟩
  have t := Rational.add_lt_add (z.val.separated hzb hb) (x.val.separated hxc hp)
  rw [he, add_assoc a, add_assoc q, neg_add_cancel, add_zero] at t
  exact Rational.lt_irrefl _ t

theorem add_lt_add_left (z : Real) : z+x < z+y ↔ x < y := by
  refine ⟨fun h => ?_, translate_lt z⟩
  have t := translate_lt (-z) h
  rwa [neg_add_cancel_left, neg_add_cancel_left] at t

theorem add_lt_add_right (z : Real) : x+z < y+z ↔ x < y := by
  rw [add_comm x, add_comm y, add_lt_add_left]

/-- Binary joins need no case distinction on the order of the two cuts. -/
def sup2 (x y : Real) : Real :=
  let c : RealCut := {
    lower := fun p => p ∈ x.val ∨ p ∈ y.val
    inhabited := x.val.inhabited.imp fun _ h => .inl h
    proper := by
      obtain ⟨a,ha⟩ := x.val.proper
      obtain ⟨b,hb⟩ := y.val.proper
      cases Rational.le_total a b with
      | inl h => exact ⟨b,fun e => e.elim (fun k => ha (x.val.downward_le h k)) hb⟩
      | inr h => exact ⟨a,fun e => e.elim ha (fun k => hb (y.val.downward_le h k))⟩
    downward h k := k.imp (x.val.downward h) (y.val.downward h)
    rounded := by
      rintro _ (h|h)
      · exact (x.val.rounded h).imp fun _ t => ⟨.inl t.1,t.2⟩
      · exact (y.val.rounded h).imp fun _ t => ⟨.inr t.1,t.2⟩
  }
  ⟨c, by
    intro a b h
    cases x.2 a b h with
    | inl k => exact .inl (.inl k)
    | inr k =>
      cases y.2 a b h with
      | inl l => exact .inl (.inr l)
      | inr l => exact .inr (fun t => t.elim k l)⟩

theorem le_sup2_left (x y : Real) : x ≤ sup2 x y := fun _ h => .inl h
theorem le_sup2_right (x y : Real) : y ≤ sup2 x y := fun _ h => .inr h
theorem sup2_le (h : x ≤ z) (k : y ≤ z) : sup2 x y ≤ z :=
  fun _ t => t.elim (fun e => h e) (fun e => k e)

def posPart (x : Real) : Real := sup2 x 0

theorem posPart_sub (x : Real) : posPart x + -posPart (-x) = x := by
  apply le_antisymm
  · apply (add_le_add_right (posPart (-x))).mp
    rw [add_assoc, neg_add_cancel, add_zero]
    apply sup2_le
    · have h := add_mono (le_refl x) (le_sup2_right (-x) 0)
      rwa [add_zero] at h
    · have h := add_mono (le_refl x) (le_sup2_left (-x) 0)
      rwa [add_neg_cancel] at h
  · apply (add_le_add_left (-x)).mp
    rw [neg_add_cancel, ← add_assoc]
    apply (add_le_add_right (posPart (-x))).mp
    rw [zero_add, add_assoc, neg_add_cancel, add_zero]
    apply sup2_le
    · have h := add_mono (le_refl (-x)) (le_sup2_right x 0)
      rwa [add_zero] at h
    · have h := add_mono (le_refl (-x)) (le_sup2_left x 0)
      rwa [neg_add_cancel] at h

end RealCut.LocatedCut
end Tsumugi
