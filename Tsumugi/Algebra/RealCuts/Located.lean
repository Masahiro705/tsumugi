import Tsumugi.Algebra.RealCuts.Add

/-!
# When is a lower cut additively invertible?

The exact condition is locatedness. Every located cut admits arbitrarily
narrow rational brackets by a finite progression argument. Conversely a
witness to additive invertibility yields a locatedness proof. This isolates
the role of excluded middle for the additive group of *all* lower cuts.
-/

namespace Tsumugi.RealCut

private theorem progression (a u d : Rational) (hd : 0 < d) :
    ∃ n : Nat, u < a + d * Rational.ofNat n := by
  have hn := Ne.symm (Rational.lt_iff.mp hd).2
  obtain ⟨m, hm⟩ := Rational.exists_int_gt (quotient (u + -a) d hn)
  have ht := Rational.lt_of_lt_of_le hm (Rational.ofInt_le.mpr (Int.self_le_toNat m))
  have e := Rational.mul_lt_mul_of_pos_left ht hd
  rw [mul_comm d (quotient ..), quotient_mul] at e
  have f := (Rational.add_lt_add_left a).mpr e
  rw [add_comm u, ← add_assoc, add_neg_cancel, zero_add] at f
  exact ⟨m.toNat, f⟩

variable {x y : RealCut}

/-- A located cut has a member whose translate by ε is outside the cut.
Each test uses two *distinct* rationals. No decision about membership at
a single rational is needed. -/
theorem Located.bracket (hx : x.Located) (ε : Rational) (he : 0 < ε) :
    ∃ a : Rational, a ∈ x ∧ a + ε ∉ x := by
  obtain ⟨a, ha⟩ := x.inhabited
  obtain ⟨u, hu⟩ := x.proper
  let d := Rational.midpoint 0 ε
  have hd : 0 < d ∧ d < ε := Rational.midpoint_between he
  obtain ⟨n, hn⟩ := progression a u d hd.1
  have walk (k : Nat) :
      (∃ b : Rational, b ∈ x ∧ b + ε ∉ x) ∨ a + d * Rational.ofNat k ∈ x := by
    induction k with
    | zero =>
      right
      change a + d*0 ∈ x
      rw [mul_zero, add_zero]
      exact ha
    | succ k ih =>
      cases ih with
      | inl h => exact .inl h
      | inr h =>
        let b := a + d * Rational.ofNat k
        cases hx (b+d) (b+ε) ((Rational.add_lt_add_left b).mpr hd.2) with
        | inr gap => exact .inl ⟨b, h, gap⟩
        | inl next =>
          right
          rw [Rational.ofNat_add, mul_add, ← add_assoc, show Rational.ofNat 1 = 1 by rfl,
            mul_one]
          exact next
  exact (walk n).resolve_right (fun h => hu (x.downward hn h))

theorem Located.add_neg_eq (hx : x.Located) : x + -x = 0 := by
  apply le_antisymm (add_neg_le_zero x)
  intro p hp
  have he := Rational.neg_lt_neg.mpr (mem_ofRat.mp hp)
  rw [neg_zero] at he
  obtain ⟨a, ha, hout⟩ := hx.bracket (-p) he
  obtain ⟨b, hb, hab⟩ := x.rounded ha
  have h : p + -b < -(a + -p) := by
    rw [neg_add, neg_neg, add_comm (-a), Rational.add_lt_add_left, Rational.neg_lt_neg]
    exact hab
  exact ⟨b, p + -b, hb, ⟨_, hout, h⟩, by rw [add_comm b, add_assoc, neg_add_cancel, add_zero]⟩

theorem located_of_inverse (h : x+y = 0) : x.Located := by
  intro p q hpq
  have k := (Rational.add_lt_add_right (-q)).mpr hpq
  rw [add_neg_cancel] at k
  have m : p + -q ∈ x+y := by rw [h]; exact k
  obtain ⟨a,b,ha,hb,e⟩ := mem_add.mp m
  by_cases hp : p < a
  · exact .inl (x.downward hp ha)
  · right
    intro hq
    have m' : q+b ∈ x+y := ⟨q,b,hq,hb,rfl⟩
    rw [h] at m'
    have lt : b < -q := (Rational.add_lt_add_left q).mp (by
      rw [add_neg_cancel]
      exact m')
    have l := (Rational.add_lt_add_left a).mpr lt
    rw [e, Rational.add_lt_add_right] at l
    exact hp l

theorem located_iff_add_neg_eq (x : RealCut) : x.Located ↔ x + -x = 0 :=
  ⟨Located.add_neg_eq, located_of_inverse⟩

theorem Located.neg (hx : x.Located) : (-x).Located :=
  located_of_inverse ((add_comm _ _).trans hx.add_neg_eq)

theorem Located.add (hx : x.Located) (hy : y.Located) : (x+y).Located := by
  apply located_of_inverse (y := -x + -y)
  rw [add_add_add_comm, hx.add_neg_eq, hy.add_neg_eq, zero_add]

/-- An opt-in additive group on all cuts. The monoid structure and open
reflection are the same operations as in the constructive development. -/
@[instance_reducible] def additiveGroup (em : EM) : AddCommGroup RealCut where
  neg_add_cancel x := (add_comm _ _).trans (located em x).add_neg_eq

/-- Located cuts carry a constructive additive group. -/
def LocatedCut := {x : RealCut // x.Located}

namespace LocatedCut

def val (x : LocatedCut) : RealCut := x.1

instance : Zero LocatedCut := ⟨⟨0, located_ofRat 0⟩⟩
instance : Add LocatedCut := ⟨fun x y => ⟨x.1 + y.1, x.2.add y.2⟩⟩
instance : Neg LocatedCut := ⟨fun x => ⟨-x.1, x.2.neg⟩⟩

theorem ext {x y : LocatedCut} (h : x.val = y.val) : x = y := Subtype.ext h

instance additiveGroup : AddCommGroup LocatedCut where
  add_assoc x y z := ext (add_assoc x.val y.val z.val)
  add_comm x y := ext (add_comm x.val y.val)
  zero_add x := ext (zero_add x.val)
  neg_add_cancel x := ext ((add_comm _ _).trans x.2.add_neg_eq)

end LocatedCut
end Tsumugi.RealCut
