import Tsumugi.Algebra.Numbers.Order
import Tsumugi.Logic.ExcludedMiddle

/-!
# Dedekind lower cuts

A cut is a nonempty, proper lower set of rationals with no greatest
element. Inclusion is the non-strict order. Strict comparison supplies a
rational separating the cuts. Neither comparison is declared decidable.
Classically all cuts are located. We keep that property separate so that
the union construction of suprema works without a logical oracle.
-/

namespace Tsumugi

namespace Rational

theorem lt_of_lt_of_le {x y z : Rational} (h : x < y) (k : y ≤ z) : x < z :=
  fun e => h (le_trans k e)

theorem lt_of_le_of_lt {x y z : Rational} (h : x ≤ y) (k : y < z) : x < z :=
  fun e => k (le_trans e h)

theorem lt_trans {x y z : Rational} (h : x < y) (k : y < z) : x < z :=
  lt_of_lt_of_le h (lt_iff.mp k).1

theorem lt_irrefl (x : Rational) : ¬ x < x := fun e => e (le_refl x)

theorem le_of_not_lt {x y : Rational} (h : ¬ x < y) : y ≤ x :=
  Decidable.not_not.mp h

theorem add_lt_add_right {x y : Rational} (z : Rational) : x+z < y+z ↔ x < y := by
  rw [add_comm x, add_comm y, add_lt_add_left]

theorem add_lt_add {w x y z : Rational} (h : w < x) (k : y < z) : w+y < x+z :=
  lt_trans ((add_lt_add_right y).mpr h) ((add_lt_add_left x).mpr k)

theorem neg_lt_neg {x y : Rational} : -x < -y ↔ y < x := by
  rw [← add_lt_add_left (x+y), add_comm x y, add_assoc, add_neg_cancel, add_zero,
    add_comm y x, add_assoc, add_neg_cancel, add_zero]

theorem exists_lt (x : Rational) : ∃ y, y < x := by
  obtain ⟨n, hn⟩ := exists_int_gt (-x)
  have e := neg_lt_neg.mpr hn
  rw [neg_neg] at e
  exact ⟨_, e⟩

end Rational

structure RealCut where
  lower : Rational → Prop
  inhabited : ∃ p, lower p
  proper : ∃ p, ¬ lower p
  downward : ∀ {p q}, p < q → lower q → lower p
  rounded : ∀ {p}, lower p → ∃ q, lower q ∧ p < q

namespace RealCut

instance : Membership Rational RealCut := ⟨RealCut.lower⟩
instance : LE RealCut := ⟨fun x y => ∀ ⦃p : Rational⦄, p ∈ x → p ∈ y⟩
instance : LT RealCut := ⟨fun x y => ∃ p : Rational, p ∉ x ∧ p ∈ y⟩

variable {x y z : RealCut} {p q : Rational}

theorem ext (h : ∀ r : Rational, r ∈ x ↔ r ∈ y) : x = y := by
  have e : x.lower = y.lower := funext fun r => propext (h r)
  cases x
  cases y
  cases e
  rfl

theorem downward_le (x : RealCut) (h : p ≤ q) (k : q ∈ x) : p ∈ x := by
  obtain ⟨_, hr, hqr⟩ := x.rounded k
  exact x.downward (Rational.lt_of_le_of_lt h hqr) hr

theorem separated (x : RealCut) (h : p ∈ x) (k : q ∉ x) : p < q :=
  fun he => k (x.downward_le he h)

theorem le_refl (x : RealCut) : x ≤ x := fun _ h => h

theorem le_trans (h : x ≤ y) (k : y ≤ z) : x ≤ z := fun _ e => k (h e)

theorem le_antisymm (h : x ≤ y) (k : y ≤ x) : x = y := ext fun _ => ⟨fun e => h e, fun e => k e⟩

theorem lt_irrefl (x : RealCut) : ¬ x < x := fun ⟨_, h, k⟩ => h k

theorem le_of_lt (h : x < y) : x ≤ y := by
  obtain ⟨_, hp, hq⟩ := h
  exact fun _ hx => y.downward (x.separated hx hp) hq

theorem lt_trans (h : x < y) (k : y < z) : x < z := by
  obtain ⟨q, hq, hy⟩ := h
  exact ⟨q, hq, le_of_lt k hy⟩

theorem lt_iff_not_ge (em : EM) : x < y ↔ ¬ y ≤ x := by
  constructor
  · exact fun ⟨_, hn, hp⟩ e => hn (e hp)
  · intro h
    apply em.byContradiction
    intro hn
    exact h (fun q hq => em.byContradiction fun k => hn ⟨q, k, hq⟩)

theorem le_total (em : EM) (x y : RealCut) : x ≤ y ∨ y ≤ x :=
  (em (x ≤ y)).imp_right (fun h => le_of_lt ((lt_iff_not_ge em).mpr h))

/-- A local alternative to assuming excluded middle for all propositions. -/
def Located (x : RealCut) : Prop :=
  ∀ p q : Rational, p < q → p ∈ x ∨ q ∉ x

theorem located (em : EM) (x : RealCut) : x.Located :=
  fun p _ h => (em (p ∈ x)).imp_right (fun hp hq => hp (x.downward h hq))

/-- A rational is represented by the open lower ray below it. -/
def ofRat (a : Rational) : RealCut where
  lower p := p < a
  inhabited := Rational.exists_lt a
  proper := ⟨a, Rational.lt_irrefl a⟩
  downward h k := Rational.lt_trans h k
  rounded h := ⟨_, (Rational.midpoint_between h).2, (Rational.midpoint_between h).1⟩

theorem mem_ofRat : p ∈ ofRat q ↔ p < q := Iff.rfl

theorem located_ofRat (a : Rational) : (ofRat a).Located := by
  intro p q hpq
  by_cases h : p < a
  · exact .inl h
  · exact .inr (fun k => h (Rational.lt_trans hpq k))

theorem ofRat_lt_iff_mem : ofRat p < x ↔ p ∈ x :=
  ⟨fun ⟨_, hn, h⟩ => x.downward_le (Rational.le_of_not_lt hn) h,
   fun h => ⟨p, Rational.lt_irrefl p, h⟩⟩

theorem ofRat_lt : ofRat p < ofRat q ↔ p < q := ofRat_lt_iff_mem

theorem ofRat_le : ofRat p ≤ ofRat q ↔ p ≤ q := by
  constructor
  · intro h
    apply Rational.le_of_not_lt
    intro k
    exact Rational.lt_irrefl q (h (mem_ofRat.mpr k))
  · exact fun h _ k => Rational.lt_of_lt_of_le k h

theorem ofRat_inj : ofRat p = ofRat q ↔ p = q :=
  ⟨fun h => Rational.le_antisymm (ofRat_le.mp (h ▸ le_refl _)) (ofRat_le.mp (h ▸ le_refl _)),
   congrArg ofRat⟩

theorem exists_rat_between (h : x < y) : ∃ q, x < ofRat q ∧ ofRat q < y := by
  obtain ⟨p, hp, hy⟩ := h
  obtain ⟨q, hq, lt⟩ := y.rounded hy
  exact ⟨q, ⟨p, hp, lt⟩, ofRat_lt_iff_mem.mpr hq⟩

theorem exists_lt (x : RealCut) : ∃ y, y < x := by
  obtain ⟨p, hp⟩ := x.inhabited
  exact ⟨ofRat p, ofRat_lt_iff_mem.mpr hp⟩

theorem exists_int_gt (x : RealCut) : ∃ n, x < ofRat (Rational.ofInt n) := by
  obtain ⟨p, hp⟩ := x.proper
  obtain ⟨n, hn⟩ := Rational.exists_int_gt p
  exact ⟨n, p, hp, hn⟩

end RealCut
end Tsumugi
