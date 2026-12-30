import Tsumugi.Algebra.Module
import Tsumugi.Algebra.RealCuts.Order

/-!
# Tagged divisions with a rational mesh

A division of [a,b] is a finite chain of cells. Each tag lies between its
two endpoints, including either endpoint. Repetitions are harmless and
the empty division is available only on [a,a]. The mesh condition tests
each cell directly, without computing a maximum.

Two properties of the rational scale suffice to produce fine divisions.
Every length has a rational upper bound, and a comparison with two
distinct rational thresholds is available. No trichotomy is required.
-/

namespace Tsumugi.Riemann

universe u v w

/-- An ordered additive group calibrated by rational lengths. -/
class Axis (K : Type u) [AddCommGroup K] [LE K] where
  refl (x : K) : x ≤ x
  trans {x y z : K} : x ≤ y → y ≤ z → x ≤ z
  antisymm {x y : K} : x ≤ y → y ≤ x → x = y
  add {x y z t : K} : x ≤ y → z ≤ t → x+z ≤ y+t
  mark : Rational → K
  mark_add (p q : Rational) : mark (p+q) = mark p + mark q
  mono {p q : Rational} : p ≤ q → mark p ≤ mark q
  bound (x : K) : ∃ q, x ≤ mark q
  locate (x : K) {p q : Rational} : p < q → mark p ≤ x ∨ x ≤ mark q

export Axis (mark)

instance rationalAxis : Axis Rational where
  refl := Rational.le_refl
  trans := Rational.le_trans
  antisymm := Rational.le_antisymm
  add := by
    intro x y z t h k
    apply Rational.le_trans _ ((Rational.add_le_add_left y).mpr k)
    rw [add_comm x, add_comm y]
    exact (Rational.add_le_add_left z).mpr h
  mark := id
  mark_add _ _ := rfl
  mono h := h
  bound x := ⟨x, Rational.le_refl x⟩
  locate x _ _ h :=
    (Rational.le_total _ x).imp_right (fun k => Rational.le_trans k (Rational.lt_iff.mp h).1)

variable {K : Type u} [LE K]

theorem Axis.mark_zero [AddCommGroup K] [Axis K] : (mark 0 : K) = 0 := by
  apply add_left_cancel (a := mark 0)
  rw [← Axis.mark_add, add_zero, add_zero]

inductive Partition : K → K → Type u where
  | nil (a : K) : Partition a a
  | cell {a b c : K} (tag : K) (left : a ≤ tag) (right : tag ≤ b)
      (tail : Partition b c) : Partition a c

namespace Partition

variable {a b c : K}

def append : {x : K} → Partition x b → Partition b c → Partition x c
  | _, .nil _, s => s
  | _, .cell x h k r, s => .cell x h k (r.append s)

section Mesh

variable [AddCommGroup K] [Axis K] {δ ε : Rational}

theorem ordered (r : Partition a b) : a ≤ b := by
  induction r with
  | nil => exact Axis.refl _
  | cell _ h k _ ih => exact Axis.trans h (Axis.trans k ih)

def Fine (δ : Rational) : {x y : K} → Partition x y → Prop
  | _, _, .nil _ => True
  | _, _, .cell (a := x) (b := y) _ _ _ r => y + -x ≤ mark δ ∧ Fine δ r

theorem Fine.mono {r : Partition a b} (h : r.Fine δ) (k : δ ≤ ε) : r.Fine ε := by
  induction r with
  | nil => trivial
  | cell _ _ _ _ ih => exact ⟨Axis.trans h.1 (Axis.mono k), ih h.2⟩

theorem Fine.append {r : Partition a b} {s : Partition b c}
    (h : r.Fine δ) (k : s.Fine δ) : (r.append s).Fine δ := by
  induction r with
  | nil => exact k
  | cell _ _ _ _ ih => exact ⟨h.1, ih h.2 k⟩

private theorem step_bound (q d : Rational) (hd : 0 < d) :
    ∃ n : Nat, q ≤ d * Rational.ofNat n := by
  have hn := Ne.symm (Rational.lt_iff.mp hd).2
  obtain ⟨m, hm⟩ := Rational.exists_int_gt (quotient q d hn)
  have h := Rational.lt_of_lt_of_le hm (Rational.ofInt_le.mpr (Int.self_le_toNat m))
  have e := Rational.mul_lt_mul_of_pos_left h hd
  rw [mul_comm d (quotient ..), quotient_mul] at e
  exact ⟨m.toNat, (Rational.lt_iff.mp e).1⟩

/-- At least one tagged division meets each positive rational mesh
request. Each step finishes or consumes a fixed positive length. -/
theorem exists_fine (hab : a ≤ b) (hδ : 0 < δ) : ∃ r : Partition a b, r.Fine δ := by
  obtain ⟨d, hd, hdδ⟩ := Rational.exists_between hδ
  obtain ⟨q, hq⟩ := Axis.bound (b + -a)
  obtain ⟨n, hn⟩ := step_bound q d hd
  have bound : b ≤ mark (d * Rational.ofNat n) + a := by
    have h := Axis.add (Axis.trans hq (Axis.mono hn)) (Axis.refl a)
    rwa [add_assoc, neg_add_cancel, add_zero] at h
  clear hq hn
  induction n generalizing a with
  | zero =>
    change b ≤ mark (d * 0) + a at bound
    rw [mul_zero, Axis.mark_zero, zero_add] at bound
    cases Axis.antisymm hab bound
    exact ⟨.nil _, trivial⟩
  | succ n ih =>
    rcases Axis.locate (b + -a) hdδ with step | finish
    · have ha : a ≤ mark d + a := by
        have h := Axis.add (Axis.mono (Rational.lt_iff.mp hd).1) (Axis.refl a)
        rwa [Axis.mark_zero, zero_add] at h
      have hb := Axis.add step (Axis.refl a)
      rw [add_assoc b, neg_add_cancel, add_zero] at hb
      rw [Rational.ofNat_add, mul_add, show Rational.ofNat 1 = 1 by rfl,
        mul_one, Axis.mark_add, add_assoc] at bound
      obtain ⟨r, hr⟩ := ih hb bound
      refine ⟨.cell a (Axis.refl a) ha r, ?_, hr⟩
      rw [add_assoc, add_neg_cancel, add_zero]
      exact Axis.mono (Rational.lt_iff.mp hdδ).1
    · exact ⟨.cell a (Axis.refl a) hab (.nil b), finish, trivial⟩

end Mesh

section Sum

variable {V : Type v} [CommRing K] [AddCommMonoid V] [Module K V]

/-- Width acts on the value at the tag. -/
def sum (f : K → V) : {x y : K} → Partition x y → V
  | _, _, .nil _ => 0
  | _, _, .cell (a := x) (b := y) t _ _ r => (y + -x) • f t + sum f r

theorem sum_append (f : K → V) (r : Partition a b) (s : Partition b c) :
    (r.append s).sum f = r.sum f + s.sum f := by
  induction r with
  | nil => exact (zero_add _).symm
  | cell _ _ _ _ ih => rw [append, sum, sum, ih, add_assoc]

theorem sum_const (v : V) (r : Partition a b) :
    r.sum (fun _ => v) = (b + -a) • v := by
  induction r with
  | nil => rw [sum, add_neg_cancel, zero_smul]
  | @cell x y z _ _ _ _ ih =>
    rw [sum, ih, ← add_smul, add_comm (y + -x), add_assoc, neg_add_cancel_left]

theorem sum_add (f g : K → V) (r : Partition a b) :
    r.sum (fun t => f t + g t) = r.sum f + r.sum g := by
  induction r with
  | nil => exact (zero_add _).symm
  | cell _ _ _ _ ih => rw [sum, sum, sum, ih, smul_add, add_add_add_comm]

theorem sum_map {W : Type w} [AddCommMonoid W] [Module K W] (L : V → W)
    (ha : ∀ v w, L (v+w) = L v + L w)
    (hs : ∀ (x : K) v, L (x • v) = x • L v) (f : K → V) (r : Partition a b) :
    r.sum (fun t => L (f t)) = L (r.sum f) := by
  induction r with
  | nil =>
    have h := hs 0 0
    rw [zero_smul,zero_smul] at h
    exact h.symm
  | cell _ _ _ _ ih => rw [sum, sum, ih, ha, hs]

theorem sum_smul (x : K) (f : K → V) (r : Partition a b) :
    r.sum (fun t => x • f t) = x • r.sum f :=
  sum_map (fun v => x • v) (smul_add x)
    (fun y v => by rw [← mul_smul, ← mul_smul, mul_comm]) f r

theorem sum_congr [Axis K] {f g : K → V} (r : Partition a b)
    (h : ∀ x, a ≤ x → x ≤ b → f x = g x) : r.sum f = r.sum g := by
  induction r with
  | nil => rfl
  | cell t h₁ h₂ s ih =>
    rw [sum, sum, h t h₁ (Axis.trans h₂ s.ordered),
      ih (fun x lo hi => h x (Axis.trans h₁ (Axis.trans h₂ lo)) hi)]

theorem sum_same [Axis K] (f : K → V) (r : Partition a a) : r.sum f = 0 := by
  have h := r.sum_congr (g := fun _ => f a) (fun _ l u => congrArg f (Axis.antisymm u l))
  rwa [sum_const, add_neg_cancel, zero_smul] at h

end Sum

end Partition
end Tsumugi.Riemann
