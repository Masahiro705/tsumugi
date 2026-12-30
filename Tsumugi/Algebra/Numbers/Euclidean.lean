import Tsumugi.Data.Division

/-!
# Arithmetic as equations with domains

A natural difference exists when the subtrahend fits. The Euclidean
quotient and remainder are characterized in both directions, including when
the divisor is negative. No rule extends the graph to division by zero.
-/

namespace Tsumugi

def natDifference : PartialMap (Nat × Nat) Nat where
  Defined p := p.2 ≤ p.1
  eval p _ := p.1 - p.2

local instance (p : Nat × Nat) : Decidable (natDifference.Defined p) :=
  inferInstanceAs (Decidable (p.2 ≤ p.1))

def natDifference? (a b : Nat) : Option Nat :=
  natDifference.value? (a, b)

theorem natDifference_graph (a b c : Nat) :
    natDifference.Graph (a, b) c ↔ c + b = a := by
  constructor
  · rintro ⟨h, rfl⟩
    exact Nat.sub_add_cancel h
  · intro e
    have h : b ≤ a := e ▸ Nat.le_add_left b c
    exact ⟨h, (Nat.sub_eq_iff_eq_add h).mpr e.symm⟩

theorem natDifference?_eq_some_iff (a b c : Nat) :
    natDifference? a b = some c ↔ c + b = a :=
  (natDifference.value?_eq_some_iff (a, b) c).trans (natDifference_graph a b c)

theorem natDifference?_eq_none_iff (a b : Nat) :
    natDifference? a b = none ↔ a < b :=
  (natDifference.value?_eq_none_iff (a, b)).trans Nat.not_le

namespace Division

theorem natDivMod_graph (a b q r : Nat) :
    natDivMod.Graph (a, b) (q, r) ↔ b*q + r = a ∧ r < b := by
  constructor
  · intro h
    exact (natDivMod_spec a b _ h).2
  · rintro ⟨he, hr⟩
    have hb := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
    have h := (Nat.div_mod_unique hb).mpr ⟨(Nat.add_comm _ _).trans he, hr⟩
    exact ⟨hb, Prod.ext h.1 h.2⟩

theorem intDivMod_graph (a b q r : Int) :
    intDivMod.Graph (a, b) (q, r) ↔ b*q + r = a ∧ 0 ≤ r ∧ r < (b.natAbs : Int) := by
  constructor
  · intro h
    exact (intDivMod_spec a b _ h).2
  · rintro ⟨he, hr, hlt⟩
    have hb := Int.natAbs_pos.mp (Int.ofNat_lt.mp (Int.lt_of_le_of_lt hr hlt))
    have h : a / b = q ∧ a % b = r := by
      cases Int.lt_or_gt_of_ne hb with
      | inl hn =>
        rw [Int.ofNat_natAbs_of_nonpos (Int.le_of_lt hn)] at hlt
        -- Normalize the divisor and quotient together. The positive-divisor
        -- uniqueness lemma avoids the extra choice dependency on Lean 4.37.1.
        have eq : r + (-b)*(-q) = a := by rw [Int.neg_mul_neg, Int.add_comm, he]
        have hpos : a / -b = -q ∧ a % -b = r :=
          (Int.ediv_emod_unique (Int.neg_pos_of_neg hn)).mpr ⟨eq, hr, hlt⟩
        rw [Int.ediv_neg, Int.emod_neg] at hpos
        have hq := congrArg (fun z : Int => -z) hpos.1
        rw [Int.neg_neg, Int.neg_neg] at hq
        exact ⟨hq, hpos.2⟩
      | inr hp =>
        rw [Int.natAbs_of_nonneg (Int.le_of_lt hp)] at hlt
        exact (Int.ediv_emod_unique hp).mpr ⟨(Int.add_comm _ _).trans he, hr, hlt⟩
    exact ⟨hb, Prod.ext h.1 h.2⟩

end Division
end Tsumugi
