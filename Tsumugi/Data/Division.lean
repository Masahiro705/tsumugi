import Tsumugi.Data.PartialMap

/-!
# Euclidean division on its nonzero domain

The result is (quotient, remainder). Both the proof-based and the optional
interface use the same partial map. The remainder is nonnegative even when
the divisor is negative. There is no global instance or change of notation.
-/

namespace Tsumugi.Division

def natDivMod : PartialMap (Nat × Nat) (Nat × Nat) where
  Defined p := 0 < p.2
  eval p _ := (p.1 / p.2, p.1 % p.2)

def intDivMod : PartialMap (Int × Int) (Int × Int) where
  Defined p := p.2 ≠ 0
  eval p _ := (p.1 / p.2, p.1 % p.2)

local instance (p : Nat × Nat) : Decidable (natDivMod.Defined p) :=
  inferInstanceAs (Decidable (0 < p.2))

local instance (p : Int × Int) : Decidable (intDivMod.Defined p) :=
  inferInstanceAs (Decidable (p.2 ≠ 0))

def natDivMod? (a b : Nat) : Option (Nat × Nat) := natDivMod.value? (a, b)

def intDivMod? (a b : Int) : Option (Int × Int) := intDivMod.value? (a, b)

theorem natDivMod?_eq_some_iff (a b : Nat) (qr : Nat × Nat) :
    natDivMod? a b = some qr ↔ natDivMod.Graph (a,b) qr :=
  natDivMod.value?_eq_some_iff _ _

theorem intDivMod?_eq_some_iff (a b : Int) (qr : Int × Int) :
    intDivMod? a b = some qr ↔ intDivMod.Graph (a,b) qr :=
  intDivMod.value?_eq_some_iff _ _

theorem natDivMod?_eq_none_iff (a b : Nat) :
    natDivMod? a b = none ↔ b = 0 :=
  (natDivMod.value?_eq_none_iff (a,b)).trans
    ⟨fun h => Nat.eq_zero_of_not_pos h, fun e h => Nat.ne_of_gt h e⟩

theorem intDivMod?_eq_none_iff (a b : Int) :
    intDivMod? a b = none ↔ b = 0 :=
  (intDivMod.value?_eq_none_iff (a,b)).trans
    ⟨fun h => Decidable.not_not.mp h, fun e h => h e⟩

theorem natDivMod_spec (a b : Nat) (qr : Nat × Nat) (h : natDivMod.Graph (a,b) qr) :
    0 < b ∧ b * qr.1 + qr.2 = a ∧ qr.2 < b := by
  obtain ⟨hb, rfl⟩ := h
  exact ⟨hb, (Nat.add_comm _ _).trans (Nat.mod_add_div a b), Nat.mod_lt _ hb⟩

/-- On the pinned toolchain `Int.emod_lt` uses automation that introduces
choice. Reduce to a positive divisor with `Int.natAbs_eq` instead. -/
theorem emod_lt_abs (a b : Int) (h : b ≠ 0) : a % b < (b.natAbs : Int) := by
  have pos : 0 < (b.natAbs : Int) := Int.ofNat_lt.mpr (Int.natAbs_pos.mpr h)
  have eq : a % b = a % (b.natAbs : Int) := by
    cases Int.natAbs_eq b with
    | inl p => exact congrArg (fun z => a % z) p
    | inr p => exact (congrArg (fun z => a % z) p).trans (Int.emod_neg a _)
  exact eq.symm ▸ Int.emod_lt_of_pos a pos

theorem intDivMod_spec (a b : Int) (qr : Int × Int) (h : intDivMod.Graph (a,b) qr) :
    b ≠ 0 ∧ b * qr.1 + qr.2 = a ∧ 0 ≤ qr.2 ∧ qr.2 < (b.natAbs : Int) := by
  obtain ⟨hb, rfl⟩ := h
  exact ⟨hb, Int.mul_ediv_add_emod a b, Int.emod_nonneg a hb, emod_lt_abs a b hb⟩

/-! ## Exact division

Unlike the Euclidean quotient, exact division is defined only when the
divisor is nonzero and the remainder is zero. The graph is characterized
by multiplication, independently of how the quotient is computed.
-/

/-- Exact natural-number quotient, without rounding or a default value. -/
def natExactDiv : PartialMap (Nat × Nat) Nat where
  Defined p := 0 < p.2 ∧ p.1 % p.2 = 0
  eval p _ := p.1 / p.2

/-- Exact integer quotient, including negative divisors. -/
def intExactDiv : PartialMap (Int × Int) Int where
  Defined p := p.2 ≠ 0 ∧ p.1 % p.2 = 0
  eval p _ := p.1 / p.2

local instance (p : Nat × Nat) : Decidable (natExactDiv.Defined p) :=
  inferInstanceAs (Decidable (0 < p.2 ∧ p.1 % p.2 = 0))

local instance (p : Int × Int) : Decidable (intExactDiv.Defined p) :=
  inferInstanceAs (Decidable (p.2 ≠ 0 ∧ p.1 % p.2 = 0))

def natExactDiv? (a b : Nat) : Option Nat := natExactDiv.value? (a, b)

def intExactDiv? (a b : Int) : Option Int := intExactDiv.value? (a, b)

theorem natExactDiv_graph_iff (a b q : Nat) :
    natExactDiv.Graph (a,b) q ↔ 0 < b ∧ b*q = a := by
  constructor
  · rintro ⟨⟨hb, hr⟩, rfl⟩
    have h := Nat.mod_add_div a b
    rw [show a % b = 0 from hr, Nat.zero_add] at h
    exact ⟨hb, h⟩
  · rintro ⟨hb, rfl⟩
    exact ⟨⟨hb, Nat.mul_mod_right b q⟩, Nat.mul_div_cancel_left q hb⟩

theorem intExactDiv_graph_iff (a b q : Int) :
    intExactDiv.Graph (a,b) q ↔ b ≠ 0 ∧ b*q = a := by
  constructor
  · rintro ⟨⟨hb, hr⟩, rfl⟩
    exact ⟨hb, Int.mul_ediv_cancel_of_emod_eq_zero hr⟩
  · rintro ⟨hb, rfl⟩
    exact ⟨⟨hb, Int.mul_emod_right b q⟩, Int.mul_ediv_cancel_left q hb⟩

theorem natExactDiv?_eq_some_iff (a b q : Nat) :
    natExactDiv? a b = some q ↔ 0 < b ∧ b*q = a :=
  (natExactDiv.value?_eq_some_iff (a,b) q).trans (natExactDiv_graph_iff a b q)

theorem intExactDiv?_eq_some_iff (a b q : Int) :
    intExactDiv? a b = some q ↔ b ≠ 0 ∧ b*q = a :=
  (intExactDiv.value?_eq_some_iff (a,b) q).trans (intExactDiv_graph_iff a b q)

theorem natExactDiv?_eq_none_iff (a b : Nat) :
    natExactDiv? a b = none ↔ b = 0 ∨ a % b ≠ 0 := by
  rw [show natExactDiv? a b = none ↔ ¬ (0 < b ∧ a % b = 0) from
    natExactDiv.value?_eq_none_iff (a,b)]
  constructor
  · intro h
    by_cases hb : 0 < b
    · exact Or.inr (fun hr => h ⟨hb, hr⟩)
    · exact Or.inl (Nat.eq_zero_of_not_pos hb)
  · rintro (hb | hr) ⟨hpos, hrem⟩
    · exact Nat.ne_of_gt hpos hb
    · exact hr hrem

theorem intExactDiv?_eq_none_iff (a b : Int) :
    intExactDiv? a b = none ↔ b = 0 ∨ a % b ≠ 0 := by
  rw [show intExactDiv? a b = none ↔ ¬ (b ≠ 0 ∧ a % b = 0) from
    intExactDiv.value?_eq_none_iff (a,b)]
  constructor
  · intro h
    by_cases hb : b = 0
    · exact Or.inl hb
    · exact Or.inr (fun hr => h ⟨hb, hr⟩)
  · rintro (hb | hr) ⟨hne, hrem⟩
    · exact hne hb
    · exact hr hrem

end Tsumugi.Division
