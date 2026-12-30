import Tsumugi.SetTheory.ZF

/-!
# The ten-field ZF record used through 982f8c84

Use `Compat.ZF` as the type of an old record literal and call `.toCurrent` at
the boundary. In the opposite direction, match on `Compat.ZF.ofCurrent z`.
The extra field only concerns formulas in the specified structure.
-/

namespace Tsumugi.Compat
open SetTheory

universe u
variable {U : Type u}

/-- Preserve the old field order both for record literals and for positional
construction and elimination. Keep the relation and domain as indices. -/
structure ZF (E : MembershipRel U) (M : Class U) : Prop where
  logic : FormulaEM E M
  ext : ∀ x, M x → ∀ y, M y → (∀ z, M z → (E z x ↔ E z y)) → x = y
  empty : EmptySetExists E M
  pair : Pairing E M
  union : ∀ a, M a → ∃ b, M b ∧ ∀ x, M x → (E x b ↔ ∃ y, M y ∧ E y a ∧ E x y)
  power : ∀ a, M a → ∃ p, IsPower E M a p
  infinity : ∃ a, M a ∧ InductiveSet E M a
  foundation : Foundation E M
  separation : Separation E M
  replacement : Replacement E M

namespace ZF
variable {E : MembershipRel U} {M : Class U}

/-- Forget the redundant logical premise. -/
theorem toCurrent (z : Compat.ZF E M) : SetTheory.ZF E M :=
  ⟨z.ext, z.empty, z.pair, z.union, z.power, z.infinity, z.foundation, z.separation, z.replacement⟩

/-- Reconstruct the historical first field by the current theorem. -/
theorem ofCurrent (z : SetTheory.ZF E M) : Compat.ZF E M :=
  ⟨z.logic, z.ext, z.empty, z.pair, z.union, z.power, z.infinity,
    z.foundation, z.separation, z.replacement⟩

theorem iff_current : Compat.ZF E M ↔ SetTheory.ZF E M :=
  ⟨toCurrent, ofCurrent⟩

end ZF
end Tsumugi.Compat
