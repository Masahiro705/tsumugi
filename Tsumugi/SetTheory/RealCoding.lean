import Tsumugi.SetTheory.Determinacy
import Tsumugi.SetTheory.Blocks

/-!
# A standard presentation of the reals

We work with Baire space. The carrier must contain the indicated copies
of the finite ordinals, ω, the block codes of **all** external plays, and
the set of those codes. This explicit standardness hypothesis is stronger
than merely satisfying a first-order theory. It makes no assumption that
all external *sets* of plays are represented.
-/

namespace Tsumugi.SetTheory

open Game

universe u
variable {U : Type u} {E : MembershipRel U}

/-- Membership specifications also rule out stray elements in the codes. -/
structure BaireCode (E : MembershipRel U) where
  nat : Nat → U
  omega : U
  real : Play → U
  space : U
  mem_nat : ∀ z n, E z (nat n) ↔ ∃ k, k < n ∧ nat k = z
  mem_omega : ∀ z, E z omega ↔ ∃ k, nat k = z
  mem_real : ∀ z x, E z (real x) ↔ ∃ k, bit x k ∧ nat k = z
  mem_space : ∀ z, E z space ↔ ∃ x, real x = z

namespace BaireCode

variable (c : BaireCode E)

theorem nat_ne_self (n : Nat) : ¬ E (c.nat n) (c.nat n) := by
  suffices ∀ b k, k < b → ¬ E (c.nat k) (c.nat k) from this (n+1) n (Nat.lt_succ_self _)
  intro b
  induction b with
  | zero => exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  | succ b ih =>
    intro m hm h
    obtain ⟨k, hk, e⟩ := (c.mem_nat _ m).mp h
    rw [← e] at h
    exact ih k (Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ hm)) h

theorem nat_injective {m n : Nat} (e : c.nat m = c.nat n) : m = n := by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt fun h =>
      c.nat_ne_self m ((c.mem_nat _ m).mpr ⟨n, h, e.symm⟩)
  · exact Nat.le_of_not_lt fun h =>
      c.nat_ne_self n ((c.mem_nat _ n).mpr ⟨m, h, e⟩)

theorem lt_iff (m n : Nat) : E (c.nat m) (c.nat n) ↔ m < n :=
  (c.mem_nat _ n).trans
    ⟨fun ⟨_, h, e⟩ => c.nat_injective e ▸ h, fun h => ⟨m, h, rfl⟩⟩

theorem omega_ordinal : IsOrdinal E c.omega := by
  constructor
  · intro x y hxy hy
    obtain ⟨n, rfl⟩ := (c.mem_omega _).mp hy
    obtain ⟨k, _, e⟩ := (c.mem_nat _ n).mp hxy
    exact (c.mem_omega _).mpr ⟨k, e⟩
  · intro z hz x y hxy hy
    obtain ⟨n, rfl⟩ := (c.mem_omega _).mp hz
    obtain ⟨k, hk, rfl⟩ := (c.mem_nat _ n).mp hy
    obtain ⟨l, hl, e⟩ := (c.mem_nat _ k).mp hxy
    exact (c.mem_nat _ n).mpr ⟨l, Nat.lt_trans hl hk, e⟩

theorem read (x : Play) (n : Nat) : E (c.nat n) (c.real x) ↔ bit x n :=
  (c.mem_real _ x).trans
    ⟨fun ⟨_, h, e⟩ => c.nat_injective e ▸ h, fun h => ⟨n, h, rfl⟩⟩

theorem injective {x y : Play} (e : c.real x = c.real y) : x = y :=
  bit_injective fun n => by rw [← c.read, ← c.read, e]

theorem mem (x : Play) : E (c.real x) c.space :=
  (c.mem_space _).mpr ⟨x, rfl⟩

theorem allReals {M : Class U} (tr : Transitive E M) (h : M c.space) :
    AllReals M c.real :=
  allReals_of_mem tr h c.mem

/-- Two sets of reals agreeing as payoffs have the same elements. -/
theorem same_members {a b : U} (ha : Subset E a c.space) (hb : Subset E b c.space)
    (h : payoff E c.real a = payoff E c.real b) (z : U) : E z a ↔ E z b := by
  have eq (hz : E z c.space) : E z a ↔ E z b := by
    obtain ⟨x, rfl⟩ := (c.mem_space _).mp hz
    exact Iff.of_eq (congrFun h x)
  exact ⟨fun hz => (eq (ha hz)).mp hz, fun hz => (eq (hb hz)).mpr hz⟩

end BaireCode
end Tsumugi.SetTheory
