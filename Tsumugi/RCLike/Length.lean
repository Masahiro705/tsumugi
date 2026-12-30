import Tsumugi.Algebra.Basic

/-!
# Lengths on the domain of representable square roots

A squared norm may take values in a ring missing some of its square roots.
The graph is useful by itself. A certified value carries the root as data.
Only the optional conversion of mere existence to data takes a selector.
-/

namespace Tsumugi.RCLike

universe u v

/-- The graph of the nonnegative square root of a given squared norm. -/
def IsLength {K : Type u} {R : Type v} [Zero R] [LE R] [Mul R]
    (Q : K → R) (x : K) (r : R) : Prop := 0 ≤ r ∧ r*r = Q x

/-- Providing a witness at one input does not require a square root operation. -/
abbrev Length {K : Type u} {R : Type v} [Zero R] [LE R] [Mul R]
    (Q : K → R) (x : K) := {r : R // IsLength Q x r}

/-- The only order compatibility used in comparing two witnesses. -/
def NonnegSqInjective (R : Type v) [Zero R] [LE R] [Mul R] : Prop :=
  ∀ {a b : R}, 0 ≤ a → 0 ≤ b → a*a = b*b → a = b

variable {K : Type u} {R : Type v}

section Graph
variable [Zero R] [LE R] [Mul R] {Q : K → R} {x : K} {r s : R}

theorem IsLength.unique (hr : IsLength Q x r) (hs : IsLength Q x s)
    (hinj : NonnegSqInjective R) : r = s :=
  hinj hr.1 hs.1 (hr.2.trans hs.2.symm)

theorem IsLength.hasUnique (hr : IsLength Q x r) (hinj : NonnegSqInjective R) :
    HasUnique (IsLength Q x) :=
  ⟨⟨r, hr⟩, fun a b => a.unique b hinj⟩

/-- The existing partial-map construction suffices for clients who only have
a proof of existence and a unique selector. The domain can be undecidable. -/
theorem length_graph (Q : K → R) (uc : UniqueChoice.{v}) (hinj : NonnegSqInjective R)
    (x : K) (r : R) :
    (PartialMap.ofUnique (IsLength Q) uc).Graph x r ↔ IsLength Q x r :=
  (PartialMap.graph_ofUnique _ _ _ _).trans
    ⟨And.right, fun h => ⟨h.hasUnique hinj, h⟩⟩
end Graph

/-- Only a local vanishing test for the square of this particular root is needed. -/
theorem IsLength.eq_zero_iff [Zero K] [Semiring R] [LE R] {Q : K → R} {x : K} {r : R}
    (hr : IsLength Q x r) (hQ : Q x = 0 ↔ x = 0) (hsq : r*r = 0 → r = 0) :
    r = 0 ↔ x = 0 :=
  ⟨fun h => hQ.mp (hr.2.symm.trans ((congrArg (· * r) h).trans (zero_mul r))),
    fun h => hsq (hr.2.trans (hQ.mpr h))⟩

/-- Multiplication requires compatibility only for the given pair. -/
theorem IsLength.mul [Mul K] [CommSemiring R] [LE R] {Q : K → R} {x y : K} {r s : R}
    (hr : IsLength Q x r) (hs : IsLength Q y s) (hQ : Q (x*y) = Q x * Q y)
    (hn : 0 ≤ r → 0 ≤ s → 0 ≤ r*s) : IsLength Q (x*y) (r*s) :=
  ⟨hn hr.1 hs.1, by rw [mul_mul_mul_comm, hr.2, hs.2, hQ]⟩

/-- A product of certified lengths can be evaluated without a selector. -/
def Length.mul [Mul K] [CommSemiring R] [LE R] {Q : K → R} {x y : K}
    (a : Length Q x) (b : Length Q y) (hQ : Q (x*y) = Q x * Q y)
    (hn : 0 ≤ a.val → 0 ≤ b.val → 0 ≤ a.val*b.val) : Length Q (x*y) :=
  ⟨a.val * b.val, a.property.mul b.property hQ hn⟩

/-- The nonnegative cone need only meet its negative at zero. Stability
suffices to compare the roots without deciding equality or taking inverses. -/
theorem nonnegSqInjective_of_cancel [CommRing R] [LE R] [StableZero R]
    (cancel : ∀ {a b : R}, a ≠ 0 → a*b = 0 → b = 0)
    (pointed : ∀ {a : R}, 0 ≤ a → 0 ≤ -a → a = 0) : NonnegSqInjective R := by
  intro a b ha hb he
  apply (add_neg_eq_zero_iff a b).mp
  apply StableZero.eq_zero
  intro hne
  have h : (a + -b)*(a + b) = 0 := by
    rw [add_mul, mul_add, neg_mul, mul_add, he, mul_comm b a, add_comm (b*b), add_neg_cancel]
  have hab : -a = b := neg_eq_of_add_eq_zero (cancel hne h)
  have h0 := pointed ha (hab.symm ▸ hb)
  apply hne
  rw [← hab, h0, neg_neg, zero_add]

end Tsumugi.RCLike
