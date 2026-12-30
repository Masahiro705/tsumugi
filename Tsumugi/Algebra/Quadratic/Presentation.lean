import Tsumugi.Algebra.Quadratic.Basis

/-! Recognition of a quadratic presentation from a basis in an arbitrary
commutative algebra. The proof needs coordinates only for the square of
the chosen generator. Other coordinates stay existential. -/

namespace Tsumugi.Quadratic
open RCLike
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
  {s : ScalarMap R S} {r : S} {t n p q : R}

theorem unique_relation (hb : s.HasBasis [r])
    (h : r*r = s t*r + -s n) (k : r*r = s p*r + -s q) : t = p ∧ n = q := by
  have eq : (⟨-n,t⟩ : AdjoinI R) = ⟨-q,p⟩ := by
    apply ScalarMap.eval_injective_of_independent hb.1
    change s (-n) + s t*r = s (-q) + s p*r
    rw [s.map_neg, s.map_neg, add_comm, add_comm _ (s p*r), ← h, ← k]
  have e : -n = -q := congrArg AdjoinI.re eq
  exact ⟨congrArg AdjoinI.im eq,
    (neg_neg n).symm.trans ((congrArg Neg.neg e).trans (neg_neg q))⟩

/-- Isomorphism with a fixed image of the generator, as a proposition. -/
def Presents (s : ScalarMap R S) (r : S) (t n : R) : Prop :=
  ∃ f : ScalarMap (Quadratic t n) S, (∀ a, f (scalar t n a) = s a) ∧
    f gen = r ∧ Function.Injective f ∧ Function.Surjective f

theorem presents_iff : Presents s r t n ↔ s.HasBasis [r] ∧ r*r = s t*r + -s n := by
  constructor
  · rintro ⟨f,hs,rfl,hi,ho⟩
    refine ⟨ScalarMap.hasBasis_singleton_iff.mpr ?_, image_root f hs⟩
    intro y
    constructor
    · obtain ⟨x,hx⟩ := ho y
      exact ⟨⟨x.const,x.coeff⟩,(lift_unique f hs rfl x).symm.trans hx⟩
    · intro a b ha hb
      have eq : (⟨a.re,a.im⟩ : Quadratic t n) = ⟨b.re,b.im⟩ :=
        hi ((lift_unique f hs rfl ⟨a.re,a.im⟩).trans
          ((ha.trans hb.symm).trans (lift_unique f hs rfl ⟨b.re,b.im⟩).symm))
      exact AdjoinI.ext (congrArg const eq) (congrArg coeff eq)
  · rintro ⟨hb,h⟩
    refine ⟨lift s r h, lift_scalar s h, lift_gen s h, ?_, ?_⟩
    · intro x y e
      have eq : (⟨x.const,x.coeff⟩ : AdjoinI R) = ⟨y.const,y.coeff⟩ :=
        ScalarMap.eval_injective_of_independent hb.1 e
      exact ext (congrArg AdjoinI.re eq) (congrArg AdjoinI.im eq)
    · intro y
      obtain ⟨a,ha⟩ := (ScalarMap.hasBasis_singleton_iff.mp hb y).exists_witness
      exact ⟨⟨a.re,a.im⟩,ha⟩

theorem presentation (hb : s.HasBasis [r]) :
    HasUnique (fun c : R × R => Presents s r c.1 c.2) := by
  constructor
  · obtain ⟨a,ha⟩ := (ScalarMap.hasBasis_singleton_iff.mp hb (r*r)).exists_witness
    refine ⟨(a.im,-a.re),presents_iff.mpr ⟨hb,?_⟩⟩
    change r*r = s a.im*r + -s (-a.re)
    rw [s.map_neg, neg_neg, add_comm]
    exact ha.symm
  · intro a b ha hb'
    have e := unique_relation hb (presents_iff.mp ha).2 (presents_iff.mp hb').2
    exact Prod.ext e.1 e.2

theorem change_iff (x : Quadratic t n) :
    Presents (scalar t n) x p q ↔ IsUnit x.coeff ∧ x.trace = p ∧ x.norm = q := by
  refine presents_iff.trans ⟨?_,?_⟩
  · rintro ⟨hb,h⟩
    exact ⟨(basis_iff x).mp hb, unique_relation hb (characteristic x) h⟩
  · rintro ⟨hu,rfl,rfl⟩
    exact ⟨(basis_iff x).mpr hu, characteristic x⟩

/-- The former real alternative is possible here only over the zero ring.
That case also admits a square root generator. -/
theorem isRCLike_iff :
    IsRCLike (scalar t n) ↔ ∃ x : Quadratic t n,
      IsUnit x.coeff ∧ x.trace = 0 ∧ x.norm = 1 := by
  have eq (x : Quadratic t n) :
      IsComplex (scalar t n) x ↔ Presents (scalar t n) x 0 1 := by
    refine Iff.trans ?_ presents_iff.symm
    have e : scalar t n 0*x + -scalar t n 1 = -1 := by
      rw [(scalar t n).map_zero, zero_mul, zero_add, (scalar t n).map_one]
    exact ⟨fun h => ⟨ScalarMap.hasBasis_singleton_iff.mpr h.2, h.1.trans e.symm⟩,
      fun h => ⟨h.2.trans e, ScalarMap.hasBasis_singleton_iff.mp h.1⟩⟩
  constructor
  · intro h
    rcases IsRCLike.classification.mp h with hr | ⟨x,hx⟩
    · obtain ⟨a,ha⟩ := (hr gen).exists_witness
      have hz : (0 : R) = 1 := congrArg coeff ha
      have allZero (b : R) : b = 0 := by rw [← mul_one b, ← hz, mul_zero]
      exact ⟨gen, ⟨1, one_mul 1⟩, allZero _, (allZero _).trans hz⟩
    · exact ⟨x,(change_iff x).mp ((eq x).mp hx)⟩
  · rintro ⟨x,hx⟩
    exact ((eq x).mpr ((change_iff x).mpr hx)).isRCLike

end Tsumugi.Quadratic
