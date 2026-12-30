import Tsumugi.Algebra.Real

/-! The complex plane over the actual located real line. -/

namespace Tsumugi

abbrev Complex := AdjoinI Real

namespace AdjoinI

def description {R : Type _} (D : UniqueDescription R) : UniqueDescription (AdjoinI R) where
  witness := by
    intro P h
    refine ⟨⟨D.choose (h.image re),D.choose (h.image im)⟩,?_⟩
    obtain ⟨z,hz⟩ := h.exists_witness
    rw [D.choose_eq (h.image re) ⟨z,hz,rfl⟩,D.choose_eq (h.image im) ⟨z,hz,rfl⟩]
    exact hz

end AdjoinI

namespace Complex
open RealCut.LocatedCut

abbrev ofReal : Real → Complex := AdjoinI.ofScalar
abbrev I : Complex := AdjoinI.i
def description : UniqueDescription Complex := AdjoinI.description Real.description

instance : NontrivialSemiring Complex where
  zero_ne_one h := zero_ne_one (AdjoinI.ofScalar_inj.mp h)

theorem I_sq : I * I = -1 := AdjoinI.i_mul_i

theorem normSq_nonneg (z : Complex) : 0 ≤ z.normSq := by
  have h := add_mono (sq_nonneg z.re) (sq_nonneg z.im)
  rwa [zero_add] at h

def Apart (z : Complex) : Prop := 0 < z.normSq

def inv (z : Complex) (h : Apart z) : Complex :=
  z.conj * ofReal (RealCut.LocatedCut.inv z.normSq (.inl h))

theorem mul_inv (z : Complex) (h : Apart z) : z * inv z h = 1 := by
  unfold inv ofReal
  rw [← mul_assoc,AdjoinI.mul_conj,← AdjoinI.ofScalar_mul]
  exact congrArg AdjoinI.ofScalar (RealCut.LocatedCut.mul_inv z.normSq (.inl h))

theorem apart_of_mul_eq_one {z w : Complex} (h : z*w = 1) : Apart z := by
  have k : (1 : Complex).normSq = 1 := by
    change (1 : Real)*1 + 0*0 = 1
    rw [one_mul,zero_mul,add_zero]
  have t := RealCut.LocatedCut.apart_of_mul_pos (x := z.normSq) (y := w.normSq)
    (by rw [← AdjoinI.normSq_mul,h,k]; exact zero_lt_one)
  exact t.resolve_right fun l => lt_irrefl _ (lt_of_le_of_lt (normSq_nonneg z) l)

def reciprocal : PartialMap Complex Complex where
  Defined := Apart
  eval := inv

theorem reciprocal_graph {z w : Complex} : reciprocal.Graph z w ↔ z*w = 1 := by
  constructor
  · rintro ⟨h,rfl⟩
    exact mul_inv z h
  · intro k
    have h := apart_of_mul_eq_one k
    refine ⟨h,?_⟩
    change inv z h = w
    calc
      inv z h = inv z h * (z*w) := by rw [k,mul_one]
      _ = w := by rw [← mul_assoc,mul_comm _ z,mul_inv,one_mul]

/-- Classical field operations remain local. The inherited inverse uses
exactly the real inverse on the squared length. -/
@[instance_reducible] def field (em : EM) : Field Complex :=
  letI := Real.field em
  AdjoinI.instField

end Complex
end Tsumugi
