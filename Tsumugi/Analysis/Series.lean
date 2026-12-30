import Tsumugi.Analysis.Complete
import Tsumugi.Algebra.Real

/-!
# Series in their given order

The prefix of length n starts at f 0 and stops before f n. This definition
permits conditional convergence. It says nothing about rearrangements.
A divergent series has no assigned sum.
-/

namespace Tsumugi
universe u v

section Prefix
variable {A : Type u} [Zero A] [Add A]

def prefixSum (f : Nat → A) : Nat → A
  | 0 => 0
  | n+1 => prefixSum f n + f n

theorem prefixSum_zero (f : Nat → A) : prefixSum f 0 = 0 := rfl

theorem prefixSum_succ (f : Nat → A) (n : Nat) :
    prefixSum f (n+1) = prefixSum f n + f n := rfl

theorem prefixSum_map {B : Type v} [Zero B] [Add B] (f : Nat → A)
    (T : A → B) (hz : T 0 = 0) (ha : ∀ x y, T (x+y) = T x + T y) (n : Nat) :
    prefixSum (fun i => T (f i)) n = T (prefixSum f n) := by
  induction n with
  | zero => exact hz.symm
  | succ n ih => rw [prefixSum_succ, prefixSum_succ, ih, ha]

variable [Neighborhood A] {f : Nat → A} {x y : A}

def HasSeries (f : Nat → A) (x : A) : Prop := Converges (prefixSum f) x

theorem HasSeries.unique [Separated A] (h : HasSeries f x) (k : HasSeries f y) : x = y :=
  Tendsto.unique Filter.atTop_neBot h k

theorem HasSeries.map {B : Type v} [Zero B] [Add B] [Neighborhood B] (h : HasSeries f x)
    (T : A → B) (hz : T 0 = 0) (ha : ∀ a b, T (a+b) = T a + T b)
    (ht : ContinuousAt T x) : HasSeries (fun i => T (f i)) (T x) := by
  intro p hp
  exact Filter.atTop.mono (fun n hn => by rw [prefixSum_map f T hz ha]; exact hn) (h (ht hp))

/-- A selector is needed only in the codomain. -/
def seriesSum (D : UniqueDescription A) : PartialMap (Nat → A) A :=
  D.partialMap HasSeries

theorem seriesSum_graph [Separated A] (D : UniqueDescription A) :
    (seriesSum D).Graph f x ↔ HasSeries f x :=
  (D.graph HasSeries f x).trans
    ⟨And.right, fun h => ⟨⟨⟨x,h⟩,fun {_ _} a b => HasSeries.unique a b⟩,h⟩⟩

end Prefix

section Linear
variable {A : Type u} [AddCommMonoid A] [Neighborhood A] {f g : Nat → A} {x y : A}

omit [Neighborhood A] in
theorem prefixSum_add (f g : Nat → A) (n : Nat) :
    prefixSum (fun i => f i + g i) n = prefixSum f n + prefixSum g n := by
  induction n with
  | zero => exact (zero_add _).symm
  | succ n ih =>
    rw [prefixSum_succ, prefixSum_succ f, prefixSum_succ g, ih, add_add_add_comm]

theorem HasSeries.add [ContinuousAdd A] (h : HasSeries f x) (k : HasSeries g y) :
    HasSeries (fun i => f i + g i) (x+y) := by
  intro p hp
  exact Filter.atTop.mono (fun n hn => by rw [prefixSum_add]; exact hn) (Tendsto.add h k hp)

theorem HasSeries.const_mul {R : Type u} [Semiring R] [Neighborhood R] [ContinuousMul R]
    {f : Nat → R} {x : R} (h : HasSeries f x) (r : R) :
    HasSeries (fun i => r * f i) (r*x) :=
  h.map _ (mul_zero r) (mul_add r) (Tendsto.mul (tendsto_const _ r) (tendsto_id _))

end Linear

section Group
variable {A : Type u} [AddCommGroup A] [Neighborhood A] {f : Nat → A} {x : A}

theorem HasSeries.neg [ContinuousNeg A] (h : HasSeries f x) : HasSeries (fun i => -f i) (-x) :=
  h.map Neg.neg neg_zero neg_add (Tendsto.neg (tendsto_id _))

omit [Neighborhood A] in
theorem prefixSum_telescope (f : Nat → A) (n : Nat) :
    prefixSum (fun i => f i + -f (i+1)) n = f 0 + -f n := by
  induction n with
  | zero => exact (add_neg_cancel _).symm
  | succ n ih => rw [prefixSum_succ, ih, add_assoc, neg_add_cancel_left]

variable [ContinuousAdd A] [ContinuousNeg A]

theorem hasSeries_telescope (h : Converges f x) :
    HasSeries (fun i => f i + -f (i+1)) (f 0 + -x) := by
  intro p hp
  exact Filter.atTop.mono (fun n hn => by rw [prefixSum_telescope]; exact hn)
    (Tendsto.add (tendsto_const _ (f 0)) (Tendsto.neg h) hp)

theorem HasSeries.term_tendsto_zero (h : HasSeries f x) : Converges f 0 := by
  have k : Converges (fun i => prefixSum f (i+1)) x := by
    intro p hp
    obtain ⟨n,hn⟩ := h hp
    exact ⟨n, fun i hi => hn (i+1) (Nat.le.step hi)⟩
  intro p hp
  have hx : (nhds (x + -x)).eventually p := by rw [add_neg_cancel]; exact hp
  refine Filter.atTop.mono ?_ (Tendsto.add k (Tendsto.neg h) hx)
  intro i hi
  change p (prefixSum f (i+1) + -prefixSum f i) at hi
  rwa [prefixSum_succ, add_comm (prefixSum f i), add_assoc, add_neg_cancel, add_zero] at hi

end Group

namespace Real
open RealCut.LocatedCut

def series : PartialMap (Nat → Real) Real := seriesSum description

theorem series_graph {f : Nat → Real} {x : Real} :
    series.Graph f x ↔ HasSeries f x := seriesSum_graph description

theorem series_defined_iff (f : Nat → Real) :
    series.Defined f ↔ Cauchy (prefixSum f) Filter.atTop := by
  rw [cauchy_iff Filter.atTop_neBot]
  exact ⟨fun h => ⟨_,series_graph.mp (series.graph_eval f h)⟩,
    fun ⟨x,h⟩ => ((series_graph (x := x) (f := f)).mpr h).elim fun k _ => k⟩

private theorem succ_pos (n : Nat) : 0 < Rational.ofNat (n+1) :=
  Rational.ofNat_lt.mpr (Nat.succ_pos n)

/-- 1/(n+1), including the first term 1. -/
def invSucc (n : Nat) : Real :=
  ofRat (Field.inv (Rational.ofNat (n+1)) (Ne.symm (Rational.lt_iff.mp (succ_pos n)).2))

theorem invSucc_mul (n : Nat) : invSucc n * ofRat (Rational.ofNat (n+1)) = 1 := by
  rw [invSucc, ← ofRat_mul, inv_mul_cancel, ofRat_one]

theorem invSucc_converges : Converges invSucc 0 := by
  apply converges_iff.mpr
  intro e he
  obtain ⟨k,hk⟩ := Rational.exists_int_gt (Field.inv e (Ne.symm (Rational.lt_iff.mp he).2))
  refine ⟨k.toNat, ?_⟩
  intro n hn
  have l := Rational.lt_of_lt_of_le hk (Rational.ofInt_le.mpr (Int.self_le_toNat k))
  have t := Rational.mul_lt_mul_of_pos_left
    (Rational.lt_of_lt_of_le l (Rational.ofNat_le.mpr (Nat.le.step hn))) he
  rw [mul_inv_cancel] at t
  have hpos := ofRat_lt.mpr (succ_pos n)
  have b := ofRat_lt.mpr t
  rw [ofRat_one, ofRat_mul, mul_comm] at b
  constructor
  · rw [zero_add]
    apply le_of_not_lt
    intro bad
    have w := mul_lt_mul_of_pos_left bad hpos
    rw [mul_comm _ (invSucc n), invSucc_mul] at w
    exact lt_irrefl _ (lt_trans b w)
  · have v : 0 ≤ invSucc n := by
      apply le_of_not_lt
      intro bad
      have w := mul_lt_mul_of_pos_left bad hpos
      rw [mul_zero, mul_comm, invSucc_mul] at w
      exact lt_irrefl _ (lt_trans zero_lt_one w)
    have w := add_mono v (ofRat_le.mpr (Rational.lt_iff.mp he).1)
    rwa [ofRat_zero, zero_add] at w

theorem hasSeries_invSucc_mul :
    HasSeries (fun n => invSucc n * invSucc (n+1)) 1 := by
  have e (n : Nat) : invSucc n * invSucc (n+1) = invSucc n + -invSucc (n+1) := by
    have a := invSucc_mul (n+1)
    rw [Rational.ofNat_add, ofRat_add, show ofRat (Rational.ofNat 1) = 1 by rfl,
      mul_add, mul_one] at a
    have k := congrArg (fun t => invSucc n * t) a
    rw [mul_add, mul_left_comm, invSucc_mul, mul_one, mul_one] at k
    apply add_right_cancel (a := invSucc (n+1))
    rw [add_assoc, neg_add_cancel, add_zero, add_comm, k]
  have h := hasSeries_telescope invSucc_converges
  have b := invSucc_mul 0
  change invSucc 0 * 1 = 1 at b
  rw [mul_one] at b
  rw [neg_zero, add_zero, b] at h
  rwa [funext e]

end Real
end Tsumugi
