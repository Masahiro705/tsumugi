import Tsumugi.Linear.Finite

/-!
# Strong rank condition over commutative semirings

A linear injection with more inputs than outputs forces 1 = 0.
Pass to ordered pairs and reflect the diagonal instead of testing a kernel.
The outer induction removes an input and an output by a linear substitution.
The inner induction proves the cancellation implication for a proposed pivot,
without deciding a scalar equality. No determinants or inverses are used.
-/
namespace Tsumugi
namespace BalancedElimination

universe u
variable {T : Type u} [CommSemiring T] {m n : Nat}

open Coordinates

-- Swapping the omitted index with the first one suffices. No order is needed.
private def skipRow (i : Fin (n+1)) (j : Fin n) : Fin (n+1) :=
  if i = j.succ then first else j.succ

private theorem cover (i : Fin (n+1)) {P : Fin (n+1) → Prop}
    (hi : P i) (hr : ∀ j, P (skipRow i j)) : ∀ j, P j := by
  refine splitFin ?_ ?_
  · revert hi hr
    refine splitFin (P := fun k => P k → (∀ j, P (skipRow k j)) → P first) (fun h _ => h) ?_ i
    intro k _ h
    have t := h k
    rwa [skipRow, ite_eq_left rfl] at t
  · intro j
    cases decEq i j.succ with
    | isTrue e =>
      exact e ▸ hi
    | isFalse e =>
      have t := hr j
      rwa [skipRow, ite_eq_right e] at t

/-- Pointwise preservation of binary linear combinations. -/
def IsLinear (F : (Fin m → T) → Fin n → T) : Prop :=
  ∀ (a b : T) (x y z : Fin m → T), (∀ j, z j = a * x j + b * y j) →
    ∀ i, F z i = a * F x i + b * F y i

theorem scale {F : (Fin m → T) → Fin n → T} (h : IsLinear F)
    (a : T) (x : Fin m → T) (i : Fin n) :
    F (fun j => a * x j) i = a * F x i := by
  have e := h a 0 x x (fun j => a * x j)
    (fun j => by rw [zero_mul, add_zero]) i
  rwa [zero_mul, add_zero] at e

/-- A finite induction that turns a test involving all entries into one
involving a single entry. Every recursive call concerns a multiple of d.
Nothing about membership in D is decided. -/
private theorem sweep (D : T → Prop) (mulD : ∀ x y, D x → D (x*y))
    (a : Fin n → T) (d : T)
    (stop : ∀ t, (∀ i, D (d*t*a i)) → D (d*t))
    (step : ∀ i t, (∀ r, D (d*t*r*a i) → D (d*t*r)) → D (d*t)) : D d := by
  induction n generalizing d with
  | zero =>
    have h := stop 1 (fun i => Fin.elim0 i)
    rwa [mul_one] at h
  | succ n ih =>
    have h := step first 1
    rw [mul_one] at h
    apply h
    intro r hr
    refine ih (fun j => a j.succ) (d*r) ?_ ?_
    · intro t ht
      rw [mul_assoc]
      apply stop
      intro i
      rw [← mul_assoc d r t]
      refine splitFin (P := fun j => D (d*r*t*a j)) ?_ ht i
      rw [mul_assoc (d*r), mul_comm t, ← mul_assoc]
      exact mulD _ t hr
    · intro i t
      rw [mul_assoc d r t]
      exact step i.succ (r*t)

private def unit (T : Type u) [CommSemiring T] (m : Nat) : Fin (m+1) → T :=
  cons 1 (fun _ => 0)

private def pad (z : Fin m → T) := cons 0 z

private theorem pad_linear :
    IsLinear (pad (T := T) (m := m)) := by
  intro a b x y z hz
  refine splitFin ?_ hz
  change 0 = a * 0 + b * 0
  rw [mul_zero, mul_zero, add_zero]

section Lift

variable (s : T) (F : (Fin (m+1) → T) → Fin (n+1) → T) (i : Fin (n+1))

/-- Put the selected output of the padded vector into the first input
with multiplier s. Multiply the other inputs by the pivot. -/
private def lift (z : Fin m → T) : Fin (m+1) → T :=
  cons (s * F (pad z) i) (fun j => F (unit T m) i * z j)

private theorem lift_linear (hF : IsLinear F) : IsLinear (lift s F i) := by
  intro a b x y z h
  refine splitFin ?_ ?_
  · change s * F (pad z) i = a * (s * F (pad x) i) + b * (s * F (pad y) i)
    rw [hF a b _ _ _ (pad_linear a b x y z h), mul_add, mul_left_comm s a, mul_left_comm s b]
  · intro j
    let c := F (unit T m) i
    change c * z j = a * (c * x j) + b * (c * y j)
    rw [h j, mul_add, mul_left_comm c a, mul_left_comm c b]

private theorem lift_row (hF : IsLinear F) (z : Fin m → T) :
    F (lift s F i z) i = (1+s) * (F (unit T m) i * F (pad z) i) := by
  let c := F (unit T m) i
  let w := F (pad z) i
  have h : ∀ j, lift s F i z j = s * w * unit T m j + c * pad z j := by
    refine splitFin ?_ ?_
    · change s * w = s * w * 1 + c * 0
      rw [mul_one, mul_zero, add_zero]
    · intro j
      change c * z j = s * w * 0 + c * z j
      rw [mul_zero, zero_add]
  rw [hF (s*w) c _ _ _ h i]
  change s*w*c + c*w = (1+s)*(c*w)
  rw [add_mul, one_mul, mul_assoc, mul_comm w c, add_comm]

end Lift

/-- Positive elimination theorem. D need only be closed under multiplication
by arbitrary scalars and contain 1+s. No additive closure or cancellation law
for D is assumed. -/
theorem collapse (D : T → Prop) (mulD : ∀ x y, D x → D (x*y))
    (s : T) (hs : D (1+s)) (F : (Fin m → T) → Fin n → T) (hF : IsLinear F)
    (d : T) (reflects : ∀ z, (∀ i, D (d * F z i)) → ∀ j, D (d * z j))
    (wide : n < m) : D d := by
  induction m generalizing n d with
  | zero => exact False.elim (Nat.not_lt_zero _ wide)
  | succ m ih =>
    refine sweep D mulD (F (unit T m)) d ?_ ?_
    · intro t ht
      have h := reflects (fun j => t * unit T m j) (fun i => by
        rw [scale hF, ← mul_assoc]
        exact ht i) first
      change D (d * (t * 1)) at h
      rwa [mul_one] at h
    · cases n with
      | zero => exact fun i => Fin.elim0 i
      | succ n =>
        intro i t cancel
        let L := lift s F i
        let G := fun z (k : Fin n) => F (L z) (skipRow i k)
        have hG : IsLinear G := fun a b x y z h k =>
          hF a b _ _ _ (lift_linear s F i hF a b x y z h) (skipRow i k)
        refine ih G hG (d*t) ?_ (Nat.lt_of_succ_lt_succ wide)
        intro z hz j
        have allRows : ∀ k, D (d*t * F (L z) k) := by
          refine cover i ?_ hz
          rw [show F (L z) i = _ from lift_row s F i hF z, mul_comm (d*t)]
          exact mulD _ _ (mulD _ _ hs)
        have h := reflects (fun l => t * L z l) (fun k => by
          rw [scale hF, ← mul_assoc]
          exact allRows k) j.succ
        change D (d * (t * (F (unit T m) i * z j))) at h
        rw [mul_comm (F (unit T m) i), ← mul_assoc d, ← mul_assoc] at h
        exact cancel (z j) h

/-- Ordered pairs, with no quotient or cancellation of common summands. -/
structure Pair (R : Type u) where
  pos : R
  neg : R

namespace Pair
variable {R : Type u} [CommSemiring R]

omit [CommSemiring R] in
private theorem eq {a b : Pair R} (hp : a.pos = b.pos) (hn : a.neg = b.neg) :
    a = b := by
  cases a
  cases b
  cases hp
  cases hn
  rfl

private theorem regroup (a b c d e f : R) :
    (a*c + b*d)*e + (a*d + b*c)*f = a*(c*e+d*f) + b*(c*f+d*e) := by
  rw [add_mul, add_mul, add_add_add_comm, mul_assoc, mul_assoc, mul_assoc, mul_assoc,
    ← mul_add, ← mul_add, add_comm (d*e)]

private theorem distrib (a b c d e f : R) :
    a*(b+c) + d*(e+f) = (a*b+d*e) + (a*c+d*f) := by
  rw [mul_add, mul_add, add_add_add_comm]

private theorem distrib' (a b c d e f : R) :
    (a+b)*c + (d+e)*f = (a*c+d*f) + (b*c+e*f) := by
  rw [add_mul, add_mul, add_add_add_comm]

instance : CommSemiring (Pair R) where
  zero := ⟨0,0⟩
  one := ⟨1,0⟩
  add x y := ⟨x.pos + y.pos, x.neg + y.neg⟩
  mul x y := ⟨x.pos * y.pos + x.neg * y.neg, x.pos * y.neg + x.neg * y.pos⟩
  add_assoc _ _ _ := eq (add_assoc _ _ _) (add_assoc _ _ _)
  add_comm _ _ := eq (add_comm _ _) (add_comm _ _)
  zero_add _ := eq (zero_add _) (zero_add _)
  mul_assoc _ _ _ := eq (regroup _ _ _ _ _ _) (regroup _ _ _ _ _ _)
  one_mul x := eq (by change 1*x.pos + 0*x.neg = x.pos; rw [one_mul, zero_mul, add_zero])
    (by change 1*x.neg + 0*x.pos = x.neg; rw [one_mul, zero_mul, add_zero])
  mul_one x := eq (by change x.pos*1 + x.neg*0 = x.pos; rw [mul_one, mul_zero, add_zero])
    (by change x.pos*0 + x.neg*1 = x.neg; rw [mul_zero, mul_one, zero_add])
  mul_add _ _ _ := eq (distrib _ _ _ _ _ _) (distrib _ _ _ _ _ _)
  add_mul _ _ _ := eq (distrib' _ _ _ _ _ _) (distrib' _ _ _ _ _ _)
  zero_mul x := eq (by change 0*x.pos + 0*x.neg = 0; rw [zero_mul, zero_mul, zero_add])
    (by change 0*x.neg + 0*x.pos = 0; rw [zero_mul, zero_mul, zero_add])
  mul_zero x := eq (by change x.pos*0 + x.neg*0 = 0; rw [mul_zero, mul_zero, zero_add])
    (by change x.pos*0 + x.neg*0 = 0; rw [mul_zero, mul_zero, zero_add])
  mul_comm x y := eq
    (by change x.pos*y.pos + x.neg*y.neg = y.pos*x.pos + y.neg*x.neg
        rw [mul_comm x.pos, mul_comm x.neg])
    (by change x.pos*y.neg + x.neg*y.pos = y.pos*x.neg + y.neg*x.pos
        rw [mul_comm x.pos, mul_comm x.neg, add_comm])

def balanced (x : Pair R) : Prop := x.pos = x.neg

theorem mul_balanced (x y : Pair R) (h : balanced x) : balanced (x*y) := by
  change x.pos*y.pos + x.neg*y.neg = x.pos*y.neg + x.neg*y.pos
  rw [show x.pos = x.neg from h, add_comm]

def both (F : (Fin m → R) → Fin n → R) (z : Fin m → Pair R) (i : Fin n) : Pair R :=
  ⟨F (fun j => (z j).pos) i, F (fun j => (z j).neg) i⟩

private theorem four {F : (Fin m → R) → Fin n → R} (hF : IsLinear F)
    (a b c d : R) (x y u v z : Fin m → R)
    (h : ∀ j, z j = (a*x j + b*y j) + (c*u j + d*v j)) (i : Fin n) :
    F z i = (a*F x i + b*F y i) + (c*F u i + d*F v i) := by
  let p := fun j => a*x j + b*y j
  let q := fun j => c*u j + d*v j
  rw [hF 1 1 p q z (fun j => by rw [one_mul, one_mul]; exact h j) i, one_mul, one_mul,
    hF a b x y p (fun _ => rfl), hF c d u v q (fun _ => rfl)]

theorem both_linear {F : (Fin m → R) → Fin n → R} (hF : IsLinear F) :
    IsLinear (both F) := by
  intro a b x y z hz i
  exact eq
    (four hF a.pos a.neg b.pos b.neg
      (fun j => (x j).pos) (fun j => (x j).neg) (fun j => (y j).pos) (fun j => (y j).neg)
      (fun j => (z j).pos) (fun j => congrArg pos (hz j)) i)
    (four hF a.pos a.neg b.pos b.neg
      (fun j => (x j).neg) (fun j => (x j).pos) (fun j => (y j).neg) (fun j => (y j).pos)
      (fun j => (z j).neg) (fun j => congrArg neg (hz j)) i)
end Pair

variable {R : Type u} [CommSemiring R]

theorem IsLinear.extendColumn {m n : Nat} {A : (Fin m → R) → Fin n → R}
    (hA : IsLinear A) (a : Fin n → R) :
    IsLinear (fun (p : Fin (m+1) → R) i => p first * a i + A (fun j => p j.succ) i) := by
  intro u v p q r hr i
  dsimp only
  rw [hr first, hA u v (fun j => p j.succ) (fun j => q j.succ)
    (fun j => r j.succ) (fun j => hr j.succ) i, add_mul, mul_assoc, mul_assoc,
    add_add_add_comm, mul_add, mul_add]

/-- Positive rectangular obstruction, including the zero semiring. -/
theorem one_eq_zero_of_wide {F : (Fin m → R) → Fin n → R} (hF : IsLinear F)
    (hi : ∀ x y, (∀ i, F x i = F y i) → ∀ j, x j = y j)
    (wide : n < m) : (1 : R) = 0 := by
  have hs : Pair.balanced (1 + (⟨0,1⟩ : Pair R)) := by
    change (1 : R) + 0 = 0 + 1
    exact add_comm _ _
  refine collapse Pair.balanced Pair.mul_balanced _ hs (Pair.both F) (Pair.both_linear hF)
    1 ?_ wide
  intro z hz j
  rw [one_mul]
  refine hi (fun k => (z k).pos) (fun k => (z k).neg) ?_ j
  intro i
  have h := hz i
  rw [one_mul] at h
  exact h

theorem strongRankCondition [NontrivialSemiring R]
    {F : (Fin m → R) → Fin n → R} (hF : IsLinear F)
    (hi : ∀ x y, (∀ i, F x i = F y i) → ∀ j, x j = y j) : m ≤ n :=
  Nat.le_of_not_gt fun h => one_ne_zero (one_eq_zero_of_wide hF hi h)

-- A finite conjunction of double negations implies the double negation
-- of the conjunction, without removing either negation.
private theorem finite_nn {P : Fin n → Prop}
    (h : ∀ i, ¬¬ P i) : ¬¬ (∀ i, P i) := by
  induction n with
  | zero => exact fun hn => hn (fun i => Fin.elim0 i)
  | succ n ih =>
    intro hn
    exact h first fun hp =>
      ih (P := fun i => P i.succ) (fun i => h i.succ)
        fun tail => hn (splitFin hp tail)

private theorem scalar_balanced (d : R) (z : Pair R) :
    Pair.balanced ((⟨d,0⟩ : Pair R) * z) ↔ d*z.pos = d*z.neg := by
  change (d*z.pos + 0*z.neg = d*z.neg + 0*z.pos) ↔ _
  rw [zero_mul, zero_mul, add_zero, add_zero]

/-- The map only needs to distinguish inputs on multiples of d, in the
negative sense. The special case d = 1 follows already from the positive
obstruction above. -/
theorem le_of_separates_multiples {F : (Fin m → R) → Fin n → R}
    (hF : IsLinear F) (d : R) (hd : d ≠ 0)
    (sep : ∀ x y j, d*x j ≠ d*y j → ¬ (∀ i, d*F x i = d*F y i)) : m ≤ n := by
  apply Nat.le_of_not_gt
  intro wide
  let D : Pair R → Prop := fun z => ¬¬ Pair.balanced z
  have mulD (x y : Pair R) (h : D x) : D (x*y) :=
    fun ne => h fun he => ne (Pair.mul_balanced x y he)
  have hs : D (1 + (⟨0,1⟩ : Pair R)) := fun h => h (add_comm (1 : R) 0)
  have h : D ⟨d,0⟩ := by
    refine collapse D mulD _ hs (Pair.both F) (Pair.both_linear hF) ⟨d,0⟩ ?_ wide
    intro z hz j ne
    apply finite_nn (P := fun i => Pair.balanced ((⟨d,0⟩ : Pair R) * Pair.both F z i)) hz
    intro he
    apply sep (fun k => (z k).pos) (fun k => (z k).neg) j
    · exact fun e => ne ((scalar_balanced d (z j)).mpr e)
    · exact fun i => (scalar_balanced d (Pair.both F z i)).mp (he i)
  exact h hd

/-- The semiring version of nonvanishing preservation compares two
coefficients. No subtraction is needed. -/
def PreservesOn (c d : R) : Prop :=
  ∀ x y, d*x ≠ d*y → c*(d*x) ≠ c*(d*y)

end BalancedElimination

universe u v
variable {R : Type u} [CommSemiring R] {m n : Nat}

namespace LinearMap
variable (F : LinearMap R (Fin m → R) (Fin n → R))

theorem isLinear_pointwise : BalancedElimination.IsLinear F := by
  intro a b x y z h i
  have e : z = a • x + b • y := funext h
  rw [e, F.map_add, F.map_smul, F.map_smul]
  rfl

theorem one_eq_zero_of_injective_of_wide
    (hi : Function.Injective F) (wide : n < m) : (1 : R) = 0 :=
  BalancedElimination.one_eq_zero_of_wide F.isLinear_pointwise
    (fun _ _ h j => congrFun (hi (funext h)) j) wide

theorem le_of_fin_injective [NontrivialSemiring R] (hi : Function.Injective F) : m ≤ n :=
  Nat.le_of_not_gt fun h => one_ne_zero (F.one_eq_zero_of_injective_of_wide hi h)

end LinearMap
end Tsumugi
