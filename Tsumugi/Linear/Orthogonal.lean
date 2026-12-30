import Tsumugi.Linear.Basis
import Tsumugi.Linear.Operations
import Tsumugi.Linear.Quotient.Sum
import Tsumugi.Algebra.Numbers

/-!
# Symmetric forms, orthogonal complements and Gram–Schmidt

The form and orthogonal complement make sense over a semiring.
An orthogonal list with supplied inverses of its self-pairings gives a
projection onto the entire span. The projection preserves all pairings
with vectors in that span, even without an operation of subtraction.
We distinguish existence of orthogonal decompositions from the
executable algorithm. The latter only tests self-pairings for zero.

Symmetry and bilinearity do not preclude a nonzero vector with zero
self-pairing. Over a field, a nonzero self-pairing suffices for projection.
For Gram–Schmidt, anisotropy guarantees that a vanishing
self-pairing indicates a redundant vector. This property uses no order.
Strict positivity is proved separately for the rational dot product.

The output is orthogonal, with no division by a square root.
-/

namespace Tsumugi

universe u v

/-- A linear functional in the second argument for each first argument.
Symmetry yields linearity in the first argument. -/
structure SymmetricForm (K : Type u) (V : Type v) [Semiring K] [AddCommMonoid V] [Module K V] where
  pair : V → LinearMap K V K
  symm (x y : V) : pair x y = pair y x

namespace SymmetricForm
open Subspace

variable {K : Type u} {V : Type v}

section Pairing
variable [Semiring K] [AddCommMonoid V] [Module K V] (B : SymmetricForm K V)

theorem add_left (x y z : V) : B.pair (x + y) z = B.pair x z + B.pair y z := by
  rw [B.symm, (B.pair z).map_add, B.symm z x, B.symm z y]

theorem smul_left (a : K) (x y : V) : B.pair (a • x) y = a * B.pair x y := by
  rw [B.symm, (B.pair y).map_smul, smul_eq_mul, B.symm y x]

def Anisotropic : Prop := ∀ x, B.pair x x = 0 → x = 0

theorem pythagoras {x y : V} (h : B.pair x y = 0) :
    B.pair (x+y) (x+y) = B.pair x x + B.pair y y := by
  rw [B.add_left, (B.pair x).map_add, (B.pair y).map_add, B.symm y x, h, add_zero, zero_add]

/-- The orthogonal complement, with no finite-dimensionality requirement. -/
def perp (S : Subspace K V) : Subspace K V where
  carrier x := ∀ y ∈ S, B.pair y x = 0
  zero_mem y _ := (B.pair y).map_zero
  add_mem := by
    intro x z hx hz y hy
    rw [(B.pair y).map_add, hx y hy, hz y hy, zero_add]
  smul_mem := by
    intro a x hx y hy
    rw [(B.pair y).map_smul, hx y hy, smul_zero]

theorem mem_perp_span (xs : List V) (x : V) :
    x ∈ B.perp (span K xs) ↔ ∀ y ∈ xs, B.pair y x = 0 := by
  constructor
  · exact fun h y hy => h y (mem_span K hy)
  · intro h y hy
    have hle : span K xs ≤ (B.pair x).ker :=
      span_le fun z hz => (B.symm x z).trans (h z hz)
    exact (B.symm y x).trans (hle hy)

theorem le_perp_perp (S : Subspace K V) : S ≤ B.perp (B.perp S) :=
  fun {_} hx _ hy => (B.symm _ _).trans (hy _ hx)

theorem inter_perp_eq_bot (ha : B.Anisotropic) (S : Subspace K V) :
    S.inter (B.perp S) = bot K V := by
  apply Subspace.ext
  intro x
  constructor
  · exact fun h => ha x (h.2 x h.1)
  · intro h
    rw [show x = 0 from h]
    exact (S.inter (B.perp S)).zero_mem

/-- A decomposition suffices, even without a basis or a division operation. -/
theorem perp_perp_of_sum_eq_top (ha : B.Anisotropic) (S : Subspace K V)
    (hs : S.sum (B.perp S) = top K V) : B.perp (B.perp S) = S := by
  apply Subspace.ext
  intro x
  refine ⟨fun hx => ?_, fun h => B.le_perp_perp S h⟩
  have hmem : x ∈ S.sum (B.perp S) := by rw [hs]; trivial
  obtain ⟨p, r, hp, hr, he⟩ := hmem
  have h := hx r hr
  rw [← he, LinearMap.map_add, B.symm r p, hr p hp, zero_add] at h
  rw [← he, ha r h, add_zero]
  exact hp

/-- A supplied left inverse of the self-pairing suffices for projection. -/
def projectionWith (u : V) (c : K) (_hc : c * B.pair u u = 1) : LinearMap K V V where
  toFun x := (B.pair u x * c) • u
  map_add x y := by rw [(B.pair u).map_add, add_mul, add_smul]
  map_smul a x := by rw [(B.pair u).map_smul, smul_eq_mul, mul_assoc, mul_smul]

theorem pair_projectionWith (u : V) (c : K) (hc : c * B.pair u u = 1) (x : V) :
    B.pair u (B.projectionWith u c hc x) = B.pair u x := by
  change B.pair u ((B.pair u x * c) • u) = _
  rw [(B.pair u).map_smul, smul_eq_mul, mul_assoc, hc, mul_one]

theorem projectionWith_idempotent (u : V) (c : K) (hc : c * B.pair u u = 1) (x : V) :
    B.projectionWith u c hc (B.projectionWith u c hc x) = B.projectionWith u c hc x :=
  congrArg (fun a : K => (a * c) • u) (B.pair_projectionWith u c hc x)

theorem projectionWith_ker (u : V) (c : K) (hc : c * B.pair u u = 1) :
    (B.projectionWith u c hc).ker = B.perp (span K [u]) := by
  apply Subspace.ext
  intro x
  rw [LinearMap.mem_ker, B.mem_perp_span]
  constructor
  · intro h y hy
    rw [List.mem_singleton.mp hy, ← B.pair_projectionWith u c hc x, h, LinearMap.map_zero]
  · intro h
    change (B.pair u x * c) • u = 0
    rw [h u (.head _), zero_mul, zero_smul]

/-- Symmetry turns the supplied left inverse into a right inverse on
the self-pairing. No commutativity assumption on all of K is needed. -/
theorem projectionWith_self (u : V) (c : K) (hc : c * B.pair u u = 1) :
    B.projectionWith u c hc u = u := by
  have e := B.symm ((B.pair u u * c) • u) (c • u)
  rw [B.smul_left, LinearMap.map_smul, smul_eq_mul, hc, mul_one, B.smul_left,
    LinearMap.map_smul, smul_eq_mul, mul_assoc, hc, mul_one, hc] at e
  change (B.pair u u * c) • u = u
  rw [e, one_smul]

theorem projectionWith_range (u : V) (c : K) (hc : c * B.pair u u = 1) :
    (B.projectionWith u c hc).range = span K [u] := by
  apply Subspace.ext
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    exact (span K [u]).smul_mem (B.pair u y * c) (mem_span K (.head _))
  · apply span_le
    intro v hv
    rw [List.mem_singleton.mp hv]
    exact ⟨u, B.projectionWith_self u c hc⟩

theorem projectionWith_selfAdjoint (u : V) (c : K) (hc : c * B.pair u u = 1) (x y : V) :
    B.pair (B.projectionWith u c hc x) y = B.pair x (B.projectionWith u c hc y) := by
  have e (v w : V) : B.pair (B.projectionWith u c hc v) w =
      B.pair (B.projectionWith u c hc v) (B.projectionWith u c hc w) := by
    change B.pair ((B.pair u v * c) • u) w =
      B.pair ((B.pair u v * c) • u) (B.projectionWith u c hc w)
    rw [B.smul_left, B.smul_left, B.pair_projectionWith]
  exact (e x y).trans ((B.symm _ _).trans ((e y x).symm.trans (B.symm _ _)))

/-- Inverse data are required only on the supplied list. -/
abbrev Reciprocals (xs : List V) := ∀ u ∈ xs, {c : K // c * B.pair u u = 1}

/-- Sum of the one-dimensional projections. Pairwise orthogonality
makes this a projection onto the span, even without subtraction. -/
def projectionSum : (xs : List V) → B.Reciprocals xs → LinearMap K V V
  | [], _ => 0
  | u :: xs, c =>
    B.projectionWith u (c u (.head _)).val (c u (.head _)).property +
      projectionSum xs (fun v hv => c v (.tail _ hv))

section ProjectionSum
variable {xs : List V} (c : B.Reciprocals xs)

theorem projectionSum_selfAdjoint (x y : V) :
    B.pair (B.projectionSum xs c x) y = B.pair x (B.projectionSum xs c y) := by
  induction xs with
  | nil => rw [projectionSum, LinearMap.zero_apply, LinearMap.zero_apply,
      B.symm, LinearMap.map_zero, LinearMap.map_zero]
  | cons u xs ih =>
    rw [projectionSum, LinearMap.add_apply, LinearMap.add_apply, B.add_left, LinearMap.map_add,
      B.projectionWith_selfAdjoint, ih]

theorem projectionSum_mem (x : V) : B.projectionSum xs c x ∈ span K xs := by
  induction xs with
  | nil => exact (span K []).zero_mem
  | cons u xs ih =>
    rw [projectionSum, LinearMap.add_apply]
    apply (span K (u :: xs)).add_mem
    · exact (span K (u :: xs)).smul_mem (B.pair u x * (c u (.head _)).val)
        (mem_span K (.head _))
    · have h : span K xs ≤ span K (u :: xs) :=
        span_le fun _ hv => mem_span K (.tail _ hv)
      exact h (ih _)

private theorem projectionSum_eq_of_pair {x y : V}
    (h : ∀ u ∈ xs, B.pair u x = B.pair u y) :
    B.projectionSum xs c x = B.projectionSum xs c y := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    rw [projectionSum, LinearMap.add_apply, LinearMap.add_apply,
      ih _ (fun v hv => h v (.tail _ hv))]
    exact congrArg (fun a : K => (a * (c u (.head _)).val) • u + _) (h u (.head _))

variable (hp : xs.Pairwise (fun u v => B.pair u v = 0))

include hp

private theorem projectionSum_generator (v : V) (hv : v ∈ xs) :
    B.projectionSum xs c v = v := by
  induction xs with
  | nil => cases hv
  | cons u xs ih =>
    obtain ⟨hu, ht⟩ := List.pairwise_cons.mp hp
    rw [projectionSum, LinearMap.add_apply]
    rcases List.mem_cons.mp hv with rfl | hv
    · rw [B.projectionWith_self, B.projectionSum_eq_of_pair _ (y := 0)
        (fun w hw => by rw [B.symm, hu w hw, LinearMap.map_zero]), LinearMap.map_zero, add_zero]
    · rw [ih _ ht hv]
      change (B.pair u v * (c u (.head _)).val) • u + v = v
      rw [hu v hv, zero_mul, zero_smul, zero_add]

theorem projectionSum_fixed {x : V} (hx : x ∈ span K xs) :
    B.projectionSum xs c x = x := by
  let P := B.projectionSum xs c
  let fixed : Subspace K V := {
    carrier v := P v = v
    zero_mem := P.map_zero
    add_mem := fun {v w} hv hw => by rw [P.map_add, hv, hw]
    smul_mem := fun a {v} hv => by rw [P.map_smul, hv] }
  exact span_le (S := fixed) (B.projectionSum_generator c hp) hx

/-- In a semimodule, preservation of pairings on the span replaces
the condition that a difference be orthogonal to it. -/
theorem projectionSum_eq_iff (x y : V) :
    B.projectionSum xs c x = y ↔ y ∈ span K xs ∧
      ∀ u ∈ span K xs, B.pair u x = B.pair u y := by
  constructor
  · rintro rfl
    refine ⟨B.projectionSum_mem c _, fun u hu => ?_⟩
    rw [← B.projectionSum_selfAdjoint, B.projectionSum_fixed c hp hu]
  · rintro ⟨hy, he⟩
    exact (B.projectionSum_eq_of_pair c (fun u hu => he u (mem_span K hu))).trans
      (B.projectionSum_fixed c hp hy)

theorem projectionSum_idempotent (x : V) :
    B.projectionSum xs c (B.projectionSum xs c x) = B.projectionSum xs c x :=
  B.projectionSum_fixed c hp (B.projectionSum_mem c x)

theorem projectionSum_range : (B.projectionSum xs c).range = span K xs := by
  apply Subspace.ext
  intro x
  constructor
  · rintro ⟨v, rfl⟩
    exact B.projectionSum_mem c v
  · exact fun hx => ⟨x, B.projectionSum_fixed c hp hx⟩

theorem projectionSum_ker : (B.projectionSum xs c).ker = B.perp (span K xs) := by
  apply Subspace.ext
  intro x
  rw [LinearMap.mem_ker, B.projectionSum_eq_iff c hp]
  simp only [LinearMap.map_zero]
  exact ⟨And.right, fun h => ⟨(span K xs).zero_mem, h⟩⟩

theorem projectionSum_congr {ys : List V} (d : B.Reciprocals ys)
    (hq : ys.Pairwise (fun u v => B.pair u v = 0)) (he : span K xs = span K ys) :
    B.projectionSum xs c = B.projectionSum ys d := by
  apply LinearMap.ext
  intro x
  rw [B.projectionSum_eq_iff c hp, he]
  exact (B.projectionSum_eq_iff d hq _ _).mp rfl

end ProjectionSum

/-- A nonzero, pairwise orthogonal list with no isotropic directions. -/
def Orthogonal (xs : List V) : Prop :=
  (∀ u ∈ xs, B.pair u u ≠ 0) ∧ xs.Pairwise (fun u v => B.pair u v = 0)

private theorem pair_combination_zero {u : V} {xs : List V}
    (h : ∀ v ∈ xs, B.pair u v = 0) (p : Fin xs.length → K) :
    B.pair u (listCombination xs p) = 0 := by
  induction xs with
  | nil => exact (B.pair u).map_zero
  | cons v xs ih =>
    rw [listCombination, LinearMap.map_add, LinearMap.map_smul, h v (.head _),
      smul_zero, zero_add, ih (fun w hw => h w (.tail _ hw))]

/-- Pairing with each direction recovers its coefficient even in the
presence of arbitrary offsets orthogonal to every listed direction. -/
theorem independentMod_of_cancel {xs : List V} {S : Subspace K V}
    (hp : xs.Pairwise (fun u v => B.pair u v = 0))
    (reg : ∀ u ∈ xs, Function.Injective (fun a : K => a * B.pair u u))
    (hS : ∀ u ∈ xs, ∀ x ∈ S, B.pair u x = 0) :
    S.IndependentMod xs := by
  induction xs generalizing S with
  | nil => exact S.independentMod_nil
  | cons u xs ih =>
    obtain ⟨hu, ht⟩ := List.pairwise_cons.mp hp
    intro p q s t hs ht' e
    rw [listCombination, listCombination] at e
    refine Coordinates.splitFin ?_ ?_
    · apply reg u (.head _)
      have k := congrArg (B.pair u) e
      simpa only [LinearMap.map_add, LinearMap.map_smul, smul_eq_mul,
        B.pair_combination_zero hu, hS u (.head _) s hs, hS u (.head _) t ht', add_zero] using k
    · refine ih (S := S.adjoin u) ht (fun v hv => reg v (.tail _ hv)) ?_
        (fun i => p i.succ) (fun i => q i.succ) _ _
        ⟨p Coordinates.first, s, hs, rfl⟩ ⟨q Coordinates.first, t, ht', rfl⟩ ?_
      · rintro v hv _ ⟨a, x, hx, rfl⟩
        rw [LinearMap.map_add, LinearMap.map_smul, B.symm v u, hu v hv,
          hS v (.tail _ hv) x hx, smul_zero, zero_add]
      · rwa [add_comm (p Coordinates.first • u), add_assoc,
          add_comm (q Coordinates.first • u), add_assoc] at e

/-- Over a semiring, cancellation by each self-pairing suffices. -/
theorem independent_of_cancel {xs : List V}
    (hp : xs.Pairwise (fun u v => B.pair u v = 0))
    (reg : ∀ u ∈ xs, Function.Injective (fun a : K => a * B.pair u u)) :
    LinearIndependent K xs := by
  refine B.independentMod_of_cancel hp reg ?_
  intro u _ x hx
  rw [show x = 0 from hx, (B.pair u).map_zero]

end Pairing

section Independence
variable [CommRing K] [AddCommMonoid V] [Module K V] (B : SymmetricForm K V)

/-- Over a ring with zero divisors it is enough for each listed
self-pairing to have trivial annihilator. -/
theorem independent_of_regular {xs : List V}
    (hp : xs.Pairwise (fun u v => B.pair u v = 0))
    (reg : ∀ u ∈ xs, ∀ a : K, a * B.pair u u = 0 → a = 0) :
    LinearIndependent K xs := by
  apply B.independent_of_cancel hp
  intro u hu a b h
  apply (add_neg_eq_zero_iff a b).mp
  apply reg u hu
  dsimp only at h
  rw [add_mul, neg_mul, h, add_neg_cancel]

theorem independent [IsField K] {xs : List V} (ho : B.Orthogonal xs) :
    LinearIndependent K xs := by
  apply B.independent_of_regular ho.2
  intro u hu a h
  rw [mul_comm] at h
  exact mul_left_cancel₀ (ho.1 u hu) (h.trans (mul_zero _).symm)

end Independence

section Projection
variable [Field K] [AddCommMonoid V] [Module K V] (B : SymmetricForm K V)

/-- The one-dimensional projection u B(u,x) / B(u,u). Only the
direction u must have nonzero self-pairing. -/
def projection (u : V) (hu : B.pair u u ≠ 0) : LinearMap K V V :=
  B.projectionWith u (Field.inv _ hu) (inv_mul_cancel _ hu)

theorem projection_apply (u : V) (hu : B.pair u u ≠ 0) (x : V) :
    B.projection u hu x = quotient (B.pair u x) (B.pair u u) hu • u := rfl

def projectOn (ha : B.Anisotropic) (u : V) (hu : u ≠ 0) : LinearMap K V V :=
  B.projection u (fun e => hu (ha u e))

theorem pair_projection (u : V) (hu : B.pair u u ≠ 0) (x : V) :
    B.pair u (B.projection u hu x) = B.pair u x := by
  rw [projection_apply, (B.pair u).map_smul, smul_eq_mul, quotient_mul]

theorem projection_idempotent (u : V) (hu : B.pair u u ≠ 0) (x : V) :
    B.projection u hu (B.projection u hu x) = B.projection u hu x := by
  rw [projection_apply, pair_projection, projection_apply]

end Projection

section Decomposition
variable [CommRing K] [AddCommGroup V] [Module K V] (B : SymmetricForm K V)

/-- Propagate an existing decomposition along finitely many generators.
Only the scalar equations for the individual residuals need solutions.
No coherent selection of reciprocals is made. -/
private theorem decompose_spanFrom
    (solve : ∀ r v : V, ∃ c : K, c * B.pair r r = B.pair r v)
    (xs : List V) (S : Subspace K V)
    (hs : ∀ x, x ∈ S.sum (B.perp S)) :
    ∀ x, x ∈ (S.spanFrom xs).sum (B.perp (S.spanFrom xs)) := by
  induction xs generalizing S with
  | nil => exact hs
  | cons u xs ih =>
    apply ih (S.adjoin u)
    intro x
    obtain ⟨s, r, hsx, hr, hu⟩ := hs u
    obtain ⟨t, v, ht, hv, hx⟩ := hs x
    obtain ⟨c, hc⟩ := solve r v
    have hm : r ∈ S.adjoin u := by
      have h := (S.adjoin u).add_mem
        ((S.adjoin u).neg_mem (S.le_adjoin u hsx)) (S.mem_adjoin u)
      have he : -s + u = r := by rw [← hu, neg_add_cancel_left]
      rw [he] at h
      exact h
    have hv' := (B.perp S).add_mem hv ((B.perp S).neg_mem ((B.perp S).smul_mem c hr))
    have hperp : B.pair r (v + -(c • r)) = 0 := by
      rw [LinearMap.map_add, LinearMap.map_neg, LinearMap.map_smul, smul_eq_mul,
        hc, add_neg_cancel]
    refine ⟨t + c • r, v + -(c • r),
      (S.adjoin u).add_mem (S.le_adjoin u ht) ((S.adjoin u).smul_mem c hm), ?_, ?_⟩
    · rintro _ ⟨a, w, hw, rfl⟩
      have he : B.pair u (v + -(c • r)) = 0 := by
        rw [← hu, B.add_left, hv' s hsx, hperp, zero_add]
      rw [B.add_left, B.smul_left, he, hv' w hw, mul_zero, zero_add]
    · rw [add_add_add_comm, add_neg_cancel, add_zero, hx]

theorem span_sum_perp_of_solvable
    (solve : ∀ r v : V, ∃ c : K, c * B.pair r r = B.pair r v) (xs : List V) :
    (span K xs).sum (B.perp (span K xs)) = top K V := by
  apply Subspace.ext
  intro x
  refine ⟨fun _ => trivial, fun _ => B.decompose_spanFrom solve xs (bot K V) ?_ x⟩
  intro v
  refine ⟨0, v, rfl, ?_, zero_add _⟩
  intro y hy
  rw [show y = 0 from hy, B.symm, LinearMap.map_zero]

/-- Only a local disjunction for each self-pairing and existence of
reciprocals are required for this statement about subspaces. -/
theorem span_perp_complement_of_split [IsField K]
    (splitSelf : ∀ r : V, B.pair r r = 0 ∨ B.pair r r ≠ 0)
    (ha : B.Anisotropic) (xs : List V) :
    (span K xs).inter (B.perp (span K xs)) = bot K V ∧
      (span K xs).sum (B.perp (span K xs)) = top K V := by
  refine ⟨B.inter_perp_eq_bot ha _, B.span_sum_perp_of_solvable ?_ xs⟩
  intro r v
  cases splitSelf r with
  | inl h =>
    refine ⟨0, ?_⟩
    rw [zero_mul, ha _ h, B.symm, LinearMap.map_zero]
  | inr h =>
    obtain ⟨b,hb⟩ := IsField.exists_inv (B.pair r r) h
    refine ⟨B.pair r v * b, ?_⟩
    rw [mul_assoc, mul_comm b, hb, mul_one]

variable [IsField K] [∀ u : V, Decidable (B.pair u u = 0)]

theorem span_perp_complement (ha : B.Anisotropic) (xs : List V) :
    (span K xs).inter (B.perp (span K xs)) = bot K V ∧
      (span K xs).sum (B.perp (span K xs)) = top K V :=
  B.span_perp_complement_of_split (fun r => Decidable.em (B.pair r r = 0)) ha xs

theorem perp_perp_span (ha : B.Anisotropic) (xs : List V) :
    B.perp (B.perp (span K xs)) = span K xs :=
  B.perp_perp_of_sum_eq_top ha _ (B.span_perp_complement ha xs).2

end Decomposition

section Algorithm
variable [Field K] [AddCommGroup V] [Module K V] (B : SymmetricForm K V)

theorem pair_residual (u : V) (hu : B.pair u u ≠ 0) (x : V) :
    B.pair u (x + -B.projection u hu x) = 0 := by
  rw [(B.pair u).map_add, (B.pair u).map_neg, pair_projection, add_neg_cancel]

variable [∀ u : V, Decidable (B.pair u u = 0)]

/-- The accumulator contains only directions with nonzero self-pairing. -/
private def residual : List V → V → V
  | [], x => x
  | u :: us, x =>
    if h : B.pair u u = 0 then residual us x
    else residual us (x + -B.projection u h x)

/-- Removing directions already in S preserves and reflects membership. -/
private theorem residual_mem (S : Subspace K V) {us : List V}
    (hs : ∀ u ∈ us, u ∈ S) (x : V) : B.residual us x ∈ S ↔ x ∈ S := by
  induction us generalizing x with
  | nil => exact Iff.rfl
  | cons u us ih =>
    have ht := ih (fun v hv => hs v (.tail _ hv))
    rw [residual]
    split
    · exact ht x
    · next hu =>
      rw [ht]
      have hp : B.projection u hu x ∈ S := by
        rw [B.projection_apply]
        exact S.smul_mem _ (hs u (.head _))
      constructor
      · intro h
        have h' := S.add_mem h hp
        rwa [add_assoc, neg_add_cancel, add_zero] at h'
      · exact fun h => S.add_mem h (S.neg_mem hp)

private theorem residual_perp {us : List V} (ho : B.Orthogonal us) (x : V) :
    ∀ u ∈ us, B.pair u (B.residual us x) = 0 := by
  induction us generalizing x with
  | nil => intro _ h; cases h
  | cons u us ih =>
    obtain ⟨hne, hp⟩ := ho
    obtain ⟨hu, ht⟩ := List.pairwise_cons.mp hp
    rw [residual]
    split
    · next h => exact False.elim (hne u (.head _) h)
    · next h =>
      rw [List.forall_mem_cons]
      exact ⟨(B.residual_mem (B.pair u).ker (us := us) hu _).mpr (B.pair_residual u h x),
        ih ⟨fun v hv => hne v (.tail _ hv), ht⟩ _⟩

private def step (us : List V) (x : V) : List V :=
  let y := B.residual us x
  if B.pair y y = 0 then us else us ++ [y]

private theorem step_orthogonal {us : List V} (ho : B.Orthogonal us) (x : V) :
    B.Orthogonal (B.step us x) := by
  dsimp only [step]
  split
  · exact ho
  · next h =>
    constructor
    · rw [List.forall_mem_append]
      exact ⟨ho.1, fun _ hx => (List.mem_singleton.mp hx).symm ▸ h⟩
    · apply List.pairwise_append.mpr
      refine ⟨ho.2, List.pairwise_singleton _ _, ?_⟩
      intro u hu v hv
      rw [List.mem_singleton.mp hv]
      exact B.residual_perp ho x u hu

private theorem step_mem (ha : B.Anisotropic) (S : Subspace K V) (us : List V) (x : V) :
    (∀ u ∈ B.step us x, u ∈ S) ↔ (∀ u ∈ us, u ∈ S) ∧ x ∈ S := by
  dsimp only [step]
  split
  · next h =>
    refine ⟨fun hu => ⟨hu, (B.residual_mem S hu x).mp ?_⟩, And.left⟩
    rw [ha _ h]
    exact S.zero_mem
  · rw [List.forall_mem_append]
    exact ⟨fun h => ⟨h.1, (B.residual_mem S h.1 x).mp (h.2 _ (.head _))⟩,
      fun h => ⟨h.1, fun y hy => (List.mem_singleton.mp hy).symm ▸
        (B.residual_mem S h.1 x).mpr h.2⟩⟩

private theorem fold_mem (ha : B.Anisotropic) (S : Subspace K V) (us xs : List V) :
    (∀ u ∈ xs.foldl B.step us, u ∈ S) ↔ (∀ u ∈ us, u ∈ S) ∧ ∀ x ∈ xs, x ∈ S := by
  induction xs generalizing us with
  | nil => exact ⟨fun h => ⟨h, fun _ e => nomatch e⟩, And.left⟩
  | cons x xs ih =>
    rw [List.foldl_cons, ih, B.step_mem ha, List.forall_mem_cons, and_assoc]

/-- Modified Gram–Schmidt. Visit vectors from left to right, skipping
zero or dependent inputs. The anisotropy proof ensures that only an
actual zero residual is discarded. -/
def gramSchmidt (_ha : B.Anisotropic) (xs : List V) : List V :=
  xs.foldl B.step []

theorem gramSchmidt_orthogonal (ha : B.Anisotropic) (xs : List V) :
    B.Orthogonal (B.gramSchmidt ha xs) := by
  suffices ∀ us, B.Orthogonal us → B.Orthogonal (xs.foldl B.step us) from
    this [] ⟨(fun _ h => nomatch h), .nil⟩
  induction xs with
  | nil => exact fun _ h => h
  | cons x xs ih => exact fun us h => ih (B.step us x) (B.step_orthogonal h x)

theorem gramSchmidt_span (ha : B.Anisotropic) (xs : List V) :
    span K (B.gramSchmidt ha xs) = span K xs := by
  apply Subspace.ext
  intro v
  constructor
  · apply span_le
    exact (B.fold_mem ha (span K xs) [] xs).mpr
      ⟨(fun _ h => nomatch h), fun _ h => mem_span K h⟩
  · apply span_le
    exact ((B.fold_mem ha (span K (B.gramSchmidt ha xs)) [] xs).mp
      (fun _ h => mem_span K h)).2

theorem gramSchmidt_basis (ha : B.Anisotropic) (xs : List V) :
    (span K xs).IsBasis (B.gramSchmidt ha xs) :=
  ⟨B.independent (B.gramSchmidt_orthogonal ha xs), B.gramSchmidt_span ha xs⟩

private theorem removed_mem (S : Subspace K V) {us : List V}
    (hs : ∀ u ∈ us, u ∈ S) (x : V) : x + -B.residual us x ∈ S := by
  induction us generalizing x with
  | nil =>
    rw [residual, add_neg_cancel]
    exact S.zero_mem
  | cons u us ih =>
    have ht := ih (fun v hv => hs v (.tail _ hv))
    rw [residual]
    split
    · exact ht x
    · next hu =>
      have hp : B.projection u hu x ∈ S := by
        rw [B.projection_apply]
        exact S.smul_mem _ (hs u (.head _))
      have h := S.add_mem hp (ht (x + -B.projection u hu x))
      rwa [← add_assoc, add_left_comm, add_neg_cancel, add_zero] at h

private def residualMap (us : List V) : LinearMap K V V where
  toFun := B.residual us
  map_add x y := by
    induction us generalizing x y with
    | nil => rfl
    | cons u us ih =>
      rw [residual, residual, residual]
      split
      · exact ih _ _
      · rw [LinearMap.map_add, neg_add, add_add_add_comm, ih]
  map_smul a x := by
    induction us generalizing x with
    | nil => rfl
    | cons u us ih =>
      rw [residual, residual]
      split
      · exact ih _
      · rw [LinearMap.map_smul, ← smul_neg, ← smul_add, ih]

/-- Orthogonal projection onto the span of a possibly redundant list.
The empty list gives projection onto zero. -/
def projectSpan (ha : B.Anisotropic) (xs : List V) : LinearMap K V V :=
  LinearMap.id K V + -B.residualMap (B.gramSchmidt ha xs)

private theorem projectSpan_apply (ha : B.Anisotropic) (xs : List V) (x : V) :
    B.projectSpan ha xs x = x + -B.residual (B.gramSchmidt ha xs) x := by
  rw [projectSpan, LinearMap.add_apply, LinearMap.neg_apply]
  rfl

theorem projectSpan_mem (ha : B.Anisotropic) (xs : List V) (x : V) :
    B.projectSpan ha xs x ∈ span K xs := by
  rw [projectSpan_apply]
  apply B.removed_mem
  intro u hu
  have h := mem_span K hu
  rwa [B.gramSchmidt_span] at h

theorem projectSpan_perp (ha : B.Anisotropic) (xs : List V) (x : V) :
    x + -B.projectSpan ha xs x ∈ B.perp (span K xs) := by
  rw [projectSpan_apply, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
  have h := (B.mem_perp_span _ _).mpr (B.residual_perp (B.gramSchmidt_orthogonal ha xs) x)
  rwa [B.gramSchmidt_span] at h

theorem projectSpan_eq_iff (ha : B.Anisotropic) (xs : List V) (x y : V) :
    B.projectSpan ha xs x = y ↔ y ∈ span K xs ∧ x + -y ∈ B.perp (span K xs) := by
  constructor
  · rintro rfl
    exact ⟨B.projectSpan_mem ha xs x, B.projectSpan_perp ha xs x⟩
  · rintro ⟨hy, hxy⟩
    have hd := (span K xs).add_mem (B.projectSpan_mem ha xs x) ((span K xs).neg_mem hy)
    have hp := (B.perp (span K xs)).add_mem hxy
      ((B.perp (span K xs)).neg_mem (B.projectSpan_perp ha xs x))
    rw [neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add, add_comm] at hp
    exact (add_neg_eq_zero_iff _ _).mp (ha _ (hp _ hd))

theorem projectSpan_idempotent (ha : B.Anisotropic) (xs : List V) (x : V) :
    B.projectSpan ha xs (B.projectSpan ha xs x) = B.projectSpan ha xs x := by
  apply (B.projectSpan_eq_iff ha xs _ _).mpr
  rw [add_neg_cancel]
  exact ⟨B.projectSpan_mem ha xs x, (B.perp (span K xs)).zero_mem⟩

theorem projectSpan_range (ha : B.Anisotropic) (xs : List V) :
    (B.projectSpan ha xs).range = span K xs := by
  apply Subspace.ext
  intro x
  constructor
  · rintro ⟨y, rfl⟩
    exact B.projectSpan_mem ha xs y
  · intro hx
    refine ⟨x, (B.projectSpan_eq_iff ha xs x x).mpr ⟨hx, ?_⟩⟩
    rw [add_neg_cancel]
    exact (B.perp (span K xs)).zero_mem

theorem projectSpan_ker (ha : B.Anisotropic) (xs : List V) :
    (B.projectSpan ha xs).ker = B.perp (span K xs) := by
  apply Subspace.ext
  intro x
  rw [LinearMap.mem_ker, B.projectSpan_eq_iff, neg_zero, add_zero]
  exact ⟨And.right, fun h => ⟨(span K xs).zero_mem, h⟩⟩

theorem projectSpan_selfAdjoint (ha : B.Anisotropic) (xs : List V) (x y : V) :
    B.pair (B.projectSpan ha xs x) y = B.pair x (B.projectSpan ha xs y) := by
  have e (u v : V) : B.pair (B.projectSpan ha xs u) v =
      B.pair (B.projectSpan ha xs u) (B.projectSpan ha xs v) := by
    have h := B.projectSpan_perp ha xs v _ (B.projectSpan_mem ha xs u)
    rwa [LinearMap.map_add, LinearMap.map_neg, add_neg_eq_zero_iff] at h
  exact (e x y).trans ((B.symm _ _).trans ((e y x).symm.trans (B.symm _ _)))

/-- On a field the algorithm agrees with the semiring construction for
any orthogonal generating list with supplied reciprocals. -/
theorem projectSpan_eq_projectionSum (ha : B.Anisotropic) (xs : List V)
    {ys : List V} (c : B.Reciprocals ys) (hp : ys.Pairwise (fun u v => B.pair u v = 0))
    (he : span K xs = span K ys) : B.projectSpan ha xs = B.projectionSum ys c := by
  apply LinearMap.ext
  intro x
  symm
  rw [B.projectionSum_eq_iff c hp, ← he]
  refine ⟨B.projectSpan_mem ha xs x, fun u hu => ?_⟩
  have e := B.projectSpan_perp ha xs x u hu
  rwa [LinearMap.map_add, LinearMap.map_neg, add_neg_eq_zero_iff] at e

/-- Changing generators cannot change the projection. -/
theorem projectSpan_congr (ha : B.Anisotropic) {xs ys : List V}
    (h : span K xs = span K ys) : B.projectSpan ha xs = B.projectSpan ha ys := by
  apply LinearMap.ext
  intro x
  rw [B.projectSpan_eq_iff ha xs, h]
  exact ⟨B.projectSpan_mem ha ys x, B.projectSpan_perp ha ys x⟩

theorem gramSchmidt_length_of_independent (ha : B.Anisotropic) {xs : List V}
    (h : LinearIndependent K xs) : (B.gramSchmidt ha xs).length = xs.length :=
  (B.gramSchmidt_basis ha xs).length_eq ⟨h, rfl⟩

theorem distance_decomposition (ha : B.Anisotropic) (xs : List V) (x y : V)
    (hy : y ∈ span K xs) :
    let p := B.projectSpan ha xs x
    B.pair (x + -y) (x + -y) =
      B.pair (x + -p) (x + -p) + B.pair (p + -y) (p + -y) := by
  let p := B.projectSpan ha xs x
  have hv : p + -y ∈ span K xs :=
    (span K xs).add_mem (B.projectSpan_mem ha xs x) ((span K xs).neg_mem hy)
  have h := B.pythagoras ((B.symm (x + -p) (p + -y)).trans
    (B.projectSpan_perp ha xs x _ hv))
  rw [add_assoc, neg_add_cancel_left] at h
  exact h

end Algorithm

/-- The standard symmetric bilinear form. Over a general commutative semiring it
may have nonzero vectors with zero self-pairing. -/
def dot (K : Type u) [CommSemiring K] (n : Nat) : SymmetricForm K (Fin n → K) where
  pair x :=
    { toFun y := fsum fun i => x i * y i
      map_add y z := by
        change fsum (fun i => x i * (y i + z i)) = _
        simp only [mul_add, fsum_add]
      map_smul a y := by
        change fsum (fun i => x i * (a * y i)) = a * _
        rw [mul_fsum]
        exact congrArg fsum (funext fun i => mul_left_comm (x i) a (y i)) }
  symm x y := congrArg fsum (funext fun i => mul_comm (x i) (y i))

theorem dot_apply [CommSemiring K] {n : Nat} (x y : Fin n → K) :
    (dot K n).pair x y = fsum (fun i => x i * y i) := rfl

theorem rational_dot_nonneg {n : Nat} (x : Fin n → Rational) :
    0 ≤ (dot Rational n).pair x x := by
  rw [dot_apply]
  induction n with
  | zero => exact Rational.le_refl 0
  | succ n ih =>
    have h := (Rational.add_le_add_left (x 0 * x 0)).mpr (ih (fun i => x i.succ))
    rw [add_zero] at h
    exact Rational.le_trans (Rational.sq_nonneg (x 0)) h

theorem rational_dot_anisotropic (n : Nat) : (dot Rational n).Anisotropic := by
  induction n with
  | zero => exact fun _ _ => funext fun i => Fin.elim0 i
  | succ n ih =>
    intro x hx
    let y := fun i : Fin n => x i.succ
    have h := (Rational.add_le_add_left (x 0 * x 0)).mpr (rational_dot_nonneg y)
    change x 0 * x 0 + (dot Rational n).pair y y = 0 at hx
    rw [add_zero, hx] at h
    have hz := Rational.le_antisymm h (Rational.sq_nonneg (x 0))
    rw [hz, zero_add] at hx
    funext i
    induction i using Fin.cases with
    | zero => exact Decidable.byContradiction fun he => mul_ne_zero he he hz
    | succ i => exact congrFun (ih y hx) i

/-- A separate order-theoretic result, stronger than anisotropy alone. -/
theorem rational_dot_pos {n : Nat} (x : Fin n → Rational) (hx : x ≠ 0) :
    0 < (dot Rational n).pair x x :=
  Rational.lt_iff.mpr ⟨rational_dot_nonneg x, fun he =>
    hx (rational_dot_anisotropic n x he.symm)⟩

/-- Cauchy–Schwarz in squared form. The zero direction is handled
before introducing its reciprocal. -/
theorem rational_cauchy_schwarz {n : Nat} (x y : Fin n → Rational) :
    let B := dot Rational n
    B.pair x y * B.pair x y ≤ B.pair x x * B.pair y y := by
  let B := dot Rational n
  change B.pair x y * B.pair x y ≤ B.pair x x * B.pair y y
  cases Decidable.em (B.pair y y = 0) with
  | inl h =>
    rw [h, mul_zero, rational_dot_anisotropic n y h, LinearMap.map_zero, mul_zero]
    exact Rational.le_refl _
  | inr h =>
    let p := B.projection y h x
    have hperp : B.pair p (x + -p) = 0 := by
      change B.pair (B.projection y h x) (x + -p) = 0
      rw [B.projection_apply, B.smul_left, show B.pair y (x + -p) = 0 from B.pair_residual y h x,
        mul_zero]
    have hpy := B.pythagoras hperp
    rw [add_left_comm, add_neg_cancel, add_zero] at hpy
    have hp := (Rational.add_le_add_left (B.pair p p)).mpr (rational_dot_nonneg (x + -p))
    rw [add_zero, ← hpy] at hp
    have he : B.pair p p = quotient (B.pair y x) (B.pair y y) h * B.pair y x := by
      change B.pair (B.projection y h x) p = _
      rw [B.projection_apply, B.smul_left, show B.pair y p = B.pair y x from B.pair_projection y h x]
    have hm := Rational.mul_le_mul_of_nonneg_left hp (rational_dot_nonneg y)
    change B.pair y y * B.pair p p ≤ B.pair y y * B.pair x x at hm
    rw [he, ← mul_assoc, mul_comm (B.pair y y), quotient_mul, B.symm y x,
      mul_comm (B.pair y y)] at hm
    exact hm

/-- Squared Euclidean distance over the rationals. -/
def squaredDistance {n : Nat} (x y : Fin n → Rational) : Rational :=
  (dot Rational n).pair (x + -y) (x + -y)

/-- The orthogonal projection is the unique best approximation.
The comparison uses squared distance, so no extension of ℚ is needed. -/
theorem rational_best_approximation {n : Nat} (xs : List (Fin n → Rational))
    (x y : Fin n → Rational) (hy : y ∈ span Rational xs) :
    let p := (dot Rational n).projectSpan (rational_dot_anisotropic n) xs x
    squaredDistance x p ≤ squaredDistance x y ∧
      (squaredDistance x p = squaredDistance x y ↔ p = y) := by
  let p := (dot Rational n).projectSpan (rational_dot_anisotropic n) xs x
  have he : squaredDistance x y = squaredDistance x p + squaredDistance p y :=
    (dot Rational n).distance_decomposition (rational_dot_anisotropic n) xs x y hy
  constructor
  · have h := (Rational.add_le_add_left (squaredDistance x p)).mpr
      (rational_dot_nonneg (p + -y))
    rw [add_zero] at h
    rw [he]
    exact h
  · change squaredDistance x p = squaredDistance x y ↔ p = y
    constructor
    · intro h
      have hz : squaredDistance p y = 0 :=
        add_left_cancel (he.symm.trans (h.symm.trans (add_zero _).symm))
      exact (add_neg_eq_zero_iff _ _).mp (rational_dot_anisotropic n _ hz)
    · exact fun h => congrArg (squaredDistance x) h

end SymmetricForm
end Tsumugi
