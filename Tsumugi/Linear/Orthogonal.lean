import Tsumugi.Linear.Basis
import Tsumugi.Linear.Operations
import Tsumugi.Linear.Quotient.Sum
import Tsumugi.Algebra.Numbers

/-!
# Orthogonalization over a field

Symmetry and bilinearity do not preclude a nonzero vector with zero
self-pairing. Projection onto one direction takes exactly a nonzero
self-pairing. For Gram–Schmidt, anisotropy guarantees that a vanishing
self-pairing indicates a redundant vector. This property uses no order.
Strict positivity is proved separately for the rational dot product.

All projections and the basis construction use only field operations.
The output is orthogonal, with no division by a square root.
-/

namespace Tsumugi

universe u v

/-- A linear functional in the second argument for each first argument.
Symmetry yields linearity in the first argument. -/
structure SymmetricForm (K : Type u) (V : Type v) [Field K] [AddCommGroup V] [Module K V] where
  pair : V → LinearMap K V K
  symm (x y : V) : pair x y = pair y x

namespace SymmetricForm
open Subspace

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
  (B : SymmetricForm K V)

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

/-- The one-dimensional projection u B(u,x) / B(u,u). Only the
direction u must have nonzero self-pairing. -/
def projection (u : V) (hu : B.pair u u ≠ 0) : LinearMap K V V where
  toFun x := quotient (B.pair u x) (B.pair u u) hu • u
  map_add x y := by
    rw [(B.pair u).map_add, quotient, quotient, quotient, add_mul, add_smul]
  map_smul a x := by
    rw [(B.pair u).map_smul, smul_eq_mul, quotient, quotient, mul_assoc, mul_smul]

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

theorem pair_residual (u : V) (hu : B.pair u u ≠ 0) (x : V) :
    B.pair u (x + -B.projection u hu x) = 0 := by
  rw [(B.pair u).map_add, (B.pair u).map_neg, pair_projection, add_neg_cancel]

/-- A nonzero, pairwise orthogonal list with no isotropic directions. -/
def Orthogonal (xs : List V) : Prop :=
  (∀ u ∈ xs, B.pair u u ≠ 0) ∧ xs.Pairwise (fun u v => B.pair u v = 0)

private theorem independent_over {xs : List V} {S : Subspace K V}
    (ho : B.Orthogonal xs) (hS : ∀ u ∈ xs, ∀ x ∈ S, B.pair u x = 0) :
    S.IndependentOver xs := by
  induction xs generalizing S with
  | nil => trivial
  | cons u xs ih =>
    obtain ⟨hne, hp⟩ := ho
    obtain ⟨hu, ht⟩ := List.pairwise_cons.mp hp
    constructor
    · intro a ha
      have h := hS u (.head _) _ ha
      rw [(B.pair u).map_smul, smul_eq_mul, mul_comm] at h
      exact mul_left_cancel₀ (hne u (.head _)) (h.trans (mul_zero _).symm)
    · apply ih ⟨fun v hv => hne v (.tail _ hv), ht⟩
      rintro v hv _ ⟨a, x, hx, rfl⟩
      rw [(B.pair v).map_add, (B.pair v).map_smul, B.symm v u, hu v hv,
        hS v (.tail _ hv) x hx, smul_zero, zero_add]

theorem independent {xs : List V} (ho : B.Orthogonal xs) : LinearIndependent K xs := by
  refine B.independent_over ho ?_
  intro u _ x hx
  rw [show x = 0 from hx, (B.pair u).map_zero]

section Algorithm
variable [DecidableEq K]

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

/-- Every finite span has an orthogonal direct complement, even if the
ambient space has no given finite basis. -/
theorem span_perp_complement (ha : B.Anisotropic) (xs : List V) :
    (span K xs).inter (B.perp (span K xs)) = bot K V ∧
      (span K xs).sum (B.perp (span K xs)) = top K V := by
  constructor
  · apply Subspace.ext
    intro x
    constructor
    · exact fun h => ha x (h.2 x h.1)
    · intro h
      rw [show x = 0 from h]
      exact ((span K xs).inter (B.perp (span K xs))).zero_mem
  · apply Subspace.ext
    intro x
    refine ⟨fun _ => trivial, fun _ =>
      ⟨_, _, B.projectSpan_mem ha xs x, B.projectSpan_perp ha xs x, ?_⟩⟩
    rw [add_left_comm, add_neg_cancel, add_zero]

/-- Finite spans equal their double orthogonal complements. -/
theorem perp_perp_span (ha : B.Anisotropic) (xs : List V) :
    B.perp (B.perp (span K xs)) = span K xs := by
  apply Subspace.ext
  intro x
  constructor
  · intro hx
    have hr := B.projectSpan_perp ha xs x
    have h₁ := hx _ hr
    have h₂ := (B.symm _ _).trans (hr _ (B.projectSpan_mem ha xs x))
    have he : x + -B.projectSpan ha xs x = 0 := by
      apply ha
      rw [LinearMap.map_add, LinearMap.map_neg, h₁, h₂, neg_zero, zero_add]
    rw [(add_neg_eq_zero_iff _ _).mp he]
    exact B.projectSpan_mem ha xs x
  · exact fun hx y hy => (B.symm _ _).trans (hy _ hx)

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

/-- The standard symmetric bilinear form. Over a general field it
may have nonzero vectors with zero self-pairing. -/
def dot (K : Type u) [Field K] (n : Nat) : SymmetricForm K (Fin n → K) where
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

theorem dot_apply {n : Nat} (x y : Fin n → K) :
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
