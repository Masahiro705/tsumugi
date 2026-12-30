import Tsumugi.Linear.Subspace
import Tsumugi.Linear.Finite

/-!
# Finite spans built by adjoining one vector

A list keeps order and repetitions. Membership in a span is a proposition
with finite coefficients as witnesses. No membership test is assumed.
-/

namespace Tsumugi

universe u v w

variable {K : Type u} {V : Type v} {W : Type w}

namespace Subspace

variable [Semiring K] [AddCommMonoid V] [Module K V]

/-- Adjoin one vector. Membership gives a coefficient and a remainder. -/
def adjoin (S : Subspace K V) (x : V) : Subspace K V where
  carrier y := ∃ (a : K) (z : V), z ∈ S ∧ y = a • x + z
  zero_mem := ⟨0, 0, S.zero_mem, by rw [zero_smul, zero_add]⟩
  add_mem := by
    rintro _ _ ⟨a, z, hz, rfl⟩ ⟨b, w, hw, rfl⟩
    refine ⟨a + b, z + w, S.add_mem hz hw, ?_⟩
    rw [add_smul, add_add_add_comm]
  smul_mem := by
    rintro b _ ⟨a, z, hz, rfl⟩
    exact ⟨b * a, b • z, S.smul_mem b hz, by rw [smul_add, mul_smul]⟩

variable {S T : Subspace K V} {x y : V}

theorem le_adjoin (S : Subspace K V) (x : V) : S ≤ S.adjoin x :=
  fun {_} h => ⟨0, _, h, by rw [zero_smul, zero_add]⟩

theorem mem_adjoin (S : Subspace K V) (x : V) : x ∈ S.adjoin x :=
  ⟨1, 0, S.zero_mem, by rw [one_smul, add_zero]⟩

theorem adjoin_le (h : S ≤ T) (hx : x ∈ T) : S.adjoin x ≤ T := by
  rintro _ ⟨a, z, hz, rfl⟩
  exact T.add_mem (T.smul_mem a hx) (h hz)

/-- Extend an existing subspace in the given order. -/
def spanFrom (S : Subspace K V) : List V → Subspace K V
  | [] => S
  | x :: xs => (S.adjoin x).spanFrom xs

theorem le_spanFrom (S : Subspace K V) (xs : List V) : S ≤ S.spanFrom xs := by
  induction xs generalizing S with
  | nil => exact fun {_} h => h
  | cons x xs ih => exact fun {_} h => ih (S.adjoin x) (S.le_adjoin x h)

theorem mem_spanFrom (S : Subspace K V) {xs : List V} (hx : x ∈ xs) :
    x ∈ S.spanFrom xs := by
  induction hx generalizing S with
  | head ys => exact (S.adjoin x).le_spanFrom ys (S.mem_adjoin x)
  | tail y _ ih => exact ih (S.adjoin y)

theorem spanFrom_le {xs : List V} (h : S ≤ T) (hs : ∀ v ∈ xs, v ∈ T) :
    S.spanFrom xs ≤ T := by
  induction xs generalizing S with
  | nil => exact h
  | cons x xs ih =>
    exact ih (adjoin_le h (hs x (.head _))) fun v hv => hs v (.tail _ hv)

theorem spanFrom_mono (h : S ≤ T) (xs : List V) : S.spanFrom xs ≤ T.spanFrom xs :=
  spanFrom_le (fun {_} hv => T.le_spanFrom xs (h hv)) (fun _ hv => T.mem_spanFrom hv)

theorem spanFrom_append (S : Subspace K V) (xs ys : List V) :
    S.spanFrom (xs ++ ys) = (S.spanFrom xs).spanFrom ys := by
  induction xs generalizing S with
  | nil => rfl
  | cons x xs ih => exact ih (S.adjoin x)

/-- The finite span, with scalar semiring specified before the generators. -/
def span (K : Type u) [Semiring K] [Module K V] (xs : List V) : Subspace K V :=
  (bot K V).spanFrom xs

theorem mem_span (K : Type u) [Semiring K] [Module K V] {xs : List V} (hx : x ∈ xs) :
    x ∈ span K xs :=
  (bot K V).mem_spanFrom hx

theorem span_le {xs : List V} (h : ∀ v ∈ xs, v ∈ S) : span K xs ≤ S := by
  refine spanFrom_le ?_ h
  intro x hx
  rw [show x = 0 from hx]
  exact S.zero_mem

/-- Sequential test: a scalar multiple of a new vector can lie in the
previous span only with zero coefficient. Equivalent to IndependentMod
over rings. On semimodules this test alone does not certify freeness. -/
def IndependentOver (S : Subspace K V) : List V → Prop
  | [] => True
  | x :: xs => (∀ a : K, a • x ∈ S → a = 0) ∧ (S.adjoin x).IndependentOver xs

theorem independentOver_append {xs ys : List V} :
    S.IndependentOver (xs ++ ys) ↔ S.IndependentOver xs ∧ (S.spanFrom xs).IndependentOver ys := by
  induction xs generalizing S with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, And.right⟩
  | cons x xs ih =>
    change (_ ∧ (S.adjoin x).IndependentOver (xs ++ ys)) ↔ (_ ∧ _) ∧ _
    rw [ih]
    exact and_assoc.symm

/-- Equality of combinations modulo the congruence of S forces equality
at every position. Keep repetitions and the two offsets separately. -/
def IndependentMod (S : Subspace K V) (xs : List V) : Prop :=
  ∀ (p q : Fin xs.length → K) (s t : V), s ∈ S → t ∈ S →
    listCombination xs p + s = listCombination xs q + t → ∀ j, p j = q j

theorem independentMod_nil (S : Subspace K V) : S.IndependentMod [] :=
  fun _ _ _ _ _ _ _ j => Fin.elim0 j

end Subspace

section Combination
open Coordinates
variable [Semiring K] [AddCommMonoid V] [Module K V]

theorem listCombination_congr {xs : List V} {p q : Fin xs.length → K}
    (h : ∀ j, p j = q j) : listCombination xs p = listCombination xs q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have t := ih (p := fun i => p i.succ) (q := fun i => q i.succ) (fun i => h i.succ)
    rw [listCombination, listCombination, h first, t]

theorem listCombination_zero (K : Type u) [Semiring K] [Module K V] (xs : List V) :
    listCombination xs (fun _ => (0 : K)) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [listCombination, zero_smul, zero_add]; exact ih

/-- Freeness implies the sequential test even without additive inverses. -/
theorem Subspace.IndependentMod.independentOver {S : Subspace K V} {xs : List V}
    (h : S.IndependentMod xs) : S.IndependentOver xs := by
  induction xs generalizing S with
  | nil => trivial
  | cons x xs ih =>
    constructor
    · intro a ha
      have e := h (cons a (fun _ => 0)) (fun _ => 0) 0 (a • x) S.zero_mem ha
      refine e ?_ first
      change a • x + listCombination xs (fun _ => (0 : K)) + 0 =
        listCombination (x :: xs) (fun _ => (0 : K)) + a • x
      rw [listCombination_zero, listCombination_zero, zero_add, add_zero, add_zero]
    · apply ih
      rintro p q _ _ ⟨a,s,hs,rfl⟩ ⟨b,t,ht,rfl⟩ e j
      refine h (cons a p) (cons b q) s t hs ht ?_ j.succ
      change (a • x + listCombination xs p) + s = (b • x + listCombination xs q) + t
      rw [add_comm (a • x), add_assoc, add_comm (b • x), add_assoc]
      exact e

end Combination

/-- Over a ring subtraction recovers uniqueness from the sequential test. -/
theorem Subspace.IndependentOver.independentMod [CommRing K] [AddCommMonoid V] [Module K V]
    {S : Subspace K V} {xs : List V} (h : S.IndependentOver xs) :
    S.IndependentMod xs := by
  letI := Module.addCommGroupOfRing K V
  induction xs generalizing S with
  | nil => exact S.independentMod_nil
  | cons x xs ih =>
    intro p q s t hs ht e
    let a := p Coordinates.first
    let b := q Coordinates.first
    let p' := fun i : Fin xs.length => p i.succ
    let q' := fun i : Fin xs.length => q i.succ
    change (a • x + listCombination xs p') + s = (b • x + listCombination xs q') + t at e
    rw [add_comm (a • x), add_assoc, add_comm (b • x), add_assoc] at e
    have tail := ih h.2 p' q' _ _ ⟨a,s,hs,rfl⟩ ⟨b,t,ht,rfl⟩ e
    refine Coordinates.splitFin ?_ tail
    rw [listCombination_congr tail] at e
    have eq := add_left_cancel e
    apply (add_neg_eq_zero_iff a b).mp
    apply h.1
    have ea : a • x = b • x + (t + -s) := by
      rw [← add_assoc, ← eq, add_assoc, add_neg_cancel, add_zero]
    rw [add_smul, neg_smul, ea, add_comm (b • x), add_assoc, add_neg_cancel, add_zero]
    exact S.add_mem ht (S.neg_mem hs)

/-- A finite family is independent if every linear combination determines
its coefficients. See linearIndependent_ofFn_iff for the coordinate API. -/
def LinearIndependent (K : Type u) [Semiring K] [AddCommMonoid V] [Module K V] (xs : List V) :
    Prop :=
  (Subspace.bot K V).IndependentMod xs

theorem linearIndependent_iff_independentOver (K : Type u) [CommRing K] [AddCommMonoid V]
    [Module K V] (xs : List V) :
    LinearIndependent K xs ↔ (Subspace.bot K V).IndependentOver xs :=
  ⟨Subspace.IndependentMod.independentOver, Subspace.IndependentOver.independentMod⟩

theorem linearIndependent_nil (K : Type u) [Semiring K] [AddCommMonoid V] [Module K V] :
    LinearIndependent K ([] : List V) :=
  (Subspace.bot K V).independentMod_nil

end Tsumugi
