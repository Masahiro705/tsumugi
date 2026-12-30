import Tsumugi.Linear.Subspace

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

/-- A scalar combination of the new vector can lie in the old span
only with zero coefficient. This positive equality is useful even when
neither membership nor scalar equality has a decision procedure. -/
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

end Subspace

/-- Each new vector is independent over the span of its predecessors. -/
def LinearIndependent (K : Type u) [CommRing K] [AddCommGroup V] [Module K V] (xs : List V) :
    Prop :=
  (Subspace.bot K V).IndependentOver xs

end Tsumugi
