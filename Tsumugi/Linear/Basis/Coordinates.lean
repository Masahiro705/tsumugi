import Tsumugi.Linear.Operations
import Tsumugi.Linear.Basis.Dimension

/-!
# Coordinates and the usual tests for a basis

The list and finite-sum definitions agree over semirings. The
sequential independence test has a separate ring comparison. A basis gives unique coordinates in Prop. An
explicit selector for unique tuples is sufficient to turn this into
an operation on elements of the subspace.
-/

namespace Tsumugi
universe u v

variable {K : Type u} {V : Type v} {n : Nat}

namespace Coordinates

/-- Unfold the right fold directly. This avoids the dependency on
classical choice in the standard list extensionality proof on Lean 4.37.1. -/
theorem ofFn_cons {f : Fin (n+1) → V} :
    List.ofFn f = f 0 :: List.ofFn (fun i : Fin n => f i.succ) :=
  Fin.foldr_succ (fun i xs => f i :: xs) []

/-- Reconstruct the original list by structural induction, including
the empty family. -/
theorem ofFn_get (xs : List V) : List.ofFn xs.get = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [ofFn_cons]
    exact congrArg (List.cons x) ih

end Coordinates

section Combination
variable [Semiring K] [AddCommMonoid V] [Module K V]

/-- The coefficient map for a finite family, including the empty family. -/
def linearCombination (K : Type u) [Semiring K] [Module K V] (b : Fin n → V) :
    LinearMap K (Fin n → K) V where
  toFun c := fsum fun i => c i • b i
  map_add c d := by
    change fsum (fun i => (c i + d i) • b i) = _
    exact (congrArg fsum (funext fun i => add_smul (c i) (d i) (b i))).trans
      (fsum_add (fun i => c i • b i) (fun i => d i • b i))
  map_smul a c := by
    change fsum (fun i => (a * c i) • b i) = _
    exact (congrArg fsum (funext fun i => mul_smul a (c i) (b i))).trans
      (smul_fsum a (fun i => c i • b i)).symm

namespace Subspace

theorem mem_spanFrom_ofFn (S : Subspace K V) (b : Fin n → V) (x : V) :
    x ∈ S.spanFrom (List.ofFn b) ↔
      ∃ (c : Fin n → K) (z : V), z ∈ S ∧ x = fsum (fun i => c i • b i) + z := by
  induction n generalizing S with
  | zero =>
    rw [List.ofFn_zero, spanFrom]
    constructor
    · exact fun h => ⟨0, x, h, (zero_add x).symm⟩
    · rintro ⟨c, z, hz, e⟩
      rw [e, fsum_empty, zero_add]
      exact hz
  | succ n ih =>
    rw [Coordinates.ofFn_cons, spanFrom, ih]
    constructor
    · rintro ⟨c, _, ⟨a, z, hz, rfl⟩, e⟩
      refine ⟨Fin.cases (motive := fun _ => K) a c, z, hz, ?_⟩
      rw [e, fsum_succ, add_assoc, add_left_comm]
      rfl
    · rintro ⟨c, z, hz, e⟩
      refine ⟨fun i => c i.succ, c 0 • b 0 + z, ⟨_, _, hz, rfl⟩, ?_⟩
      rw [e, fsum_succ, add_assoc, add_left_comm]

theorem span_eq_range (K : Type u) [Semiring K] [Module K V] (b : Fin n → V) :
    span K (List.ofFn b) = (linearCombination K b).range := by
  apply Subspace.ext
  intro x
  rw [span, mem_spanFrom_ofFn]
  constructor
  · rintro ⟨c, z, hz, e⟩
    rw [show z = 0 from hz, add_zero] at e
    exact ⟨c, e.symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, 0, rfl, (add_zero _).symm⟩

end Subspace
end Combination

section Independence
variable [CommRing K] [AddCommMonoid V] [Module K V]

theorem Subspace.independentOver_ofFn (S : Subspace K V) (b : Fin n → V) :
    S.IndependentOver (List.ofFn b) ↔
      ∀ c : Fin n → K, fsum (fun i => c i • b i) ∈ S → c = 0 := by
  induction n generalizing S with
  | zero =>
    rw [List.ofFn_zero]
    exact ⟨fun _ _ _ => funext fun i => Fin.elim0 i, fun _ => trivial⟩
  | succ n ih =>
    rw [Coordinates.ofFn_cons, IndependentOver, ih]
    constructor
    · rintro ⟨h₀, h₁⟩ c hc
      rw [fsum_succ] at hc
      have ht : (fun i : Fin n => c i.succ) = 0 := by
        apply h₁
        exact ⟨-c 0, _, hc, by rw [← add_assoc, ← add_smul, neg_add_cancel, zero_smul, zero_add]⟩
      funext i
      induction i using Fin.cases with
      | zero =>
        apply h₀
        have eq (i : Fin n) : c i.succ = 0 := congrFun ht i
        simp only [eq, zero_smul, fsum_zero, add_zero] at hc
        exact hc
      | succ i => exact congrFun ht i
    · intro h
      constructor
      · intro a ha
        have h' := h (Fin.cases (motive := fun _ => K) a (fun _ => 0)) (by
          rw [fsum_succ]
          simp only [Fin.cases_zero, Fin.cases_succ, zero_smul, fsum_zero, add_zero]
          exact ha)
        exact congrFun h' 0
      · rintro c ⟨a, z, hz, e⟩
        have h' := h (Fin.cases (motive := fun _ => K) (-a) c) (by
          rw [fsum_succ]
          simp only [Fin.cases_zero, Fin.cases_succ]
          rw [e, ← add_assoc, ← add_smul, neg_add_cancel, zero_smul, zero_add]
          exact hz)
        exact funext fun i => congrFun h' i.succ

end Independence

section Coefficients
variable [Semiring K] [AddCommMonoid V] [Module K V]

theorem listCombination_eq_linearCombination (xs : List V) (p : Fin xs.length → K) :
    listCombination xs p = linearCombination K xs.get p := by
  change listCombination xs p = fsum (fun i => p i • xs.get i)
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact congrArg (fun v => p Coordinates.first • x + v) (ih (fun i => p i.succ))

theorem Subspace.independentMod_iff (S : Subspace K V) (xs : List V) :
    S.IndependentMod xs ↔ ∀ p q s t, s ∈ S → t ∈ S →
      linearCombination K xs.get p + s = linearCombination K xs.get q + t → p = q := by
  constructor
  · intro hi p q s t hs ht e
    apply funext
    apply hi p q s t hs ht
    rwa [listCombination_eq_linearCombination, listCombination_eq_linearCombination]
  · intro hi p q s t hs ht e j
    rw [listCombination_eq_linearCombination, listCombination_eq_linearCombination] at e
    exact congrFun (hi p q s t hs ht e) j

theorem Subspace.independentMod_ofFn (S : Subspace K V) (b : Fin n → V) :
    S.IndependentMod (List.ofFn b) ↔ ∀ p q s t, s ∈ S → t ∈ S →
      linearCombination K b p + s = linearCombination K b q + t → p = q := by
  suffices ∀ (xs : List V) (e : xs.length = n), (∀ i, xs.get i = b (Fin.cast e i)) →
      (S.IndependentMod xs ↔ ∀ p q s t, s ∈ S → t ∈ S →
        linearCombination K b p + s = linearCombination K b q + t → p = q) from
    this (List.ofFn b) List.length_ofFn (fun i => List.getElem_ofFn i.isLt)
  intro xs e he
  subst n
  have h : xs.get = b := funext he
  rw [← h]
  exact S.independentMod_iff xs

theorem linearIndependent_ofFn_iff (K : Type u) [Semiring K] [Module K V] (b : Fin n → V) :
    LinearIndependent K (List.ofFn b) ↔ Function.Injective (linearCombination K b) := by
  rw [LinearIndependent, Subspace.independentMod_ofFn]
  constructor
  · intro h p q e
    apply h p q 0 0 rfl rfl
    rw [e]
  · intro h p q s t hs ht e
    rw [show s = 0 from hs, show t = 0 from ht, add_zero, add_zero] at e
    exact h e

end Coefficients

namespace Subspace

variable [Semiring K] [AddCommMonoid V] [Module K V] {S : Subspace K V} {b : Fin n → V}

/-- An ordinary finite basis is equivalent to injectivity and the
specified range for the linear combination map. -/
theorem isBasis_ofFn_iff :
    S.IsBasis (List.ofFn b) ↔
      Function.Injective (linearCombination K b) ∧ (linearCombination K b).range = S := by
  rw [← linearIndependent_ofFn_iff, ← span_eq_range]
  exact ⟨fun h => ⟨h.independent, h.spans⟩, fun h => ⟨h.1, h.2⟩⟩

namespace IsBasis

variable (h : S.IsBasis (List.ofFn b))

theorem uniqueCoordinates (h : S.IsBasis (List.ofFn b)) {x : V} (hx : x ∈ S) :
    HasUnique (fun c => linearCombination K b c = x) := by
  obtain ⟨hi, he⟩ := isBasis_ofFn_iff.mp h
  rw [← he] at hx
  exact ⟨hx, fun {_ _} hp hq => hi (hp.trans hq.symm)⟩

/-- Coordinate extraction on the subspace. Given witnesses of
coordinates one can use them directly without this selector. -/
def coordinates (h : S.IsBasis (List.ofFn b)) (uc : UniqueChoice.{u}) :
    PartialMap V (Fin n → K) where
  Defined x := x ∈ S
  eval _ hx := uc.choose (h.uniqueCoordinates hx)

theorem coordinates_graph (h : S.IsBasis (List.ofFn b)) (uc : UniqueChoice.{u})
    (x : V) (c : Fin n → K) :
    (h.coordinates uc).Graph x c ↔ linearCombination K b c = x := by
  constructor
  · rintro ⟨hx, rfl⟩
    exact uc.choose_spec (h.uniqueCoordinates hx)
  · intro e
    have hx : x ∈ S := by
      rw [← (isBasis_ofFn_iff.mp h).2]
      exact ⟨c, e⟩
    exact ⟨hx, uc.choose_eq (h.uniqueCoordinates hx) e⟩

end IsBasis
end Subspace
namespace LinearMap
variable {W : Type _} [Semiring K] [AddCommMonoid V] [AddCommMonoid W]
    [Module K V] [Module K W] (f : LinearMap K V W)

/-- Linear maps preserve the combination with the same coefficients. -/
theorem map_linearCombination (b : Fin n → V) (c : Fin n → K) :
    f (linearCombination K b c) = linearCombination K (f ∘ b) c :=
  (f.map_fsum fun i => c i • b i).trans
    (congrArg fsum (funext fun i => f.map_smul (c i) (b i)))

-- List.map_ofFn in Lean 4.37.1 depends on classical choice.
theorem map_ofFn (b : Fin n → V) :
    (List.ofFn b).map f = List.ofFn (f ∘ b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Coordinates.ofFn_cons, List.map_cons, Coordinates.ofFn_cons (f := f ∘ b)]
    exact congrArg (List.cons (f (b 0))) (ih fun i => b i.succ)

theorem isBasis_map_iff {S : Subspace K W} (xs : List V) :
    S.IsBasis (xs.map f) ↔
      Function.Injective (fun p => f (listCombination (K := K) xs p)) ∧
      ∀ y, y ∈ S ↔ ∃ p : Fin xs.length → K, f (listCombination xs p) = y := by
  have e : xs.map f = List.ofFn (f ∘ xs.get) :=
    (congrArg (List.map f) (Coordinates.ofFn_get xs).symm).trans (f.map_ofFn xs.get)
  have he : (fun p => f (listCombination (K := K) xs p)) =
      (linearCombination K (f ∘ xs.get)).toFun := by
    funext p
    rw [listCombination_eq_linearCombination, map_linearCombination]
  rw [e, Subspace.isBasis_ofFn_iff, he]
  refine and_congr Iff.rfl ?_
  constructor
  · intro h y
    rw [← h, mem_range]
    exact exists_congr fun p => by rw [listCombination_eq_linearCombination, map_linearCombination]
  · intro h
    apply Subspace.ext
    intro y
    rw [h, mem_range]
    exact exists_congr fun p => by rw [listCombination_eq_linearCombination, map_linearCombination]

end LinearMap
end Tsumugi
