import Tsumugi.Linear.Basis.Dimension

/-!
# Coordinates and the usual tests for a basis

The sequential definitions of span and independence agree with the
finite-sum definitions. A basis gives unique coordinates in Prop. An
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
variable [CommRing K] [AddCommGroup V] [Module K V]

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
        exact ⟨-c 0, _, hc, by rw [neg_smul, neg_add_cancel_left]⟩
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
          rw [e, neg_smul, neg_add_cancel_left]
          exact hz)
        exact funext fun i => congrFun h' i.succ

theorem linearIndependent_ofFn_iff (K : Type u) [CommRing K] [Module K V] (b : Fin n → V) :
    LinearIndependent K (List.ofFn b) ↔ Function.Injective (linearCombination K b) := by
  rw [LinearIndependent, Subspace.independentOver_ofFn]
  constructor
  · intro h
    apply (linearCombination K b).injective_iff_ker_eq_bot.mpr
    exact Subspace.ext fun c => ⟨h c, fun he => by
      rw [show c = 0 from he]
      exact (linearCombination K b).ker.zero_mem⟩
  · exact fun h c hc => h ((show linearCombination K b c = 0 from hc).trans
      (linearCombination K b).map_zero.symm)

end Independence

namespace Subspace

variable [CommRing K] [AddCommGroup V] [Module K V] {S : Subspace K V} {b : Fin n → V}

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
end Tsumugi
