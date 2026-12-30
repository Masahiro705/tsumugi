import Tsumugi.Linear.Basis
import Tsumugi.Linear.Solve

/-!
# Computing bases, rank and nullity

Finite span membership reduces to solving a rectangular system. Keeping
just the vectors outside the current span gives a certified basis. This
works for images and, via homogeneous elimination, for kernels as well.
No choice principle, basis oracle or global excluded middle is needed.
-/

namespace Tsumugi
universe u v w
variable {K : Type u} {m n : Nat}

namespace Subspace

/-- Decide membership in a given finite span, using only scalar equality. -/
def decideSpan [Field K] [DecidableEq K] (xs : List (Fin n → K)) (x : Fin n → K) :
    Decidable (x ∈ span K xs) :=
  let f := linearCombination K xs.get
  let A := Matrix.ofLinearMap f
  have hs : span K xs = A.toLinearMap.range := by
    rw [show A.toLinearMap = f from Matrix.toLinearMap_ofLinearMap f,
      ← span_eq_range K xs.get, Coordinates.ofFn_get xs]
  match h : A.solve? x with
  | none => isFalse fun hx => (A.solve?_eq_none_iff x).mp h (hs ▸ hx : x ∈ A.toLinearMap.range)
  | some y => isTrue (by rw [hs]; exact ⟨y, Matrix.solve?_sound h⟩)

private theorem span_cons_eq {V : Type v} [Semiring K] [AddCommMonoid V] [Module K V]
    {x : V} {xs ys : List V}
    (h : span K ys = span K xs) :
    span K (ys ++ [x]) = span K (x :: xs) := by
  apply ext
  intro z
  have hl : span K xs ≤ span K (x :: xs) := span_le fun _ hy => mem_span K (.tail _ hy)
  have hr : span K ys ≤ span K (ys ++ [x]) :=
    span_le fun _ hy => mem_span K (List.mem_append.mpr (.inl hy))
  constructor
  · apply span_le
    intro y hy
    cases List.mem_append.mp hy with
    | inl he => exact hl (h ▸ mem_span K he)
    | inr he => rw [List.mem_singleton.mp he]; exact mem_span K (.head _)
  · apply span_le
    intro y hy
    cases List.mem_cons.mp hy with
    | inl he => rw [he]; exact mem_span K (List.mem_append.mpr (.inr (.head _)))
    | inr he => exact hr (h.symm ▸ mem_span K he)

/-- Membership in a finite span can be split in Prop without an inverse operation. -/
theorem span_cases [CommRing K] [IsField K] (hz : ∀ a : K, a = 0 ∨ a ≠ 0)
    (xs : List (Fin n → K)) (x : Fin n → K) :
    x ∈ span K xs ∨ x ∉ span K xs := by
  let f := linearCombination K xs.get
  let A := Matrix.ofLinearMap f
  have hs : span K xs = A.toLinearMap.range := by
    rw [show A.toLinearMap = f from Matrix.toLinearMap_ofLinearMap f,
      ← span_eq_range K xs.get, Coordinates.ofFn_get xs]
  rw [hs]
  obtain ⟨r⟩ := A.exists_description hz x
  cases r with
  | impossible hn => exact .inr fun ⟨y, hy⟩ => hn y hy
  | family F h _ => exact .inl ⟨_, h 0⟩

theorem exists_basis_of_generators [CommRing K] [IsField K]
    (hz : ∀ a : K, a = 0 ∨ a ≠ 0) (xs : List (Fin n → K)) :
    ∃ ys, (span K xs).IsBasis ys := by
  induction xs with
  | nil => exact ⟨[], linearIndependent_nil K, rfl⟩
  | cons x xs ih =>
    obtain ⟨ys, h⟩ := ih
    rcases span_cases hz ys x with hx | hx
    · refine ⟨ys, h.independent, ?_⟩
      have e := span_cons_eq (x := x) h.spans
      rw [← e, span, span, spanFrom_append]
      apply ext
      intro y
      exact ⟨fun hy => le_spanFrom _ [x] hy, fun hy =>
        adjoin_le (fun {_} h => h) hx hy⟩
    · have stable (a : K) (h : ¬ ¬ a = 0) : a = 0 :=
        (hz a).elim id fun ha => False.elim (h ha)
      exact ⟨_, independent_append_of_not_mem stable h.independent hx, span_cons_eq h.spans⟩

/-- Reduce the tail first, then keep the head exactly if it adds a dimension. -/
def basisOfGenerators [Field K] [DecidableEq K] : (xs : List (Fin n → K)) →
    {ys : List (Fin n → K) // (span K xs).IsBasis ys}
  | [] => ⟨[], linearIndependent_nil K, rfl⟩
  | x :: xs =>
    let ⟨ys, h⟩ := basisOfGenerators xs
    match decideSpan ys x with
    | .isTrue hx => ⟨ys, h.independent, by
        have e := span_cons_eq (x := x) h.spans
        rw [← e, span, span, spanFrom_append]
        apply ext
        intro y
        exact ⟨fun hy => le_spanFrom _ [x] hy, fun hy =>
          adjoin_le (fun {_} hz => hz) hx hy⟩⟩
    | .isFalse hx => ⟨ys ++ [x],
        independent_append_of_not_mem (fun _ => Decidable.not_not.mp) h.independent hx,
        span_cons_eq h.spans⟩

end Subspace

namespace LinearMap
open Subspace

theorem range_eq_span_of_generators {V : Type v} {W : Type w}
    [Semiring K] [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]
    (f : LinearMap K V W) {xs : List V} (hs : span K xs = top K V) :
    f.range = span K (xs.map f) := by
  have hl := f.range_le_span_map (xs := xs) (by rw [hs]; exact fun {_} h => h)
  have hr : span K (xs.map f) ≤ f.range := by
    apply span_le
    intro y hy
    obtain ⟨x, _, he⟩ := List.mem_map.mp hy
    exact ⟨x, he⟩
  exact Subspace.ext fun _ => ⟨fun h => hl h, fun h => hr h⟩

theorem exists_range_dimension [CommRing K] [IsField K]
    (hz : ∀ a : K, a = 0 ∨ a ≠ 0) (f : LinearMap K (Fin n → K) (Fin m → K)) :
    ∃ r, f.range.HasDimension r := by
  rw [f.range_eq_span_of_generators (standard_basis K n).spans]
  obtain ⟨ys, h⟩ := exists_basis_of_generators hz
    ((List.ofFn (Matrix.unitVector K (n := n))).map f)
  exact ⟨ys.length, ys, h, rfl⟩

/-- Extract a basis of the image using the images of the standard basis. -/
def imageBasis [Field K] [DecidableEq K] (f : LinearMap K (Fin n → K) (Fin m → K)) :
    {ys : List (Fin m → K) // f.range.IsBasis ys} :=
  let xs := List.ofFn (Matrix.unitVector K (n := n))
  let ys := basisOfGenerators (xs.map f)
  ⟨ys.val, by
    rw [f.range_eq_span_of_generators (standard_basis K n).spans]
    exact ys.property⟩

end LinearMap

namespace Matrix
open Subspace Elimination

/-- Only two translations matter. Cancellation at the point recovers
a direction, and adding a nonzero value must change the right hand side. -/
theorem directions_range_of_cancel [CommSemiring K] (A : Matrix K m n)
    (b : Fin m → K) (F : Family K n)
    (hp' : Function.Injective (fun x => F.point + x))
    (hb : ∀ y, b + y = b → y = 0)
    (hs : ∀ t, A.act (F.eval t) = b)
    (hc : ∀ x, A.act x = b → ∃ t, F.eval t = x) :
    F.directions.range = A.toLinearMap.ker := by
  have hp : A.toLinearMap F.point = b := by
    rw [← F.eval_zero]
    exact hs 0
  apply Subspace.ext
  intro x
  constructor
  · rintro ⟨t, rfl⟩
    have he : A.toLinearMap (F.point + F.directions t) = b := hs t
    rw [A.toLinearMap.map_add, hp] at he
    exact hb _ he
  · intro hx
    have h : A.toLinearMap (F.point + x) = b := by
      rw [A.toLinearMap.map_add, hp, (A.toLinearMap.mem_ker x).mp hx, add_zero]
    obtain ⟨t, ht⟩ := hc _ h
    exact ⟨t, hp' ht⟩

/-- The direction space of any nonempty solution family is the kernel. -/
theorem directions_range [CommRing K] (A : Matrix K m n) (b : Fin m → K) (F : Family K n)
    (hs : ∀ t, A.act (F.eval t) = b)
    (hc : ∀ x, A.act x = b → ∃ t, F.eval t = x) :
    F.directions.range = A.toLinearMap.ker :=
  A.directions_range_of_cancel b F (fun {_ _} h => add_left_cancel h)
    (fun _ h => add_left_cancel (h.trans (add_zero b).symm)) hs hc

/-- Finite systems need only zero cases to prove the existence of
both dimensions. No inverse operation is extracted from a proposition. -/
theorem exists_rank_nullity [CommRing K] [IsField K] (hz : ∀ a : K, a = 0 ∨ a ≠ 0)
    (A : Matrix K m n) :
    ∃ r k, A.toLinearMap.range.HasDimension r ∧
      A.toLinearMap.ker.HasDimension k ∧ r + k = n := by
  obtain ⟨r, hr⟩ := LinearMap.exists_range_dimension hz A.toLinearMap
  obtain ⟨s⟩ := A.exists_description hz 0
  cases s with
  | impossible hn => exact False.elim (hn 0 A.toLinearMap.map_zero)
  | family F hs hc =>
    obtain ⟨k, hk⟩ := LinearMap.exists_range_dimension hz F.directions
    rw [A.directions_range 0 F hs hc] at hk
    exact ⟨r, k, hr, hk, (Nat.add_comm _ _).trans
      (A.toLinearMap.rank_nullity (hasDimension_fin K n) hk hr).symm⟩

/-- A free rank for each one-by-one matrix decides scalar zero in Prop.
No field law or subtraction is involved. -/
theorem zero_cases_of_line_ranks [CommSemiring K] [NontrivialSemiring K]
    (h : ∀ A : Matrix K 1 1, ∃ r, A.toLinearMap.range.HasDimension r)
    (a : K) : a = 0 ∨ a ≠ 0 := by
  let A : Matrix K 1 1 := of fun _ _ => a
  obtain ⟨r, hr⟩ := h A
  cases r with
  | zero =>
    left
    have hx : A.act (fun _ => 1) ∈ A.toLinearMap.range := ⟨fun _ => 1, rfl⟩
    rw [hasDimension_zero_iff.mp hr] at hx
    have he : a * 1 + 0 = 0 :=
      congrFun (show A.act (fun _ => 1) = 0 from hx) 0
    rwa [mul_one, add_zero] at he
  | succ r =>
    right
    intro ha
    have h0 : A.toLinearMap.range.HasDimension 0 := by
      apply hasDimension_zero_iff.mpr
      apply Subspace.ext
      intro y
      constructor
      · rintro ⟨x, rfl⟩
        change A.act x = 0
        funext i
        change a * x 0 + 0 = 0
        rw [ha, Tsumugi.zero_mul, add_zero]
      · intro hy
        rw [show y = 0 from hy]
        exact A.toLinearMap.range.zero_mem
    exact Nat.succ_ne_zero r (hr.unique h0)

/-- Even the existence of ranks for one-by-one matrices implies the
zero cases. The converse uses the field laws, not an algorithm. -/
theorem ranks_iff_zero_cases (K : Type u) [CommRing K] [IsField K] :
    (∀ (m n : Nat) (A : Matrix K m n), ∃ r, A.toLinearMap.range.HasDimension r) ↔
      ∀ a : K, a = 0 ∨ a ≠ 0 :=
  ⟨fun h => zero_cases_of_line_ranks (h 1 1),
    fun hz _ _ A => LinearMap.exists_range_dimension hz A.toLinearMap⟩

variable [Field K] [DecidableEq K]

def kernelBasis (A : Matrix K m n) :
    {ys : List (Fin n → K) // A.toLinearMap.ker.IsBasis ys} :=
  match A.solve 0 with
  | .impossible h => False.elim (h 0 A.toLinearMap.map_zero)
  | .family F hs hc =>
    let ys := F.directions.imageBasis
    ⟨ys.val, (A.directions_range 0 F hs hc) ▸ ys.property⟩

def rank (A : Matrix K m n) : Nat := A.toLinearMap.imageBasis.val.length

def nullity (A : Matrix K m n) : Nat := A.kernelBasis.val.length

theorem rank_spec (A : Matrix K m n) : A.toLinearMap.range.HasDimension A.rank :=
  ⟨_, A.toLinearMap.imageBasis.property, rfl⟩

theorem nullity_spec (A : Matrix K m n) : A.toLinearMap.ker.HasDimension A.nullity :=
  ⟨_, A.kernelBasis.property, rfl⟩

theorem rank_nullity (A : Matrix K m n) : A.rank + A.nullity = n :=
  (Nat.add_comm _ _).trans
    (A.toLinearMap.rank_nullity (hasDimension_fin K n) A.nullity_spec A.rank_spec).symm

theorem rank_le_rows (A : Matrix K m n) : A.rank ≤ m :=
  A.rank_spec.mono (hasDimension_fin K m) (fun {_} _ => trivial)

theorem rank_le_cols (A : Matrix K m n) : A.rank ≤ n :=
  Nat.le_trans (Nat.le_add_right A.rank A.nullity) (Nat.le_of_eq A.rank_nullity)

theorem injective_iff_rank_eq_cols (A : Matrix K m n) :
    Function.Injective A.toLinearMap ↔ A.rank = n := by
  rw [A.toLinearMap.injective_iff_ker_eq_bot, ← hasDimension_zero_iff]
  constructor
  · intro h
    have e := A.rank_nullity
    rwa [A.nullity_spec.unique h, Nat.add_zero] at e
  · intro h
    have hz : A.nullity = 0 :=
      Nat.add_left_cancel ((A.rank_nullity.trans h.symm).trans (Nat.add_zero _).symm)
    exact hz ▸ A.nullity_spec

end Matrix
end Tsumugi
