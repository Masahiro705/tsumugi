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
universe u
variable {K : Type u} [Field K] [DecidableEq K] {m n : Nat}

namespace Subspace

/-- Decide membership in a given finite span, using only scalar equality. -/
def decideSpan (xs : List (Fin n → K)) (x : Fin n → K) :
    Decidable (x ∈ span K xs) :=
  let f := linearCombination K xs.get
  let A := Matrix.ofLinearMap f
  have hs : span K xs = A.toLinearMap.range := by
    rw [show A.toLinearMap = f from Matrix.toLinearMap_ofLinearMap f,
      ← span_eq_range K xs.get, show List.ofFn xs.get = xs from List.ofFn_getElem]
  match h : A.solve? x with
  | none => isFalse fun hx => (A.solve?_eq_none_iff x).mp h (hs ▸ hx : x ∈ A.toLinearMap.range)
  | some y => isTrue (by rw [hs]; exact ⟨y, Matrix.solve?_sound h⟩)

omit [DecidableEq K] in
private theorem span_cons_eq {x : Fin n → K} {xs ys : List (Fin n → K)}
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

/-- Reduce the tail first, then keep the head exactly if it adds a dimension. -/
def basisOfGenerators : (xs : List (Fin n → K)) →
    {ys : List (Fin n → K) // (span K xs).IsBasis ys}
  | [] => ⟨[], trivial, rfl⟩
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

/-- Extract a basis of the image using the images of the standard basis. -/
def imageBasis (f : LinearMap K (Fin n → K) (Fin m → K)) :
    {ys : List (Fin m → K) // f.range.IsBasis ys} :=
  let xs := List.ofFn (Matrix.unitVector K (n := n))
  let ys := basisOfGenerators (xs.map f)
  ⟨ys.val, by
    have hs : span K xs = top K (Fin n → K) := (standard_basis K n).spans
    have hl := f.range_le_span_map (xs := xs) (by rw [hs]; exact fun {_} h => h)
    have hr : span K (xs.map f) ≤ f.range := by
      apply span_le
      intro y hy
      obtain ⟨x, _, he⟩ := List.mem_map.mp hy
      exact ⟨x, he⟩
    exact ⟨ys.property.independent, ys.property.spans.trans
      (Subspace.ext fun _ => ⟨fun h => hr h, fun h => hl h⟩)⟩⟩

end LinearMap

namespace Matrix
open Subspace Elimination

omit [DecidableEq K] in
/-- The direction space of any nonempty solution family is the kernel. -/
theorem directions_range (A : Matrix K m n) (b : Fin m → K) (F : Family K n)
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
    exact add_left_cancel (he.trans (add_zero b).symm)
  · intro hx
    have h : A.toLinearMap (F.point + x) = b := by
      rw [A.toLinearMap.map_add, hp, (A.toLinearMap.mem_ker x).mp hx, add_zero]
    obtain ⟨t, ht⟩ := hc _ h
    exact ⟨t, add_left_cancel ht⟩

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
