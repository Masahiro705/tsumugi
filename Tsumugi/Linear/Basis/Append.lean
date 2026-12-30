import Tsumugi.Linear.Basis.Coordinates

/-!
# Concatenation of finite families

Split the coefficients of a concatenated family into two blocks.
Injectivity is tested on the full sum, without cancelling either term.
-/
namespace Tsumugi
universe u v
variable {K : Type u} {V : Type v} [AddCommMonoid V]

/-- Join coefficient tuples in order, including empty blocks. -/
theorem append_coefficients (K : Type u) [Semiring K] [Module K V] (xs ys : List V) :
    ∃ f : ((Fin xs.length → K) × (Fin ys.length → K)) → (Fin (xs ++ ys).length → K),
      Function.Injective f ∧ Function.Surjective f ∧ ∀ p,
        listCombination (xs ++ ys) (f p) =
          listCombination xs p.1 + listCombination ys p.2 := by
  induction xs with
  | nil =>
    refine ⟨Prod.snd, fun _ _ h => Prod.ext (funext fun i => Fin.elim0 i) h,
      fun p => ⟨(0, p), rfl⟩, fun _ => (zero_add _).symm⟩
  | cons x xs ih =>
    obtain ⟨f, hi, hs, he⟩ := ih
    refine ⟨fun p => Coordinates.cons (p.1 Coordinates.first) (f (fun i => p.1 i.succ, p.2)),
      ?_, ?_, ?_⟩
    · intro p q h
      have ht : (fun i : Fin xs.length => p.1 i.succ, p.2) =
          (fun i : Fin xs.length => q.1 i.succ, q.2) :=
        hi (funext fun i => congrFun h i.succ)
      have hq := congrArg Prod.snd ht
      exact Prod.ext (funext (Coordinates.splitFin (congrFun h Coordinates.first)
        (congrFun (congrArg Prod.fst ht)))) hq
    · intro r
      obtain ⟨⟨a, b⟩, h⟩ := hs (fun i => r i.succ)
      exact ⟨(Coordinates.cons (r Coordinates.first) a, b),
        funext (Coordinates.splitFin rfl (congrFun h))⟩
    · intro p
      change p.1 Coordinates.first • x +
        listCombination (xs ++ ys) (f (fun i => p.1 i.succ, p.2)) = _
      rw [he, ← add_assoc]
      rfl

theorem linearIndependent_iff_injective_listCombination (K : Type u) [Semiring K] [Module K V]
    (xs : List V) : LinearIndependent K xs ↔ Function.Injective (listCombination (K := K) xs) := by
  constructor
  · intro h p q e
    exact funext (h p q 0 0 rfl rfl (congrArg (· + 0) e))
  · intro h p q s t hs ht e
    rw [show s = 0 from hs, show t = 0 from ht, add_zero, add_zero] at e
    exact congrFun (h e)

theorem linearIndependent_append_iff (K : Type u) [Semiring K] [Module K V] (xs ys : List V) :
    LinearIndependent K (xs ++ ys) ↔
      Function.Injective (fun p : (Fin xs.length → K) × (Fin ys.length → K) =>
        listCombination xs p.1 + listCombination ys p.2) := by
  obtain ⟨f, hi, hs, he⟩ := append_coefficients K xs ys
  rw [linearIndependent_iff_injective_listCombination]
  constructor
  · intro h p q e
    exact hi (h ((he p).trans (e.trans (he q).symm)))
  · intro h r s e
    obtain ⟨p, rfl⟩ := hs r
    obtain ⟨q, rfl⟩ := hs s
    exact congrArg f (h ((he p).symm.trans (e.trans (he q))))

theorem Subspace.IsBasis.mem_iff_listCombination [Semiring K] [Module K V]
    {S : Subspace K V} {xs : List V} (hs : S.IsBasis xs) (x : V) :
    x ∈ S ↔ ∃ p : Fin xs.length → K, listCombination xs p = x := by
  have h := span_eq_range K xs.get
  rw [Coordinates.ofFn_get, hs.spans] at h
  rw [h, LinearMap.mem_range]
  exact exists_congr fun p => by rw [listCombination_eq_linearCombination]

end Tsumugi
