import Tsumugi.Linear.Basis.Span
import Tsumugi.Linear.StrongRankCondition

/-!
# Comparing a free family with a generating list

Assemble the finite presentations in Prop, retaining both offsets in
the subsemimodule. All coordinate equalities are pointwise.
-/
namespace Tsumugi
universe u v
variable {K : Type u} {V : Type v} {xs ys : List V}

section
variable [Semiring K] [AddCommMonoid V] [Module K V]

theorem listCombination_add_mul (xs : List V) (a : K) (p q : Fin xs.length → K) :
    listCombination xs (fun i => a*p i + q i) =
      a • listCombination xs p + listCombination xs q := by
  induction xs with
  | nil => rw [listCombination, listCombination, listCombination, smul_zero, zero_add]
  | cons x xs ih =>
    rw [listCombination, listCombination, listCombination, add_smul, mul_smul,
      ih (fun i => p i.succ) (fun i => q i.succ), smul_add, add_add_add_comm]

theorem Subspace.exists_listCombination {S : Subspace K V} {y : V} (h : y ∈ S.spanFrom ys) :
    ∃ (a : Fin ys.length → K) (v : V), v ∈ S ∧ y = listCombination ys a + v := by
  induction ys generalizing S with
  | nil => exact ⟨fun _ => 0, y, h, (zero_add y).symm⟩
  | cons x xs ih =>
    obtain ⟨a,_,⟨b,v,hv,rfl⟩,e⟩ := ih h
    refine ⟨Coordinates.cons b a, v, hv, ?_⟩
    change y = b • x + listCombination xs a + v
    rw [e, add_left_comm, add_assoc]

end

open BalancedElimination Coordinates
namespace Subspace
variable [CommSemiring K] [AddCommMonoid V] [Module K V] {S : Subspace K V}

private theorem buildPresentation (c : K)
    (h : ∀ x ∈ xs, ∃ u ∈ S, c • x + u ∈ S.spanFrom ys) :
    ∃ A : (Fin xs.length → K) → Fin ys.length → K, IsLinear A ∧
      ∀ p, ∃ u ∈ S, ∃ v ∈ S,
        listCombination xs (fun i => c * p i) + u = listCombination ys (A p) + v := by
  induction xs with
  | nil =>
    refine ⟨fun _ _ => 0, ?_, fun p => ⟨0,S.zero_mem,0,S.zero_mem,?_⟩⟩
    · intro a b _ _ _ _ _
      rw [mul_zero, mul_zero, zero_add]
    · rw [listCombination_zero]
      rfl
  | cons x xs ih =>
    obtain ⟨s,hs,hm⟩ := h x (.head _)
    obtain ⟨a,t,ht,e⟩ := exists_listCombination hm
    obtain ⟨A,hA,hp⟩ := ih (fun y hy => h y (.tail _ hy))
    refine ⟨_, hA.extendColumn a, ?_⟩
    · intro p
      obtain ⟨u,hu,v,hv,he⟩ := hp (fun i => p i.succ)
      let b := p first
      refine ⟨b • s + u, S.add_mem (S.smul_mem b hs) hu,
        b • t + v, S.add_mem (S.smul_mem b ht) hv, ?_⟩
      change (c*b) • x + listCombination xs (fun i => c * p i.succ) + (b • s + u) = _
      rw [mul_comm c, mul_smul, add_add_add_comm, ← smul_add, e, smul_add, he,
        listCombination_add_mul ys b a (A (fun i => p i.succ)), add_add_add_comm]

/-- A scaled presentation modulo S. The scale c need only preserve
distinctions on multiples of a single nonzero d. -/
theorem IndependentMod.le_of_scaled_presentations (hi : S.IndependentMod xs)
    (c d : K) (hd : d ≠ 0) (hc : PreservesOn c d)
    (h : ∀ x ∈ xs, ∃ u ∈ S, c • x + u ∈ S.spanFrom ys) : xs.length ≤ ys.length := by
  obtain ⟨A,hA,hp⟩ := buildPresentation c h
  apply le_of_separates_multiples hA d hd
  intro p q j ne he
  obtain ⟨s,hs,t,ht,ep⟩ := hp (fun i => d*p i)
  obtain ⟨u,hu,v,hv,eq⟩ := hp (fun i => d*q i)
  have hAeq := listCombination_congr (xs := ys)
    (p := A (fun i => d*p i)) (q := A (fun i => d*q i)) (fun i => by
      rw [scale hA, scale hA, he i])
  apply hc _ _ ne
  refine hi (fun i => c*(d*p i)) (fun i => c*(d*q i)) _ _
    (S.add_mem hs hv) (S.add_mem hu ht) ?_ j
  rw [← add_assoc, ← add_assoc, ep, eq, hAeq, add_assoc, add_assoc, add_comm t v]

theorem IndependentMod.length_le_scaled (hi : S.IndependentMod xs)
    (c d : K) (hd : d ≠ 0) (hc : PreservesOn c d)
    (h : ∀ x ∈ xs, c • x ∈ S.spanFrom ys) : xs.length ≤ ys.length := by
  apply hi.le_of_scaled_presentations (ys := ys) c d hd hc
  intro x hx
  exact ⟨0, S.zero_mem, by rw [add_zero]; exact h x hx⟩

theorem IndependentMod.length_le [NontrivialSemiring K] (hi : S.IndependentMod xs)
    (h : S.spanFrom xs ≤ S.spanFrom ys) : xs.length ≤ ys.length := by
  refine hi.length_le_scaled (ys := ys) 1 1 one_ne_zero ?_ ?_
  · intro x y ne
    rwa [one_mul (1*x), one_mul (1*y)]
  · intro x hx
    rw [one_smul]
    exact h (S.mem_spanFrom hx)

end Subspace

theorem LinearIndependent.length_le [CommSemiring K] [NontrivialSemiring K]
    [AddCommMonoid V] [Module K V] (hi : LinearIndependent K xs)
    (h : Subspace.span K xs ≤ Subspace.span K ys) : xs.length ≤ ys.length :=
  Subspace.IndependentMod.length_le hi h

end Tsumugi
