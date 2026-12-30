import Tsumugi.Linear.Basis.Length

/-!
# Comparing lengths when generators allow differences

In a cancellative semimodule it suffices that every x has a presentation
x + v = u with both u and v in the proposed span. Keep the two families
of coefficients and use the same diagonal elimination as for ordinary
spanning. No group completion or decision about the coefficients is needed.
-/
namespace Tsumugi
open BalancedElimination Coordinates Subspace
universe u v
variable {K : Type u} {V : Type v} [CommSemiring K] [AddCommMonoid V] [Module K V]
  {xs ys : List V}

private theorem differencePresentation
    (h : ∀ x ∈ xs, ∃ v ∈ span K ys, x + v ∈ span K ys) :
    ∃ A B : (Fin xs.length → K) → Fin ys.length → K, IsLinear A ∧ IsLinear B ∧
      ∀ p, listCombination xs p + listCombination ys (B p) = listCombination ys (A p) := by
  induction xs with
  | nil =>
    have h0 : IsLinear (fun (_ : Fin 0 → K) (_ : Fin ys.length) => (0 : K)) := by
      intro a b _ _ _ _ _
      rw [mul_zero, mul_zero, zero_add]
    exact ⟨_, _, h0, h0, fun _ => zero_add _⟩
  | cons x xs ih =>
    obtain ⟨v,hv,hu⟩ := h x (.head _)
    obtain ⟨a,t,ht,ea⟩ := exists_listCombination hu
    obtain ⟨b,s,hs,eb⟩ := exists_listCombination hv
    rw [show s = 0 from hs, add_zero] at eb
    rw [show t = 0 from ht, add_zero, eb] at ea
    obtain ⟨A,B,hA,hB,hp⟩ := ih (fun y hy => h y (.tail _ hy))
    refine ⟨_, _, hA.extendColumn a, hB.extendColumn b, ?_⟩
    intro p
    let q := fun i : Fin xs.length => p i.succ
    rw [listCombination, listCombination_add_mul ys (p first) b (B q),
      listCombination_add_mul ys (p first) a (A q), add_add_add_comm, ← smul_add, ea, hp q]

private theorem crossed_linear {m n : Nat} {A B : (Fin m → K) → Fin n → K}
    (hA : IsLinear A) (hB : IsLinear B) :
    IsLinear (fun z i => Pair.both A z i + (⟨0,1⟩ : Pair K) * Pair.both B z i) := by
  intro a b x y z hz i
  let s : Pair K := ⟨0,1⟩
  dsimp only
  rw [Pair.both_linear hA a b x y z hz, Pair.both_linear hB a b x y z hz,
    mul_add s, mul_left_comm s a, mul_left_comm s b, add_add_add_comm, ← mul_add, ← mul_add]

theorem LinearIndependent.length_le_of_difference_span [NontrivialSemiring K]
    (hi : LinearIndependent K xs) (cancel : ∀ x y z : V, x + z = y + z → x = y)
    (h : ∀ x ∈ xs, ∃ v ∈ span K ys, x + v ∈ span K ys) : xs.length ≤ ys.length := by
  obtain ⟨A,B,hA,hB,hp⟩ := differencePresentation h
  have hs : Pair.balanced (1 + (⟨0,1⟩ : Pair K)) := add_comm (1 : K) 0
  apply Nat.le_of_not_gt
  intro wide
  apply one_ne_zero (K := K)
  refine collapse Pair.balanced Pair.mul_balanced _ hs _ (crossed_linear hA hB) 1 ?_ wide
  intro z hz j
  rw [one_mul]
  let p := fun i => (z i).pos
  let q := fun i => (z i).neg
  have he (i) : A p i + B q i = A q i + B p i := by
    have e := hz i
    rw [one_mul] at e
    change A p i + (0 * B p i + 1 * B q i) = A q i + (0 * B q i + 1 * B p i) at e
    rwa [zero_mul, zero_mul, one_mul, one_mul, zero_add, zero_add] at e
  have e := listCombination_congr (xs := ys)
    (p := fun i => 1 * A p i + B q i) (q := fun i => 1 * A q i + B p i)
    (fun i => by rw [one_mul, one_mul, he])
  rw [listCombination_add_mul, listCombination_add_mul, one_smul, one_smul, ← hp, ← hp,
    add_assoc, add_assoc, add_comm (listCombination ys (B q))] at e
  exact hi p q 0 0 rfl rfl (congrArg (· + 0) (cancel _ _ _ e)) j

end Tsumugi
