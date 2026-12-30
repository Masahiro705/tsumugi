import Tsumugi.SetTheory.Worlds

/-!
# What standard coding transfers out of a model

Two bounded subset tests on codes of plays suffice. No decision on a
general external predicate, internal choice or determinacy is used.
-/

namespace Tsumugi.SetTheory
open Game

private def digits (b : Nat → Bool) : Play := fun n => if b n then 1 else 0

private theorem total_or_hit (b : Nat → Bool) (i : Nat) :
    (∃ n, b n = true) ∨ total (digits b) i = total (fun _ => 0) i := by
  induction i with
  | zero => exact .inr rfl
  | succ i ih =>
    rcases ih with h | eq
    · exact .inl h
    cases hb : b i with
    | true => exact .inl ⟨i, hb⟩
    | false =>
      right
      have hz : digits b i = 0 := by unfold digits; rw [hb] <;> rfl
      rw [total, total, eq, hz]

private theorem hit_of_bit_difference (b : Nat → Bool) (k : Nat)
    (diff : ¬ (bit (digits b) k ↔ bit (fun _ => 0) k)) : ∃ n, b n = true := by
  let i := blockIndex (digits b) k
  rcases total_or_hit b i with h | lo
  · exact h
  rcases total_or_hit b (i+1) with h | hi
  · exact h
  have left : total (digits b) i ≤ k := (blockIndex_spec (digits b) k).1
  have right : k < total (digits b) (i+1) := (blockIndex_spec (digits b) k).2
  rw [lo] at left
  rw [hi] at right
  have eq : blockIndex (fun _ => 0) k = i := blockIndex_eq _ left right
  exact False.elim (diff (by unfold bit; rw [eq] <;> exact Iff.rfl))

universe u
variable {U : Type u} {E : MembershipRel U} {M : Class U}

private theorem bit_test (c : BaireCode E) (tr : Transitive E M)
    (all : AllReals M c.real) (logic : BoundedFormulaEM E M) (x y : Play) :
    (∃ k, bit x k ∧ ¬ bit y k) ∨ (∀ k, bit x k → bit y k) := by
  let φ : Formula 2 := .bex newest (.neg (.mem newest newest.succ.succ))
  have env : InClass M (fun _ : Fin 1 => c.real y) := fun _ => all y
  have test : (∃ z, M z ∧ E z (c.real x) ∧ ¬ E z (c.real y)) ∨
      ¬ (∃ z, M z ∧ E z (c.real x) ∧ ¬ E z (c.real y)) :=
    logic φ ⟨trivial, trivial⟩ _ (env.extend (all x))
  rcases test with ⟨z, _, member, no⟩ | none
  · obtain ⟨k, hx, rfl⟩ := (c.mem_real _ _).mp member
    exact .inl ⟨k, hx, fun h => no ((c.read y k).mpr h)⟩
  · right
    intro k hx
    rcases bit_cases y k with hy | bad
    · exact hy
    have hz := (c.read x k).mpr hx
    exact False.elim (none ⟨_, tr hz (all x), hz, fun h => bad ((c.read y k).mp h)⟩)

theorem BaireCode.lpo_of_bounded (c : BaireCode E) (tr : Transitive E M)
    (all : AllReals M c.real) (logic : BoundedFormulaEM E M) : LPO := by
  intro b
  let z : Play := fun _ => 0
  rcases bit_test c tr all logic (digits b) z with ⟨k, h, no⟩ | fwd
  · exact .inl (hit_of_bit_difference b k fun eq => no (eq.mp h))
  rcases bit_test c tr all logic z (digits b) with ⟨k, h, no⟩ | rev
  · exact .inl (hit_of_bit_difference b k fun eq => no (eq.mpr h))
  right
  intro i
  have zero : digits b i = 0 :=
    bit_pointwise (x := digits b) (y := z) (fun k => ⟨fwd k, rev k⟩) i
  cases h : b i with
  | false => rfl
  | true =>
    unfold digits at zero
    rw [h] at zero
    exact False.elim (Nat.one_ne_zero zero)

theorem BaireCode.lpo_universe (c : BaireCode E)
    (logic : BoundedFormulaEM E (UniverseClass U)) : LPO :=
  c.lpo_of_bounded (transitive_universe E) (fun _ => trivial) logic

theorem BaireCode.lpo (c : BaireCode E) (logic : FormulaEM E (UniverseClass U)) : LPO :=
  c.lpo_universe logic.bounded

/-- The inner domain also suffices, independently of the outer ZF assumption. -/
theorem LReal.lpo (wf : _root_.WellFounded E) (c : BaireCode E)
    (logic : BoundedFormulaEM E (LReal E wf c)) : LPO :=
  c.lpo_of_bounded (LReal.transitive wf c) (LReal.allReals wf c) logic

theorem Worlds.lpo {wf : _root_.WellFounded E} {c : BaireCode E} (w : Worlds E wf c) : LPO :=
  c.lpo w.outer.toZF.logic

end Tsumugi.SetTheory
