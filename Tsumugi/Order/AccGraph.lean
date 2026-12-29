import Tsumugi.Order.AccRec
import Tsumugi.Order.WellFounded

/-!
# Graphs and direct recursion

An input has a graph derivation exactly when it is accessible. This is a
pointwise condition even if the relation has cycles elsewhere. The reverse
implication uses Lean's elimination of accessibility proofs into data.
Import this bridge separately to keep the graph construction using only
propositional elimination in `Tsumugi.Order.WellFounded`.
-/

namespace Tsumugi

universe u v

variable {α : Sort u} {r : α → α → Prop} {C : α → Type v}

namespace WellFounded.Graph

variable {F : (x : α) → ((y : α) → r y x → C y) → C x} {x : α}

/-- A derivation has a child at every predecessor, even when the step
function ignores its recursive argument. -/
theorem accessible {a : C x} (d : Graph F x a) : Acc r x := by
  induction d with
  | step _ _ ih => exact .intro _ ih

variable (F)

/-- Direct recursion supplies a graph witness locally. -/
theorem of_acc (h : Acc r x) : Graph F x (AccRec.atAcc F x h) := by
  induction h with
  | intro y children ih =>
    rw [AccRec.atAcc_intro F y children]
    exact .step _ ih

/-- The domain of the graph is independent of the chosen step function. -/
theorem exists_iff_acc : (∃ a, Graph F x a) ↔ Acc r x :=
  ⟨fun ⟨_, d⟩ => d.accessible, fun h => ⟨_, of_acc F h⟩⟩

/-- Uniqueness additionally uses function extensionality in `Graph.unique`. -/
theorem hasUnique_iff_acc : HasUnique (Graph F x) ↔ Acc r x :=
  ⟨fun h => (exists_iff_acc F).mp h.exists_witness,
    fun h => ⟨(exists_iff_acc F).mpr h, Graph.unique⟩⟩

end WellFounded.Graph

variable (uc : UniqueChoice.{v}) (wf : _root_.WellFounded r)
  (F : (x : α) → ((y : α) → r y x → C y) → C x)

theorem AccRec.fix_spec (x : α) : WellFounded.Graph F x (AccRec.fix wf F x) :=
  WellFounded.Graph.of_acc F (wf.apply x)

include wf in
/-- Obtain the same unique graph value without supplying a selector. -/
theorem WellFounded.Graph.hasUnique_direct (x : α) : HasUnique (WellFounded.Graph F x) :=
  (WellFounded.Graph.hasUnique_iff_acc F).mpr (wf.apply x)

/-- The direct solution agrees with every solution of the unfolding equation. -/
theorem AccRec.fix_unique (f : (x : α) → C x)
    (eqn : ∀ x, f x = F x (fun y _ => f y)) : AccRec.fix wf F = f :=
  funext fun x => WellFounded.Graph.unique (AccRec.fix_spec wf F x)
    (WellFounded.Graph.of_eq wf F f eqn x)

/-- The two realizations agree for every unique selector. -/
theorem WellFounded.fix_eq_accRec :
    WellFounded.fix uc wf F = AccRec.fix wf F :=
  WellFounded.fix_unique uc wf F _ (AccRec.fix_eq wf F)

end Tsumugi
