import Tsumugi
import Tsumugi.Logic.Classical
import Tsumugi.Order.AccGraph
import TsumugiTest.SetTheory

/-! Examples and comparisons that keep classical dependencies out of the core. -/

namespace TsumugiTest

open Tsumugi

universe u v

section Inverse

variable {α : Type u} {β : Type v} (uc : UniqueChoice.{u})
    (f : α → β) (fibers : ∀ b, HasUnique fun a => f a = b)

/-- The proof of unique preimages determines both inverse laws. -/
def inverse : β → α := uc.chooseFn fibers

theorem right_inverse (b : β) : f (inverse uc f fibers b) = b :=
  uc.chooseFn_spec fibers b

theorem left_inverse (a : α) : inverse uc f fibers (f a) = a :=
  uc.choose_eq (fibers (f a)) rfl

end Inverse

section Recursion

variable {α : Sort u} {r : α → α → Prop} {C : α → Type v}
    (uc : UniqueChoice.{v}) (wf : WellFounded r)
    (F : (x : α) → ((y : α) → r y x → C y) → C x)

/-- Compare all inputs, including dependent results, against direct elimination. -/
theorem agrees_direct : Tsumugi.WellFounded.fix uc wf F = AccRec.fix wf F :=
  Tsumugi.WellFounded.fix_eq_accRec uc wf F

/-- The comparison with Lean's standard fixpoint mentions it in the statement. -/
theorem agrees_standard : Tsumugi.WellFounded.fix uc wf F = wf.fix F :=
  Tsumugi.WellFounded.fix_unique uc wf F _ (wf.fix_eq F)

example (x : α) : HasUnique (Tsumugi.WellFounded.Graph F x) :=
  Tsumugi.WellFounded.Graph.hasUnique_direct wf F x

end Recursion

-- A loop at true cannot prevent a derivation at the isolated point false.
private def loop (a b : Bool) : Prop := a = true ∧ b = true

example (F : (b : Bool) → ((a : Bool) → loop a b → Nat) → Nat) :
    (∃ n, Tsumugi.WellFounded.Graph F false n) ∧
    ¬ ∃ n, Tsumugi.WellFounded.Graph F true n := by
  have noLoop {b : Bool} (h : Acc loop b) : ¬ loop b b := by
    induction h with
    | intro x _ ih => exact fun hx => ih x hx hx
  constructor
  · exact (Tsumugi.WellFounded.Graph.exists_iff_acc F).mpr
      (.intro _ (fun _ h => nomatch h.2))
  · exact fun ⟨_, d⟩ => noLoop d.accessible ⟨rfl, rfl⟩

/-- The result type changes with the input. -/
def lastStep : (n : Nat) → ((m : Nat) → m < n → Fin (m + 1)) → Fin (n + 1)
  | 0, _ => ⟨0, Nat.zero_lt_succ 0⟩
  | n + 1, prev => (prev n (Nat.lt_succ_self n)).succ

/-- A closed specification with dependent results and no selector. -/
theorem last_eq_direct : AccRec.fix Nat.lt_wfRel.wf lastStep = Fin.last := by
  apply AccRec.fix_unique
  intro n
  cases n with
  | zero => rfl
  | succ n => exact (Fin.succ_last n).symm

/-- Transfer the specification to the selector-based implementation. -/
theorem last_eq (uc : UniqueChoice.{0}) :
    Tsumugi.WellFounded.fix uc Nat.lt_wfRel.wf lastStep = Fin.last :=
  (agrees_direct uc Nat.lt_wfRel.wf lastStep).trans last_eq_direct

/-- A closed application using the optional classical implementation. -/
example : Tsumugi.WellFounded.fix UniqueChoice.ofClassical Nat.lt_wfRel.wf lastStep 4 =
    (⟨4, by decide⟩ : Fin 5) :=
  congrFun (last_eq UniqueChoice.ofClassical) 4

open Tsumugi.SetTheory TsumugiTest.SetTheory.Sample in
/-- A concrete domain change in standard Lean. The test structure is
only a model of the game vocabulary, with no ZF claim. -/
theorem standardDomains :
    ∃ W, InternalAD (edge W) inside Obj.atom .space ∧
      ¬ InternalAD (edge W) (UniverseClass Obj) Obj.atom .space :=
  fromSection (Game.sectionOfAC AC.ofClassical)

end TsumugiTest
