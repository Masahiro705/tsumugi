import Tsumugi
import Tsumugi.Logic.Classical
import Tsumugi.Order.AccRec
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
  Tsumugi.WellFounded.fix_unique uc wf F _ (AccRec.fix_eq wf F)

/-- The comparison with Lean's standard fixpoint mentions it in the statement. -/
theorem agrees_standard : Tsumugi.WellFounded.fix uc wf F = wf.fix F :=
  Tsumugi.WellFounded.fix_unique uc wf F _ (wf.fix_eq F)

end Recursion

/-- The result type changes with the input. -/
def lastStep : (n : Nat) → ((m : Nat) → m < n → Fin (m + 1)) → Fin (n + 1)
  | 0, _ => ⟨0, Nat.zero_lt_succ 0⟩
  | n + 1, prev => (prev n (Nat.lt_succ_self n)).succ

/-- A specification for every input, proved using the uniqueness theorem. -/
theorem last_eq (uc : UniqueChoice.{0}) :
    Tsumugi.WellFounded.fix uc Nat.lt_wfRel.wf lastStep = Fin.last := by
  apply Tsumugi.WellFounded.fix_unique
  intro n
  cases n with
  | zero => rfl
  | succ n => exact (Fin.succ_last n).symm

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
