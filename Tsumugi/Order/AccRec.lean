/-!
# Direct recursion on accessibility

This alternative uses the ability of Lean 4.37.1 to eliminate `Acc` into
an arbitrary sort. It is independent of the graph and the choice interface.
-/

namespace Tsumugi.AccRec

universe u v

variable {α : Sort u} {r : α → α → Prop} {C : α → Sort v}
    (wf : WellFounded r) (F : (x : α) → ((y : α) → r y x → C y) → C x)

/-- Recurse at a single accessible point. -/
noncomputable def atAcc (x : α) (a : Acc r x) : C x :=
  Acc.rec (motive := fun y _ => C y) (fun y _ ih => F y ih) a

/-- With an explicit constructor the recursion reduces by definition. -/
theorem atAcc_intro (x : α) (h : ∀ y, r y x → Acc r y) :
    atAcc F x (.intro x h) = F x (fun y p => atAcc F y (h y p)) := rfl

/-- Supply accessibility everywhere from well-foundedness. -/
noncomputable def fix (x : α) : C x := atAcc F x (wf.apply x)

/-- Proof irrelevance identifies the supplied proof with the constructor above. -/
theorem fix_eq (x : α) :
    fix wf F x = F x (fun y _ => fix wf F y) :=
  atAcc_intro F x (fun y _ => wf.apply y)

end Tsumugi.AccRec
