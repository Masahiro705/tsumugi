import Tsumugi.Logic.UniqueChoice

/-!
# Well-founded recursion through a single-valued graph

Only the induction principle inspects accessibility proofs, and its motive
is a proposition. The graph is defined even for relations with cycles.
Well-foundedness is used for totality, never for single-valuedness.
-/

namespace Tsumugi.WellFounded

universe u v

variable {α : Sort u} {r : α → α → Prop}

/-- Induct on accessibility, eliminating into `Prop` only. -/
@[elab_as_elim]
theorem inductionProp (wf : WellFounded r) {motive : α → Prop} (x : α)
    (step : ∀ x, (∀ y, r y x → motive y) → motive x) : motive x :=
  Acc.rec (motive := fun y _ => motive y) (fun y _ ih => step y ih) (wf.apply x)

variable {C : α → Type v}

/-- A derivation of a value records a derivation for each recursive call. -/
inductive Graph (F : (x : α) → ((y : α) → r y x → C y) → C x) :
    (x : α) → C x → Prop where
  | step {x : α} (g : (y : α) → r y x → C y)
      (children : ∀ y h, Graph F y (g y h)) : Graph F x (F x g)

variable {F : (x : α) → ((y : α) → r y x → C y) → C x}

/-- Compare derivations at the same input. No termination assumption is needed. -/
theorem Graph.unique {x : α} {a b : C x} (ha : Graph F x a) (hb : Graph F x b) :
    a = b := by
  induction ha with
  | @step x g _ ih =>
    cases hb with
    | step k hk =>
      exact congrArg (F x) (funext fun y => funext fun h => ih y h (hk y h))

variable (uc : UniqueChoice.{v}) (wf : WellFounded r)
    (F : (x : α) → ((y : α) → r y x → C y) → C x)

include uc wf in
/-- At a node, use unique choice to assemble all predecessor values at once. -/
theorem Graph.hasUnique (x : α) : HasUnique (Graph F x) := by
  refine inductionProp wf (motive := fun y => HasUnique (Graph F y)) x ?_
  intro y ih
  let g := fun z h => uc.choose (ih z h)
  exact ⟨⟨F y g, .step g (fun z h => uc.choose_spec (ih z h))⟩, Graph.unique⟩

/-- Select the unique output at each input. This definition never calls Lean's fixpoint. -/
def fix (x : α) : C x :=
  uc.chooseFn (Graph.hasUnique uc wf F) x

theorem fix_spec (x : α) : Graph F x (fix uc wf F x) :=
  uc.chooseFn_spec (Graph.hasUnique uc wf F) x

/-- The unfolding equation is a propositional equality. -/
theorem fix_eq (x : α) :
    fix uc wf F x = F x (fun y _ => fix uc wf F y) :=
  Graph.unique (fix_spec uc wf F x) (.step _ (fun y _ => fix_spec uc wf F y))

include wf in
/-- Every solution to the recursion equation has a graph derivation. -/
theorem Graph.of_eq (f : (x : α) → C x)
    (eqn : ∀ x, f x = F x (fun y _ => f y)) (x : α) : Graph F x (f x) := by
  refine inductionProp wf (motive := fun y => Graph F y (f y)) x ?_
  intro y ih
  rw [eqn y]
  exact .step _ ih

/-- The equation characterizes the function, even for dependent result types. -/
theorem fix_unique (f : (x : α) → C x)
    (eqn : ∀ x, f x = F x (fun y _ => f y)) : fix uc wf F = f :=
  funext fun x => Graph.unique (fix_spec uc wf F x) (Graph.of_eq wf F f eqn x)

/-- The output does not depend on which selector implements unique choice. -/
theorem fix_independent (other : UniqueChoice.{v}) :
    fix uc wf F = fix other wf F :=
  fix_unique uc wf F _ (fix_eq other wf F)

end Tsumugi.WellFounded
