import Tsumugi.Logic.Choice

/-!
# Dependent choice and paths

The implications `AC → DC → CountableChoice` keep witnesses in `Prop`.
The stronger interface `Run` returns an actual path for each request.
Its first step already suffices to construct an unrestricted selector.
-/

namespace Tsumugi

universe u

/-- Iterate an operation that advances along the relation, keeping the path laws. -/
private def path {X : Type u} {R : X → X → Prop}
    (next : X → X) (step : ∀ x, R x (next x)) (a : X) :
    {f : Nat → X // f 0 = a ∧ ∀ n, R (f n) (f (n+1))} :=
  let f : Nat → X := Nat.rec a (fun _ x => next x)
  ⟨f, rfl, fun n => step (f n)⟩

/-- Choose a successor function and iterate it inside the existence proof. -/
theorem AC.toDC (ac : AC.{u,u}) : DC.{u} := by
  intro X R h a
  obtain ⟨next, step⟩ := ac.select (X := fun _ => X) (R := R) h
  let p := path next step a
  exact ⟨p.val, p.property⟩

/-- Walk through the dependent sum, visiting exactly the fiber numbered `n` at step `n`. -/
theorem DC.toCountableChoice (dc : DC.{u}) : CountableChoice.{u} := by
  intro X h
  let R (p q : Sigma X) := q.fst = p.fst + 1
  have step (p : Sigma X) : ∃ q, R p q :=
    (h (p.fst + 1)).elim fun x => ⟨⟨_, x⟩, rfl⟩
  obtain ⟨a⟩ := h 0
  obtain ⟨f, start, advance⟩ := dc _ R step ⟨0, a⟩
  have index (n : Nat) : (f n).fst = n := by
    induction n with
    | zero => exact congrArg Sigma.fst start
    | succ n ih => exact (advance n).trans (congrArg Nat.succ ih)
  exact ⟨fun n => (index n) ▸ (f n).snd⟩

/-- Uniformly return a path as data. Compare the existential conclusion of `DC`. -/
def Run :=
  ∀ (X : Type u) (R : X → X → Prop), (∀ x, ∃ y, R x y) →
    ∀ a : X, {f : Nat → X // f 0 = a ∧ ∀ n, R (f n) (f (n+1))}

/-- A selector can produce a certified successor at every point. -/
def Selector.toRun (c : Selector.{u}) : Run.{u} := by
  intro X R h a
  let next (x : X) : {y // R x y} :=
    c.select ((h x).elim fun y hy => ⟨⟨y, hy⟩⟩)
  exact path (fun x => (next x).val) (fun x => (next x).property) a

/-- Start at `none`. The relation requires every successor to contain a value. -/
def Run.toSelector (run : Run.{u}) : Selector.{u} where
  select := fun {X} h =>
    let R (_ y : Option X) := y.isSome = true
    have step (x : Option X) : ∃ y, R x y :=
      h.elim fun a => ⟨some a, rfl⟩
    let f := run _ R step none
    (f.val 1).get (f.property.2 0)

end Tsumugi
