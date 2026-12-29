import Tsumugi.Logic.Principles
import Tsumugi.Logic.UniqueChoice

/-!
# Choice and sections

A `Selector` supplies data, whereas `AC` and `CountableChoice` assert the
existence of functions. In particular, every conclusion below about sections
lives in `Prop`. The index and fiber universes only need to coincide for the
characterization via surjections between types of the same size.
-/

namespace Tsumugi

universe u v

/-- Restrict a general selector to subsingletons. -/
def Selector.toUniqueChoice (c : Selector.{u}) : UniqueChoice.{u} where
  select := fun _ h => c.select h

/-- Select in each fiber and hide the resulting dependent function in `Prop`. -/
theorem Selector.toAC (c : Selector.{v}) : AC.{u,v} :=
  fun _ _ h => ⟨fun i => c.select (h i)⟩

/-- The family of all inhabited small types is indexed one universe higher.
Choice at these levels gives *mere existence* of a uniform selector. This does
not extract the selector as data from the proof. -/
theorem AC.nonemptySelector (ac : AC.{u+1,u}) : Nonempty (Selector.{u}) := by
  let I := {X : Type u // Nonempty X}
  obtain ⟨f⟩ := ac I (fun i => i.val) (fun i => i.property)
  exact ⟨⟨fun {X} h => f ⟨X, h⟩⟩⟩

theorem nonemptySelector_iff_ac : Nonempty (Selector.{u}) ↔ AC.{u+1,u} :=
  ⟨fun h => h.elim fun c => c.toAC, AC.nonemptySelector⟩

/-- Apply choice for one index type to the subtypes of witnesses. -/
private theorem selectFor {I : Type u}
    (choice : ∀ Y : I → Type v, (∀ i, Nonempty (Y i)) → Nonempty (∀ i, Y i))
    {X : I → Type v} {R : (i : I) → X i → Prop} (h : ∀ i, ∃ y, R i y) :
    ∃ f : (i : I) → X i, ∀ i, R i (f i) := by
  have ex (i : I) : Nonempty {y // R i y} :=
    (h i).elim fun y hy => ⟨⟨y, hy⟩⟩
  obtain ⟨g⟩ := choice _ ex
  exact ⟨fun i => (g i).val, fun i => (g i).property⟩

/-- Relational choice, allowing the type of the witness to depend on the index. -/
theorem AC.select (ac : AC.{u,v}) {I : Type u} {X : I → Type v}
    {R : (i : I) → X i → Prop} (h : ∀ i, ∃ y, R i y) :
    ∃ f : (i : I) → X i, ∀ i, R i (f i) :=
  selectFor (ac I) h

/-- Relational choice for a sequence of types. -/
theorem CountableChoice.select (cc : CountableChoice.{u}) {X : Nat → Type u}
    {R : (n : Nat) → X n → Prop} (h : ∀ n, ∃ y, R n y) :
    ∃ f : (n : Nat) → X n, ∀ n, R n (f n) :=
  selectFor cc h

/-- Select one point in each of countably many inhabited subsets of X. -/
def CountableChoiceOn (X : Type u) : Prop :=
  ∀ R : Nat → X → Prop, (∀ n, ∃ y, R n y) → ∃ f : Nat → X, ∀ n, R n (f n)

theorem CountableChoice.onType (cc : CountableChoice.{u}) (X : Type u) :
    CountableChoiceOn X :=
  fun R => cc.select (X := fun _ => X) (R := R)

/-- Pull the subsets back along a surjection, then map the chosen points forward. -/
theorem CountableChoiceOn.ofSurjection {X : Type u} {Y : Type v}
    (cc : CountableChoiceOn X) (p : X → Y) (onto : ∀ y, ∃ x, p x = y) :
    CountableChoiceOn Y := by
  intro R h
  have pre (n : Nat) : ∃ x, R n (p x) := by
    obtain ⟨y, hy⟩ := h n
    obtain ⟨x, rfl⟩ := onto y
    exact ⟨x, hy⟩
  obtain ⟨f, hf⟩ := cc (fun n x => R n (p x)) pre
  exact ⟨fun n => p (f n), hf⟩

/-- Each surjection admits a right inverse. -/
def SplitSurjections : Prop :=
  ∀ {X Y : Type u} (p : X → Y), (∀ y, ∃ x, p x = y) → ∃ s : Y → X, ∀ y, p (s y) = y

/-- Choose one preimage for each point in the codomain. -/
theorem AC.splitSurjections (ac : AC.{u,u}) : SplitSurjections.{u} :=
  fun {X _} p h => ac.select (X := fun _ => X) (R := fun y x => p x = y) h

/-- A section of the first projection of a dependent sum picks a point in each fiber. -/
theorem SplitSurjections.toAC (split : SplitSurjections.{u}) : AC.{u,u} := by
  intro I X h
  have surj (i : I) : ∃ a : Sigma X, a.fst = i :=
    (h i).elim fun x => ⟨⟨i, x⟩, rfl⟩
  obtain ⟨s, hs⟩ := split Sigma.fst surj
  exact ⟨fun i => (hs i) ▸ (s i).snd⟩

/-- Choice at one universe is equivalent to splitting surjections there. -/
theorem ac_iff_splitSurjections : AC.{u,u} ↔ SplitSurjections.{u} :=
  ⟨AC.splitSurjections, SplitSurjections.toAC⟩

/-- Individual representatives exist by quotient induction. Choice gives one section. -/
theorem AC.sectionOfQuotient (ac : AC.{u,u}) {X : Type u} (s : Setoid X) :
    ∃ f : Quotient s → X, ∀ q, Quotient.mk s (f q) = q :=
  ac.splitSurjections (Quotient.mk s) Quotient.exists_rep

end Tsumugi
