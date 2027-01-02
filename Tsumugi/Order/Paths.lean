import Tsumugi.Order.Predicate
import Tsumugi.Logic.DependentChoice
import Tsumugi.Data.PartialMap

/-!
# Infinite paths and dependent choice

Edges point from the current state to its successor. Infinite paths form
a fixed point without any choice principle. The claim that this fixed
point is greatest for every relation is equivalent to dependent choice.
A partial map already supplies enough data to iterate on its live states.
-/

namespace Tsumugi.Order.Paths

open Tsumugi.Order.Pred

universe u

variable {X : Type u} {R : X → X → Prop} {x : X}

/-- One edge to a point satisfying the continuation predicate. -/
def Step (R : X → X → Prop) (P : X → Prop) (x : X) : Prop :=
  ∃ y, R x y ∧ P y

theorem mono_step (R : X → X → Prop) : Mono (Step R) := by
  intro P Q h x hx
  obtain ⟨y, e, hy⟩ := hx
  exact ⟨y, e, h hy⟩

/-- A state lies in a set from which a further step is always possible. -/
def Live (R : X → X → Prop) : X → Prop := gfp (Step R)

def IsPath (R : X → X → Prop) (x : X) (p : Nat → X) : Prop :=
  p 0 = x ∧ ∀ n, R (p n) (p (n+1))

def HasPath (R : X → X → Prop) (x : X) : Prop := ∃ p, IsPath R x p

theorem live_iff_step (R : X → X → Prop) (x : X) :
    Live R x ↔ Step R (Live R) x :=
  gfp_iff (mono_step R) x

/-- Drop or prepend one edge. This equation alone does not imply greatestness. -/
theorem hasPath_iff_step (R : X → X → Prop) (x : X) :
    HasPath R x ↔ Step R (HasPath R) x := by
  constructor
  · rintro ⟨p, rfl, e⟩
    exact ⟨p 1, e 0, fun n => p (n+1), rfl, fun n => e (n+1)⟩
  · rintro ⟨y, h, p, rfl, e⟩
    let q : Nat → X := fun n => Nat.casesOn n x p
    refine ⟨q, rfl, ?_⟩
    intro n
    cases n with
    | zero => exact h
    | succ n => exact e n

theorem live_of_hasPath (h : HasPath R x) : Live R x :=
  gfp_coinduct (F := Step R) (P := HasPath R) (fun {y} => (hasPath_iff_step R y).mp) h

theorem live_of_serial (step : ∀ a, ∃ b, R a b) (x : X) : Live R x :=
  gfp_coinduct (F := Step R) (P := fun _ => True)
    (fun {a} _ => (step a).elim fun b e => ⟨b, e, trivial⟩) trivial

private theorem live_serial (R : X → X → Prop) (a : {y // Live R y}) :
    ∃ b : {y // Live R y}, R a.val b.val := by
  obtain ⟨b, e, hb⟩ := (live_iff_step R a.val).mp a.property
  exact ⟨⟨b, hb⟩, e⟩

/-- Apply DC on the subtype of live states. Dead ends elsewhere are harmless. -/
theorem hasPath_of_live (dc : DC.{u}) (h : Live R x) : HasPath R x := by
  obtain ⟨p, start, edges⟩ :=
    dc {y // Live R y} (fun a b => R a.val b.val) (live_serial R) ⟨x, h⟩
  exact ⟨fun n => (p n).val, congrArg Subtype.val start, edges⟩

theorem live_iff_hasPath (dc : DC.{u}) (R : X → X → Prop) (x : X) :
    Live R x ↔ HasPath R x :=
  ⟨hasPath_of_live dc, live_of_hasPath⟩

/-- Recovering DC only needs the characterization on serial relations. -/
theorem all_live_iff_hasPath_iff_dc :
    (∀ (X : Type u) (R : X → X → Prop) (x : X), Live R x ↔ HasPath R x) ↔ DC.{u} :=
  ⟨fun k X R step x => (k X R x).mp (live_of_serial step x),
   fun dc _ => live_iff_hasPath dc⟩

/-- Supply one certified successor at each live input, without making any
request at dead inputs. Iteration now returns an actual path. -/
def realize (next : ∀ a, Live R a → {b // R a b ∧ Live R b}) (x : X) (h : Live R x) :
    {p // IsPath R x p} :=
  let p : Nat → {y // Live R y} := Nat.rec ⟨x, h⟩ fun _ a =>
    let b := next a.val a.property
    ⟨b.val, b.property.2⟩
  ⟨fun n => (p n).val, rfl, fun n => (next (p n).val (p n).property).property.1⟩

/-- At most one successor. Existence is only required along a path. -/
def Deterministic (R : X → X → Prop) : Prop :=
  ∀ ⦃a b c⦄, R a b → R a c → b = c

theorem eq_at (d : Deterministic R) {p q : Nat → X}
    (hp : IsPath R x p) (hq : IsPath R x q) (n : Nat) : p n = q n := by
  induction n with
  | zero => exact hp.1.trans hq.1.symm
  | succ n ih =>
    have e : R (q n) (p (n+1)) := ih ▸ hp.2 n
    exact d e (hq.2 n)

/-- A deterministic relation presents its successor only in `Prop`. -/
def DeterministicExtract :=
  ∀ (X : Type u) (R : X → X → Prop), Deterministic R →
    ∀ x, Live R x → {p // IsPath R x p}

def extractOfUniqueChoice (uc : UniqueChoice.{u}) : DeterministicExtract.{u} :=
  fun _ R d => realize (R := R) fun a h =>
    uc.witness ⟨(live_iff_step R a).mp h, fun k l => d k.1 l.1⟩

/-- Conversely, the first edge out of `none` selects a point from any
inhabited subsingleton. No relation on an empty type needs a path. -/
def DeterministicExtract.toUniqueChoice (extract : DeterministicExtract.{u}) :
    UniqueChoice.{u} where
  select := fun {X} sub ne =>
    let R (_ b : Option X) := b.isSome = true
    have d : Deterministic R := by
      intro a b c hb hc
      cases b with
      | none => cases hb
      | some b =>
        cases c with
        | none => cases hc
        | some c => exact congrArg some (sub.allEq b c)
    have step (a : Option X) : ∃ b, R a b := ne.elim fun x => ⟨some x, rfl⟩
    let p := extract _ R d none (live_of_serial step none)
    (p.val 1).get (p.property.2 0)

/-- All implementations give the same path at every input. -/
theorem DeterministicExtract.ext (e e' : DeterministicExtract.{u}) : e = e' := by
  funext X R d x h
  exact Subtype.ext (funext (eq_at d (e X R d x h).property (e' X R d x h).property))

/-- A partial map can evaluate its successor from the domain proof. -/
private def advance (f : PartialMap X X) (a : X) (ha : Live f.Graph a) :
    {b // f.Graph a b ∧ Live f.Graph b} :=
  let step := (live_iff_step f.Graph a).mp ha
  let d : f.Defined a := step.elim fun _ e => e.1.elim fun d _ => d
  ⟨f.eval a d, f.graph_eval a d, step.elim fun _ e =>
    (f.graph_unique e.1 (f.graph_eval a d)) ▸ e.2⟩

theorem live_graph_iff_hasPath (f : PartialMap X X) (x : X) :
    Live f.Graph x ↔ HasPath f.Graph x :=
  ⟨fun h => ⟨_, (realize (advance f) x h).property⟩, live_of_hasPath⟩

/-- The precise domain of infinite iteration. -/
def iterate (f : PartialMap X X) : PartialMap X (Nat → X) where
  Defined := Live f.Graph
  eval x h := (realize (advance f) x h).val

theorem iterate_spec (f : PartialMap X X) (x : X) (h : Live f.Graph x) :
    IsPath f.Graph x ((iterate f).eval x h) :=
  (realize (advance f) x h).property

/-- Function extensionality enters only when identifying the two sequences. -/
theorem graph_iterate (f : PartialMap X X) (x : X) (p : Nat → X) :
    (iterate f).Graph x p ↔ IsPath f.Graph x p := by
  constructor
  · rintro ⟨h, rfl⟩
    exact iterate_spec f x h
  · intro hp
    have h := live_of_hasPath (R := f.Graph) (x := x) ⟨p, hp⟩
    have d : Deterministic f.Graph := fun _ _ _ => f.graph_unique
    exact ⟨h, funext (eq_at d (iterate_spec f x h) hp)⟩

/-- Demand path data uniformly for all relations and all live starting states. -/
def Extract :=
  ∀ (X : Type u) (R : X → X → Prop) (x : X), Live R x → {p // IsPath R x p}

def Extract.toRun (extract : Extract.{u}) : Run.{u} :=
  fun X R step x => extract X R x (live_of_serial step x)

def extractOfRun (run : Run.{u}) : Extract.{u} :=
  fun _ R x h =>
    let p := run {y // Live R y} (fun a b => R a.val b.val) (live_serial R) ⟨x, h⟩
    ⟨fun n => (p.val n).val, congrArg Subtype.val p.property.1, p.property.2⟩

/-- The type of all small inhabited types lives one universe higher. -/
theorem nonempty_extract_iff_ac : Nonempty (Extract.{u}) ↔ AC.{u+1,u} :=
  ⟨fun h => h.elim fun e => e.toRun.toSelector.toAC,
   fun ac => ac.nonemptySelector.elim fun c => ⟨extractOfRun c.toRun⟩⟩

end Tsumugi.Order.Paths
