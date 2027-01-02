import Tsumugi.Order
import Tsumugi.Order.AccGraph
import Tsumugi.Logic
import Tsumugi.Tactic

/-! Independent specifications and boundary cases for fixed points. -/
namespace TsumugiTest.Order
open Tsumugi Tsumugi.Order Tsumugi.Order.Paths
universe u v

-- Expand both sides, including the reversal of Lean's accessibility convention.
def pathSpec : Prop :=
  (∀ (X : Type u) (R : X → X → Prop) (x : X),
    Acc (fun y z => R z y) x ∨ ∃ p : Nat → X, p 0 = x ∧ ∀ n, R (p n) (p (n+1))) ↔
  (∀ P : Prop, P ∨ ¬ P) ∧
    (∀ (X : Type u) (R : X → X → Prop), (∀ x, ∃ y, R x y) →
      ∀ x, ∃ p : Nat → X, p 0 = x ∧ ∀ n, R (p n) (p (n+1)))

#tsumugi_audit_full stops_or_hasPath_iff : pathSpec

def dcSpec : Prop :=
  (∀ (X : Type u) (R : X → X → Prop) (x : X),
    (∃ P : X → Prop, (∀ y, P y → ∃ z, R y z ∧ P z) ∧ P x) ↔
      (∃ f : Nat → X, f 0 = x ∧ ∀ n, R (f n) (f (n+1)))) ↔ DC.{u}

#tsumugi_audit_full all_live_iff_hasPath_iff_dc : dcSpec

def lpoSpec : Prop :=
  (∀ f : PartialMap Nat Nat, (∀ n, Decidable (f.Defined n)) →
    (Acc (fun y z => f.Graph z y) 0 ∨
      ∃ p : Nat → Nat, p 0 = 0 ∧ ∀ n, f.Graph (p n) (p (n+1)))) ↔
  ∀ b : Nat → Bool, (∃ n, b n = true) ∨ ∀ n, b n = false

#tsumugi_audit_full graph_cases_iff_lpo : lpoSpec

-- The existing recursion graph really has this least fixed predicate as its domain.
example {X : Type u} {R : X → X → Prop} {C : X → Type v}
    (F : (x : X) → ((y : X) → R x y → C y) → C x) (x : X) :
    (∃ a, Tsumugi.WellFounded.Graph (r := fun y z => R z y) F x a) ↔
      Pred.lfp (AllNext R) x :=
  (Tsumugi.WellFounded.Graph.exists_iff_acc F).trans (stops_iff_lfp R x)

-- No monotonicity is needed for the comparison rules. Unfolding fails here.
def negate (P : Unit → Prop) (x : Unit) : Prop := ¬ P x

theorem no_fixed : ¬ ∃ P, ∀ x, P x ↔ negate P x := by
  rintro ⟨P,e⟩
  have h : ¬ P () := fun hp => (e ()).mp hp hp
  exact h ((e ()).mpr h)

example : ¬ Pred.Mono negate :=
  fun m => no_fixed ⟨_,Pred.lfp_iff m⟩

example : ¬ Pred.lfp (fun P : Unit → Prop => P) () :=
  fun h => Pred.lfp_induct (F := id) (P := fun _ => False) (fun _ hx => hx) h

example : Pred.gfp (fun P : Unit → Prop => P) () :=
  Pred.gfp_coinduct (F := id) (P := fun _ => True) (fun _ hx => hx) trivial

-- The infimum of fixed predicates need not be their intersection.
namespace Fork

def split (P : Option Bool → Prop) : Option Bool → Prop
  | none => P (some true) ∨ P (some false)
  | some b => P (some b)

theorem mono : Pred.Mono split := by
  intro P Q h x hx
  cases x with
  | none => exact Or.imp (fun a => h a) (fun a => h a) hx
  | some _ => exact h hx

abbrev Solution := {P // split P = P}

def side (b : Bool) : Solution :=
  let P : Option Bool → Prop := fun x => x = none ∨ x = some b
  ⟨P,funext fun x => by
    cases x with
    | some _ => rfl
    | none =>
      apply propext
      refine ⟨fun _ => .inl rfl,?_⟩
      intro _
      cases b with
      | true => exact Or.inl (Or.inr rfl)
      | false => exact Or.inr (Or.inr rfl)⟩

def family (p : Solution) : Prop := ∃ b, p = side b

def meet : Solution :=
  ((Pred.infima (Option Bool)).fixed (f := split) mono (Pred.antisymmetric _)).inf family

theorem different : (∀ p, family p → p.val none) ∧ ¬ meet.val none := by
  constructor
  · rintro _ ⟨_,rfl⟩
    exact Or.inl rfl
  · intro h
    have hm : ((Pred.inclusion (Option Bool)).fixed split).IsInf family meet :=
      ((Pred.infima _).fixed (f := split) mono (Pred.antisymmetric _)).spec family
    have ht : Pred.Sub meet.val (side true).val := hm.lower ⟨true,rfl⟩
    have hf : Pred.Sub meet.val (side false).val := hm.lower ⟨false,rfl⟩
    have k : split meet.val none := by rw [meet.property]; exact h
    cases k with
    | inl a => exact (hf a).elim (fun e => nomatch e) (fun e => nomatch e)
    | inr a => exact (ht a).elim (fun e => nomatch e) (fun e => nomatch e)

end Fork

def up : PartialMap Nat Nat where
  Defined x := 0 < x
  eval x _ := x+1

theorem positive : (iterate up).Defined 1 :=
  live_of_hasPath (R := up.Graph) (x := 1)
    ⟨fun n => n+1, rfl, fun n => ⟨Nat.zero_lt_succ n, rfl⟩⟩

example : (iterate up).eval 1 positive 7 = 8 := rfl

example : ¬ (iterate up).Defined 0 := by
  intro h
  obtain ⟨_, ⟨h₀, _⟩, _⟩ := (live_iff_step up.Graph 0).mp h
  exact Nat.not_lt_zero _ h₀

def bits (n : Nat) : Bool := n == 2
abbrev dec : DecidablePred (scan bits).Defined :=
  fun n => inferInstanceAs (Decidable (bits n = false))

example : stoppedBy (scan bits) dec 0 0 = false := rfl
example : stoppedBy (scan bits) dec 2 0 = false := rfl
example : stoppedBy (scan bits) dec 3 0 = true := rfl
example : Stops (scan bits).Graph 0 := (stops_iff_stoppedBy _ dec 0).mpr ⟨3,rfl⟩

-- Distinguish global claims from the same claim on a single relation.
theorem singleRelation {X : Type u} (R : X → X → Prop)
    (_h : ∀ x, Stops R x ∨ HasPath R x) : True := trivial
theorem dichotomy (_h : ∀ (X : Type u) (R : X → X → Prop) (x : X),
    Stops R x ∨ HasPath R x) : True := trivial
theorem negative (_h : ∀ (X : Type u) (R : X → X → Prop) (x : X),
    ¬ Live R x ∨ ¬ Stops R x) : True := trivial
theorem classicalStep (_h : ∀ (X : Type u) (R : X → X → Prop) (x : X),
    ¬ Stops R x → Live R x) : True := trivial
theorem casesLive (_h : ∀ (X : Type u) (R : X → X → Prop) (x : X),
    Stops R x ∨ Live R x) : True := trivial
theorem atZero (_h : ∀ g : PartialMap Nat Nat, DecidablePred g.Defined →
    Stops g.Graph 0 ∨ HasPath g.Graph 0) : True := trivial
theorem oneMap (g : PartialMap Nat Nat) (_h : DecidablePred g.Defined →
    Stops g.Graph 0 ∨ HasPath g.Graph 0) : True := trivial
theorem extractExists (_h : Nonempty (Extract.{u})) : True := trivial

#tsumugi_consequences singleRelation []
#tsumugi_consequences dichotomy [EM, WEM, LPO]
#tsumugi_consequences negative [WEM]
#tsumugi_consequences classicalStep [EM, WEM, LPO]
#tsumugi_consequences casesLive [EM, WEM, LPO]
#tsumugi_consequences atZero [LPO]
#tsumugi_consequences oneMap []
#tsumugi_consequences extractExists [EM, WEM, LPO]
#tsumugi_consequences Extract.toRun [EM, WEM, LPO]
#tsumugi_consequences DeterministicExtract.toUniqueChoice []
#tsumugi_consequences hasPath_of_live []
#tsumugi_consequences stops_or_hasPath_iff []
#tsumugi_consequences graph_cases [LPO]

end TsumugiTest.Order
