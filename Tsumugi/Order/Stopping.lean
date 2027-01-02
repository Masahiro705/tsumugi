import Tsumugi.Order.Accessibility
import Tsumugi.Order.Iteration

/-!
# Finite tests for a partial map

Deciding definedness at each step suffices for a bounded test. The
alternative between eventual stopping and an infinite run, even just
on the naturals, has precisely the strength of LPO.
-/
namespace Tsumugi.Order.Paths
open Tsumugi.Order.Pred
universe u
variable {X : Type u} (f : PartialMap X X) (d : DecidablePred f.Defined)

/-- Each successor family can be listed in Prop. No enumeration function
or decision procedure for equality on states is assumed. -/
def FinitelyBranching (R : X → X → Prop) : Prop :=
  ∀ x, ∃ l : List X, ∀ y, R x y ↔ y ∈ l

theorem finitary_allNext_iff (R : X → X → Prop) :
    Finitary (AllNext R) ↔ FinitelyBranching R := by
  constructor
  · intro h x
    obtain ⟨l,k,t⟩ := h (R x) x (fun _ e => e)
    exact ⟨l,fun y => ⟨t y,k y⟩⟩
  · intro h P x hx
    obtain ⟨l,k⟩ := h x
    exact ⟨l,fun y hy => hx y ((k y).mpr hy),fun y => (k y).mp⟩

theorem stops_iff_finiteStages {R : X → X → Prop} (h : FinitelyBranching R) (x : X) :
    Stops R x ↔ finiteStages (AllNext R) x :=
  let m := mono_allNext R
  (stops_iff_lfp R x).trans (lfp_iff_finiteStages m
    (((finitary_allNext_iff R).mpr h).omegaContinuous m) x)

/-- Even with at most one successor, exhibiting a list of all successors
is equivalent to settling definedness at that input in Prop. -/
theorem graph_finitelyBranching_iff :
    FinitelyBranching f.Graph ↔ ∀ x, f.Defined x ∨ ¬ f.Defined x := by
  constructor
  · intro h x
    obtain ⟨l,k⟩ := h x
    cases l with
    | nil =>
      right
      intro a
      exact nomatch (k _).mp (f.graph_eval x a)
    | cons y ys => exact Or.inl (((k y).mpr (.head ys)).elim fun a _ => a)
  · intro cases x
    cases cases x with
    | inr hn =>
      exact ⟨[],fun _ => ⟨fun e => e.elim fun a _ => False.elim (hn a),
        fun hy => nomatch hy⟩⟩
    | inl a =>
      refine ⟨[f.eval x a],fun y => ⟨fun e =>
        (f.graph_unique (f.graph_eval x a) e) ▸ (List.Mem.head _),?_⟩⟩
      intro hy
      cases hy with
      | head => exact f.graph_eval x a
      | tail _ t => nomatch t

/-- Zero tests observe no failure. Test the initial state first. -/
def stoppedBy (n : Nat) (x : X) : Bool :=
  Nat.rec (motive := fun _ => X → Bool) (fun _ => false)
    (fun _ prev y => @dite Bool (f.Defined y) (d y)
      (fun h => prev (f.eval y h)) (fun _ => true)) n x

theorem stoppedBy_iff_stage (n : Nat) (x : X) :
    stoppedBy f d n x = true ↔ stage (AllNext f.Graph) n x := by
  induction n generalizing x with
  | zero => exact ⟨fun h => (nomatch h),fun h => False.elim h⟩
  | succ n ih =>
    change (@dite Bool (f.Defined x) (d x) (fun h => stoppedBy f d n (f.eval x h))
      (fun _ => true)) = true ↔ AllNext f.Graph (stage (AllNext f.Graph) n) x
    cases d x with
    | isFalse hn =>
      exact ⟨fun _ _ e => e.elim fun a _ => False.elim (hn a),fun _ => rfl⟩
    | isTrue a =>
      exact ⟨fun h _ e => (f.graph_unique (f.graph_eval x a) e) ▸ (ih _).mp h,
        fun h => (ih _).mpr (h _ (f.graph_eval x a))⟩

theorem stops_iff_stoppedBy (x : X) :
    Stops f.Graph x ↔ ∃ n, stoppedBy f d n x = true := by
  have h := (graph_finitelyBranching_iff f).mpr fun a => @Decidable.em _ (d a)
  refine (stops_iff_finiteStages h x).trans ?_
  exact ⟨fun ⟨n,h⟩ => ⟨n,(stoppedBy_iff_stage f d n x).mpr h⟩,
         fun ⟨n,h⟩ => ⟨n,(stoppedBy_iff_stage f d n x).mp h⟩⟩

/-- Only stability of the domain is needed to continue from a node
whose accessibility leads to a contradiction. -/
theorem graph_live_of_not_stops (stable : ∀ a, ¬ ¬ f.Defined a → f.Defined a)
    (x : X) (hx : ¬ Stops f.Graph x) : Live f.Graph x := by
  refine (not_stops_iff_live_iff f.Graph).mpr ?_ x |>.mp hx
  intro a ha
  have h := stable a fun hn => ha (Acc.intro a fun _ e => e.elim fun b _ => False.elim (hn b))
  exact ⟨_,f.graph_eval a h,fun hs =>
    ha (Acc.intro a fun _ e => (f.graph_unique (f.graph_eval a h) e) ▸ hs)⟩

theorem graph_hasPath_iff (x : X) :
    HasPath f.Graph x ↔ ∀ n, stoppedBy f d n x = false := by
  constructor
  · exact fun hp n => Bool.eq_false_iff.mpr fun h =>
      not_hasPath_of_stops ((stops_iff_stoppedBy f d x).mpr ⟨n,h⟩) hp
  · intro h
    apply (live_graph_iff_hasPath f x).mp
    apply graph_live_of_not_stops f (fun a nn => (@Decidable.em _ (d a)).resolve_right nn)
    intro hs
    obtain ⟨n,hn⟩ := (stops_iff_stoppedBy f d x).mp hs
    exact Bool.eq_false_iff.mp (h n) hn

include d in
theorem graph_cases (lpo : LPO) (x : X) : Stops f.Graph x ∨ HasPath f.Graph x :=
  (lpo fun n => stoppedBy f d n x).imp (stops_iff_stoppedBy f d x).mpr
    (graph_hasPath_iff f d x).mpr

/-- Read one bit at a time, advancing precisely on false. -/
def scan (b : Nat → Bool) : PartialMap Nat Nat where
  Defined i := b i = false
  eval i _ := i+1

theorem scan_stops {b : Nat → Bool} {i : Nat} (h : Stops (scan b).Graph i) :
    ∃ n, b n = true := by
  induction h with
  | intro j _ ih =>
    cases e : b j with
    | true => exact ⟨j,e⟩
    | false => exact ih _ ((scan b).graph_eval j e)

theorem scan_hasPath {b : Nat → Bool} (h : HasPath (scan b).Graph 0) :
    ∀ n, b n = false := by
  obtain ⟨p,hp,edges⟩ := h
  have idx (n : Nat) : p n = n := by
    induction n with
    | zero => exact hp
    | succ n ih =>
      obtain ⟨_,e⟩ := edges n
      exact e.symm.trans (congrArg Nat.succ ih)
  intro n
  obtain ⟨hn,_⟩ := edges n
  exact (idx n) ▸ (show b (p n) = false from hn)

/-- A single initial state on the naturals suffices for necessity. -/
theorem graph_cases_iff_lpo :
    (∀ g : PartialMap Nat Nat, DecidablePred g.Defined →
      Stops g.Graph 0 ∨ HasPath g.Graph 0) ↔ LPO := by
  constructor
  · intro k b
    exact (k (scan b) (fun n => inferInstanceAs (Decidable (b n = false)))).imp
      scan_stops scan_hasPath
  · exact fun lpo g dec => graph_cases g dec lpo 0

end Tsumugi.Order.Paths
