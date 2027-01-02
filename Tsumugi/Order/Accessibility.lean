import Tsumugi.Order.Paths
import Tsumugi.Logic.ExcludedMiddle

/-!
# Accessibility, liveness and infinite paths

An edge R x y calls y from x. Lean's Acc expects the opposite convention.
The negation of accessibility, a post-fixed witness and an infinite path
are distinguished throughout.
-/
namespace Tsumugi.Order.Paths
open Tsumugi.Order.Pred
universe u
variable {X : Type u} {R : X → X → Prop} {x : X}

def AllNext (R : X → X → Prop) (P : X → Prop) (x : X) : Prop := ∀ y, R x y → P y

theorem mono_allNext (R : X → X → Prop) : Mono (AllNext R) :=
  fun _ _ h _ hx y e => h (hx y e)

/-- The node is accessible in the direction of recursive calls. -/
def Stops (R : X → X → Prop) (x : X) : Prop := Acc (fun y z => R z y) x

theorem stops_iff_lfp (R : X → X → Prop) (x : X) :
    Stops R x ↔ lfp (AllNext R) x := by
  constructor
  · intro h
    induction h with
    | intro y _ ih => exact (lfp_iff (mono_allNext R) y).mpr ih
  · exact fun hx => lfp_induct (F := AllNext R) (P := Stops R) (fun y h => Acc.intro y h) hx

theorem stops_iff_allNext (R : X → X → Prop) (x : X) :
    Stops R x ↔ AllNext R (Stops R) x :=
  ⟨fun h _ e => Acc.inv h e, fun h => Acc.intro x h⟩

theorem not_live_of_stops (h : Stops R x) : ¬ Live R x := by
  induction h with
  | intro y _ ih =>
    intro hy
    obtain ⟨z,e,hz⟩ := (live_iff_step R y).mp hy
    exact ih z e hz

theorem not_hasPath_of_stops (h : Stops R x) : ¬ HasPath R x :=
  fun hp => not_live_of_stops h (live_of_hasPath hp)

/-- The precise local step needed to coinduct on inaccessible nodes. -/
theorem not_stops_iff_live_iff (R : X → X → Prop) :
    (∀ x, ¬ Stops R x ↔ Live R x) ↔
      (∀ x, ¬ Stops R x → ∃ y, R x y ∧ ¬ Stops R y) := by
  constructor
  · intro h a ha
    obtain ⟨b,e,hb⟩ := (live_iff_step R a).mp ((h a).mp ha)
    exact ⟨b,e,(h b).mpr hb⟩
  · intro step a
    exact ⟨fun ha => gfp_coinduct (F := Step R) (P := fun y => ¬ Stops R y) step ha,
      fun hl hs => not_live_of_stops hs hl⟩

theorem live_of_not_stops (em : EM) (h : ¬ Stops R x) : Live R x := by
  refine ((not_stops_iff_live_iff R).mpr ?_ x).mp h
  intro a ha
  exact em.byContradiction fun none => ha (Acc.intro a fun b e =>
    em.byContradiction fun hb => none ⟨b,e,hb⟩)

/-- A single loop whose existence is guarded by an arbitrary proposition. -/
def loop (P : Prop) (_ _ : PUnit.{u+1}) : Prop := P

theorem loop_live (P : Prop) : Live (loop.{u} P) PUnit.unit ↔ P :=
  ⟨fun h => ((live_iff_step _ _).mp h).elim fun _ e => e.1,
   fun hp => live_of_serial (fun a => ⟨a,hp⟩) _⟩

theorem loop_stops (P : Prop) : Stops (loop.{u} P) PUnit.unit ↔ ¬ P :=
  ⟨fun h hp => not_live_of_stops h ((loop_live P).mpr hp),
   fun hn => Acc.intro _ fun _ e => False.elim (hn e)⟩

/-- A weaker negative disjunction already detects weak excluded middle. -/
theorem negative_cases_iff_wem :
    (∀ (X : Type u) (R : X → X → Prop) (x : X), ¬ Live R x ∨ ¬ Stops R x) ↔ WEM := by
  constructor
  · intro cases P
    exact (cases _ (loop P) PUnit.unit).imp
      (fun n hp => n ((loop_live P).mpr hp)) (fun n hn => n ((loop_stops P).mpr hn))
  · intro wem X R x
    exact (wem (Live R x)).imp_right fun h hs => h (not_live_of_stops hs)

/-- A universal converse to disjointness gives double negation elimination
on the one-point example. -/
theorem all_live_of_not_stops_iff_em :
    (∀ (X : Type u) (R : X → X → Prop) (x : X), ¬ Stops R x → Live R x) ↔ EM := by
  constructor
  · intro k
    exact em_of_double_negation fun P nn =>
      (loop_live P).mp (k _ (loop P) PUnit.unit fun h => nn ((loop_stops P).mp h))
  · exact fun em _ _ _ => live_of_not_stops em

theorem stops_or_live_iff_em :
    (∀ (X : Type u) (R : X → X → Prop) (x : X), Stops R x ∨ Live R x) ↔ EM := by
  constructor
  · intro k
    exact all_live_of_not_stops_iff_em.{u}.mp fun X R x hn => (k X R x).resolve_left hn
  · exact fun em _ R x => (em (Stops R x)).imp_right (live_of_not_stops em)

/-- Pointwise exclusion plus DC yields the usual path alternative. -/
theorem stops_or_hasPath (em : EM) (dc : DC.{u}) (R : X → X → Prop) (x : X) :
    Stops R x ∨ HasPath R x :=
  (stops_or_live_iff_em.mpr em X R x).imp_right (hasPath_of_live dc)

/-- Both inputs can be recovered. A serial relation has only live nodes,
and a single guarded loop already tests excluded middle. -/
theorem stops_or_hasPath_iff :
    (∀ (X : Type u) (R : X → X → Prop) (x : X), Stops R x ∨ HasPath R x) ↔
      EM ∧ DC.{u} := by
  constructor
  · intro k
    refine ⟨stops_or_live_iff_em.{u}.mp (fun X R x => (k X R x).imp_right live_of_hasPath),?_⟩
    intro X R serial x
    exact (k X R x).resolve_left fun h => not_live_of_stops h (live_of_serial serial x)
  · exact fun h _ => stops_or_hasPath h.1 h.2

end Tsumugi.Order.Paths
