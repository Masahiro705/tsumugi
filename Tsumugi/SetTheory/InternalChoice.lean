import Tsumugi.SetTheory.RealCoding
import Tsumugi.SetTheory.PartitionGame
import Tsumugi.SetTheory.ZF

/-!
# From a model's own choice axiom to a game in that model

Separation forms each equivalence class of reals, Replacement collects
the classes, internal AC supplies a transversal, and a second separation
forms the payoff. None of these steps requires a realization in the model
of an arbitrary Lean predicate or an externally chosen section.
-/

namespace Tsumugi.SetTheory

universe u
variable {U : Type u} {E : MembershipRel U} {M : Class U}

open Game PartitionGame

namespace PartitionGame

private def iffF {n : Nat} (p q : Formula n) : Formula n :=
  .conj (.imp p q) (.imp q p)

private theorem iffF_spec {n : Nat} (p q : Formula n) (ρ : Fin n → U) :
    (iffF p q).Realize E M ρ ↔ (p.Realize E M ρ ↔ q.Realize E M ρ) :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

/-- The orientation is fixed before quantifying over all sufficiently
large positions. `w` denotes ω. The only order test is membership. -/
def eventualF {n : Nat} (flip : Bool) (w x y : Fin n) : Formula n :=
  let p := Formula.mem (0 : Fin (n+2)) x.succ.succ
  let q := Formula.mem (0 : Fin (n+2)) y.succ.succ
  .bex w (.ball w.succ (.imp (.mem 1 0) (iffF p (if flip then q.neg else q))))

def relatedF {n : Nat} (w x y : Fin n) : Formula n :=
  .disj (eventualF false w x y) (eventualF true w x y)

/-- Input order is the candidate class, its generating real, ω, and ℝ. -/
def classF : Formula 4 :=
  .all (iffF (.mem 0 1) (.conj (.mem 0 4) (relatedF 3 2 0)))

/-- Input order is the play, transversal, ω, and ℝ. -/
def winsF : Formula 4 :=
  .bex 3 (.conj (.mem 0 2) (eventualF false 3 1 0))

theorem winsF_bounded : winsF.Bounded := by
  exact ⟨trivial, trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

end PartitionGame

namespace BaireCode

variable (c : BaireCode E) (tr : Transitive E M) (hw : M c.omega)

include tr hw in
theorem eventualF_iff {n : Nat} (ρ : Fin n → U) (w i j : Fin n)
    (x y : Play) (h : ρ w = c.omega) (hi : ρ i = c.real x) (hj : ρ j = c.real y)
    (flip : Bool) :
    (eventualF flip w i j).Realize E M ρ ↔
      ∃ b, ∀ k : Nat, b < k → (bit x k ↔ if flip then ¬ bit y k else bit y k) := by
  have readBits (b k : Nat) :
      (iffF (.mem (0 : Fin (n+2)) i.succ.succ)
        (if flip then (.mem 0 j.succ.succ : Formula (n+2)).neg else .mem 0 j.succ.succ)).Realize
          E M (extend (c.nat k) (extend (c.nat b) ρ)) ↔
      (bit x k ↔ if flip then ¬ bit y k else bit y k) := by
    apply (iffF_spec _ _ _).trans
    have left : E (c.nat k) (ρ i) ↔ bit x k := hi ▸ c.read x k
    have right : E (c.nat k) (ρ j) ↔ bit y k := hj ▸ c.read y k
    cases flip
    · exact iff_congr left right
    · exact iff_congr left (not_congr right)
  have mem (k : Nat) : E (c.nat k) (ρ w) := h ▸ (c.mem_omega _).mpr ⟨k, rfl⟩
  have inside (k : Nat) : M (c.nat k) := tr ((c.mem_omega _).mpr ⟨k, rfl⟩) hw
  constructor
  · rintro ⟨u, _, hu, rest⟩
    change E u (ρ w) at hu
    obtain ⟨b, rfl⟩ := (c.mem_omega _).mp (h ▸ hu)
    exact ⟨b, fun k hk => (readBits b k).mp
      (rest _ (inside k) (mem k) ((c.lt_iff _ _).mpr hk))⟩
  · rintro ⟨b, rest⟩
    refine ⟨_, inside b, mem b, ?_⟩
    intro u _ hu lt
    change E u (ρ w) at hu
    obtain ⟨k, rfl⟩ := (c.mem_omega _).mp (h ▸ hu)
    exact (readBits b k).mpr (rest k ((c.lt_iff _ _).mp lt))

include tr hw in
theorem relatedF_iff {n : Nat} (ρ : Fin n → U) (w i j : Fin n)
    (x y : Play) (h : ρ w = c.omega) (hi : ρ i = c.real x) (hj : ρ j = c.real y) :
    (relatedF w i j).Realize E M ρ ↔ Related x y :=
  or_congr (c.eventualF_iff tr hw ρ w i j x y h hi hj false)
    (c.eventualF_iff tr hw ρ w i j x y h hi hj true)

/-- A represented equivalence class of real codes. -/
def Fibre (x : Play) (a : U) : Prop :=
  Subset E a c.space ∧ ∀ y, E (c.real y) a ↔ Related x y

theorem Fibre.eq {x y : Play} {a b : U} (ha : c.Fibre x a) (hb : c.Fibre y b)
    (zf : ZF E M) (ma : M a) (mb : M b) (r : Related x y) : a = b := by
  apply zf.ext a ma b mb
  intro z _
  have same (hz : E z c.space) : E z a ↔ E z b := by
    obtain ⟨p, rfl⟩ := (c.mem_space _).mp hz
    exact (ha.2 p).trans ((show Related x p ↔ Related y p from
      ⟨r.symm.trans, r.trans⟩).trans (hb.2 p).symm)
  exact ⟨fun hz => (same (ha.1 hz)).mp hz, fun hz => (same (hb.1 hz)).mpr hz⟩

variable (hs : M c.space) (zf : ZF E M)

def params (c : BaireCode E) : Fin 2 → U :=
  extend c.omega (fun _ : Fin 1 => c.space)

theorem params_in (hw : M c.omega) (hs : M c.space) : InClass M c.params :=
  InClass.extend (ρ := fun _ : Fin 1 => c.space) (fun _ => hs) hw

include tr hw hs in
theorem classF_iff (x : Play) {a : U} (ma : M a) :
    classF.Realize E M (extend a (extend (c.real x) c.params)) ↔ c.Fibre x a := by
  let ρ := extend a (extend (c.real x) c.params)
  have spec (z : U) := iffF_spec (E := E) (M := M) (.mem (0 : Fin 5) 1)
    (.conj (.mem 0 4) (relatedF 3 2 0)) (extend z ρ)
  have rel (y : Play) :=
    c.relatedF_iff tr hw (extend (c.real y) ρ) 3 2 0 x y rfl rfl rfl
  constructor
  · intro h
    refine ⟨fun z hz => (((spec z).mp (h z (tr hz ma))).mp hz).1, fun y => ?_⟩
    have mem := (spec (c.real y)).mp (h _ (c.allReals tr hs y))
    exact ⟨fun hy => (rel y).mp (mem.mp hy).2,
      fun hy => mem.mpr ⟨c.mem y, (rel y).mpr hy⟩⟩
  · intro h z _
    apply (spec z).mpr
    constructor
    · intro hz
      obtain ⟨y, rfl⟩ := (c.mem_space _).mp (h.1 hz)
      exact ⟨c.mem y, (rel y).mpr ((h.2 y).mp hz)⟩
    · rintro ⟨hz, hr⟩
      obtain ⟨y, rfl⟩ := (c.mem_space z).mp hz
      exact (h.2 y).mpr ((rel y).mp hr)

include tr hw hs zf in
theorem fibre_exists (x : Play) : ∃ a, M a ∧ c.Fibre x a := by
  have pars := (c.params_in hw hs).extend (c.allReals tr hs x)
  obtain ⟨a, ma, spec⟩ := zf.separate tr (relatedF 2 1 0) pars hs
  refine ⟨a, ma, fun z hz => ((spec z).mp hz).1, fun y => ?_⟩
  have rel := c.relatedF_iff tr hw (extend (c.real y) (extend (c.real x) c.params))
    2 1 0 x y rfl rfl rfl
  exact (spec _).trans ⟨fun h => rel.mp h.2, fun h => ⟨c.mem y, rel.mpr h⟩⟩

include tr hw hs zf in
/-- A use of Replacement in the model, with no function selecting a
class object for every real in the metatheory. -/
theorem partition :
    ∃ f, M f ∧ IsPartition E M f ∧
      ∀ a, M a → (E a f ↔ ∃ x, c.Fibre x a) := by
  have functional (z : U) (_ : M z) (hz : E z c.space) :
      HasUnique fun a => M a ∧ classF.Realize E M (extend a (extend z c.params)) := by
    obtain ⟨x, rfl⟩ := (c.mem_space _).mp hz
    obtain ⟨a, ma, ha⟩ := c.fibre_exists tr hw hs zf x
    refine ⟨⟨a, ma, (c.classF_iff tr hw hs x ma).mpr ha⟩, ?_⟩
    rintro b d ⟨mb, hb⟩ ⟨md, hd⟩
    exact Fibre.eq c ((c.classF_iff tr hw hs x mb).mp hb)
      ((c.classF_iff tr hw hs x md).mp hd) zf mb md (Related.refl x)
  obtain ⟨f, mf, spec⟩ := zf.replacement classF c.params (c.params_in hw hs) _ hs functional
  have mem (a : U) (ma : M a) : E a f ↔ ∃ x, c.Fibre x a := by
    rw [spec a ma]
    constructor
    · rintro ⟨z, _, hz, h⟩
      obtain ⟨x, rfl⟩ := (c.mem_space _).mp hz
      exact ⟨x, (c.classF_iff tr hw hs x ma).mp h⟩
    · rintro ⟨x, h⟩
      exact ⟨_, c.allReals tr hs x, c.mem x, (c.classF_iff tr hw hs x ma).mpr h⟩
  refine ⟨f, mf, ⟨?_, ?_⟩, mem⟩
  · intro a ma ha
    obtain ⟨x, hx⟩ := (mem a ma).mp ha
    exact ⟨_, c.allReals tr hs x, (hx.2 x).mpr (Related.refl x)⟩
  · intro a ma ha b mb hb z _ hza hzb
    obtain ⟨x, hx⟩ := (mem a ma).mp ha
    obtain ⟨y, hy⟩ := (mem b mb).mp hb
    obtain ⟨u, rfl⟩ := (c.mem_space _).mp (hx.1 hza)
    exact Fibre.eq c hx hy zf ma mb
      (((hx.2 u).mp hza).trans ((hy.2 u).mp hzb).symm)

include tr hw hs zf in
theorem represents {f t : U} (spec : ∀ a, M a → (E a f ↔ ∃ x, c.Fibre x a))
    (one : IsTransversal E M f t) :
    Subset E t c.space ∧ Represents (payoff E c.real t) := by
  obtain ⟨mt, sub, pick⟩ := one
  constructor
  · intro z hz
    obtain ⟨a, ma, haf, hza⟩ := sub z (tr hz mt) hz
    obtain ⟨_, h⟩ := (spec a ma).mp haf
    exact h.1 hza
  · intro x
    obtain ⟨a, ma, h⟩ := c.fibre_exists tr hw hs zf x
    have one := pick a ma ((spec a ma).mpr ⟨x, h⟩)
    obtain ⟨u, _, hua, hut⟩ := one.exists_witness
    obtain ⟨y, rfl⟩ := (c.mem_space _).mp (h.1 hua)
    refine ⟨⟨y, (h.2 y).mp hua, hut⟩, ?_⟩
    rintro p q ⟨rp, tp⟩ ⟨rq, tq⟩
    exact c.injective (one.unique ⟨c.allReals tr hs p, (h.2 p).mpr rp, tp⟩
      ⟨c.allReals tr hs q, (h.2 q).mpr rq, tq⟩)

include tr hw hs zf in
/-- AC is used only on the family just constructed. -/
theorem transversal (ac : InternalAC E M) :
    ∃ t, M t ∧ Subset E t c.space ∧ Represents (payoff E c.real t) := by
  obtain ⟨f, mf, part, spec⟩ := c.partition tr hw hs zf
  obtain ⟨t, pick⟩ := ac f mf part
  exact ⟨t, pick.1, c.represents tr hw hs zf spec pick⟩

include tr hw hs in
theorem winsF_iff (t : U) (x : Play) :
    winsF.Realize E M (extend (c.real x) (extend t c.params)) ↔
      wins (payoff E c.real t) x := by
  have rel (y : Play) := c.eventualF_iff tr hw
    (extend (c.real y) (extend (c.real x) (extend t c.params))) 3 1 0 x y rfl rfl rfl false
  constructor
  · rintro ⟨z, _, hz, hzt, h⟩
    obtain ⟨y, rfl⟩ := (c.mem_space z).mp hz
    exact ⟨y, hzt, (rel y).mp h⟩
  · rintro ⟨y, hyt, h⟩
    exact ⟨_, c.allReals tr hs y, c.mem y, hyt, (rel y).mpr h⟩

include tr hw hs in
theorem undetermined_of_spec {a t : U} (rep : Represents (payoff E c.real t))
    (h : ∀ z, E z a ↔ E z c.space ∧ winsF.Realize E M (extend z (extend t c.params))) :
    Subset E a c.space ∧ ¬ Determined (payoff E c.real a) := by
  have eq : payoff E c.real a = wins (payoff E c.real t) := by
    funext x
    apply propext
    exact (h _).trans ⟨fun g => (c.winsF_iff tr hw hs t x).mp g.2,
      fun g => ⟨c.mem x, (c.winsF_iff tr hw hs t x).mpr g⟩⟩
  exact ⟨fun z hz => ((h z).mp hz).1, eq.symm ▸ PartitionGame.undetermined rep⟩

include tr hw hs zf in
/-- Whenever the transversal belongs to a transitive model, bounded
separation produces an undetermined payoff in that same model. -/
theorem game_of_transversal {t : U} (mt : M t) (rep : Represents (payoff E c.real t)) :
    ∃ a, M a ∧ Subset E a c.space ∧ ¬ Determined (payoff E c.real a) := by
  obtain ⟨a, ma, h⟩ := zf.separate tr winsF ((c.params_in hw hs).extend mt) hs
  exact ⟨a, ma, c.undetermined_of_spec tr hw hs rep h⟩

include tr hw hs zf in
theorem undetermined_of_ac (ac : InternalAC E M) :
    ∃ a, M a ∧ Subset E a c.space ∧ ¬ Determined (payoff E c.real a) := by
  obtain ⟨_, mt, _, rep⟩ := c.transversal tr hw hs zf ac
  exact c.game_of_transversal tr hw hs zf mt rep

include tr hw hs zf in
theorem not_ac_of_ad (ad : InternalAD E M c.real c.space) : ¬ InternalAC E M := by
  intro ac
  obtain ⟨_, ma, sub, bad⟩ := c.undetermined_of_ac tr hw hs zf ac
  exact ad.excludes (c.allReals tr hs) sub bad ma

end BaireCode
end Tsumugi.SetTheory
