import Tsumugi.SetTheory.Closure
import Tsumugi.SetTheory.Definability

/-!
# From bounds and reflection to the remaining axioms of L(a)

These are sufficient external hypotheses on the hierarchy. For Power Set
one stage must contain every constructible subset of a fixed set. For
Replacement one stage per graph formula suffices, provided it also reflects
existence of an output. No single stage is required to reflect all formulas.
-/

namespace Tsumugi.SetTheory.Constructible

universe u
variable {U : Type u}

/-- Compare a formula on a level and on the union, with parameters from
the level. -/
def Reflects (E : MembershipRel U) (M N : Class U) {n : Nat} (φ : Formula n) : Prop :=
  ∀ ρ, InClass M ρ → (φ.Realize E M ρ ↔ φ.Realize E N ρ)

structure Reflection (E : MembershipRel U) (wf : _root_.WellFounded E) (a : U) : Prop where
  represented : ∀ i, IsOrdinal E i → ∃ s, ∀ z, E z s ↔ level E wf a i z
  bounded : ∀ x, Constructible E wf a x → ∃ i, IsOrdinal E i ∧ level E wf a i x ∧
    ∀ y, Constructible E wf a y → Subset E y x → level E wf a i y
  reflect : ∀ i, IsOrdinal E i → ∀ {n : Nat} (φ : Formula (n+2)),
    ∃ j, IsOrdinal E j ∧ Included (level E wf a i) (level E wf a j) ∧
      Reflects E (level E wf a j) (Constructible E wf a) φ ∧
      Reflects E (level E wf a j) (Constructible E wf a) (.ex φ)

variable {E : MembershipRel U} {wf : _root_.WellFounded E} {a : U}

/-- Every level is an actual set of the ambient structure. -/
def Represented (E : MembershipRel U) (wf : _root_.WellFounded E) (a : U) : Prop :=
  ∀ i, IsOrdinal E i → ∃ s, ∀ z, E z s ↔ level E wf a i z

/-- All internal subsets of a fixed object occur at a common ordinal level. -/
def SubsetsBounded (E : MembershipRel U) (wf : _root_.WellFounded E) (a x : U) : Prop :=
  ∃ i, IsOrdinal E i ∧ level E wf a i x ∧
    ∀ y, Constructible E wf a y → Subset E y x → level E wf a i y

/-- The ambient model supplies the object. Its definition over the stage
places that object in L(a). -/
theorem Represented.define (h : Represented E wf a) (zf : ZF E (UniverseClass U))
    {i : U} (hi : IsOrdinal E i) {n : Nat} (φ : Formula (n+1)) {ρ : Fin n → U}
    (params : InClass (level E wf a i) ρ) :
    ∃ b, Constructible E wf a b ∧ ∀ z, E z b ↔
      level E wf a i z ∧ φ.Realize E (level E wf a i) (extend z ρ) := by
  obtain ⟨s, hs⟩ := h i hi
  have hp : InClass (fun z => E z s) ρ := fun k => (hs _).mpr (params k)
  obtain ⟨b, _, d, spec⟩ := zf.definableSubset (transitive_universe E) trivial φ hp
  refine ⟨b, of_def E wf a zf hi ((def_congr E hs b).mp d), fun z => (spec z).trans ?_⟩
  have same (hz : E z s) := φ.realize_congr E hs (hp.extend hz)
  exact ⟨fun hz => ⟨(hs z).mp hz.1, (same hz.1).mp hz.2⟩, fun hz =>
    let m := (hs z).mpr hz.1
    ⟨m, (same m).mpr hz.2⟩⟩

/-- If an internal power set exists, its own level contains every
internal subset, by transitivity. No ambient ZF is required. -/
theorem subsetsBounded_of_power {x p : U} (hx : Constructible E wf a x)
    (hp : IsPower E (Constructible E wf a) x p) : SubsetsBounded E wf a x := by
  obtain ⟨i, hi, pi⟩ := hp.1
  have all : ∀ y, Constructible E wf a y → Subset E y x → level E wf a i y :=
    fun y hy sub => level_transitive E wf a hi.1
      ((hp.mem_iff (transitive E wf a) y).mpr ⟨hy, sub⟩) pi
  exact ⟨i, hi, all x hx (fun _ h => h), all⟩

/-- With represented levels, the bound is exactly the missing Power Set
condition for a given object. The reflection of formulas is unnecessary. -/
theorem Represented.power_iff (h : Represented E wf a) (zf : ZF E (UniverseClass U))
    {x : U} (hx : Constructible E wf a x) :
    (∃ p, IsPower E (Constructible E wf a) x p) ↔ SubsetsBounded E wf a x := by
  refine ⟨fun ⟨_, hp⟩ => subsetsBounded_of_power hx hp, ?_⟩
  rintro ⟨i, hi, xi, bound⟩
  have tr := level_transitive E wf a hi.1
  let φ : Formula 2 := .ball newest (.mem newest newest.succ.succ)
  obtain ⟨p, hp, spec⟩ := h.define zf hi φ (ρ := fun _ => x) (fun _ => xi)
  refine ⟨p, hp, fun y hy => (spec y).trans (Iff.trans ?_ (subsetIn_iff (transitive E wf a) hy).symm)⟩
  exact ⟨fun g _ hz => g.2 _ (tr hz g.1) hz,
    fun sub => ⟨bound y hy sub, fun _ _ hz => sub hz⟩⟩

namespace Reflection

theorem define (h : Reflection E wf a) (zf : ZF E (UniverseClass U))
    {i : U} (hi : IsOrdinal E i) {n : Nat} (φ : Formula (n+1)) {ρ : Fin n → U}
    (params : InClass (level E wf a i) ρ) :
    ∃ b, Constructible E wf a b ∧ ∀ z, E z b ↔
      level E wf a i z ∧ φ.Realize E (level E wf a i) (extend z ρ) :=
  Represented.define h.represented zf hi φ params

theorem power (h : Reflection E wf a) (zf : ZF E (UniverseClass U)) (x : U)
    (hx : Constructible E wf a x) : ∃ p, IsPower E (Constructible E wf a) x p :=
  (Represented.power_iff h.represented zf hx).mpr (h.bounded x hx)

/-- Reflect the given formula with two dummy variables so that the graph
reflection hypothesis applies even to a sentence. Relativize the reflected
formula to a set of the outer model and use just its first-order logic. -/
theorem logic (h : Reflection E wf a) (zf : ZF E (UniverseClass U)) :
    FormulaEM E (Constructible E wf a) := by
  intro n φ ρ params
  obtain ⟨k, hk⟩ := zf.hasOrdinal
  obtain ⟨i, hi, _, pi⟩ := common_level_of_mem E wf a zf zf.mem_em ρ params hk
  let f : Fin n → Fin (n+2) := fun l => l.succ.succ
  obtain ⟨j, hj, incl, eqn, _⟩ := h.reflect i hi (φ.rename f)
  obtain ⟨s, hs⟩ := h.represented j hj
  let M := level E wf a j
  have aj : M a := (level_iff E wf a j a).mpr (.inl (seed_contains E a))
  have pj : InClass M ρ := fun l => incl (pi l)
  let σ := extend a (extend a ρ)
  have transfer : φ.Realize E M ρ ↔ φ.Realize E (Constructible E wf a) ρ :=
    (φ.realize_rename E M f ρ σ (fun _ => rfl)).symm.trans
      ((eqn σ ((pj.extend aj).extend aj)).trans
        (φ.realize_rename E _ f ρ σ (fun _ => rfl)))
  have code : ∀ x, M x ↔ UniverseClass U x ∧ E x (extend s ρ newest) :=
    fun x => ⟨fun hx => ⟨trivial, (hs x).mpr hx⟩, fun hx => (hs x).mp hx.2⟩
  have equiv := (φ.realize_relativize newest Fin.succ ρ (extend s ρ)
    (fun _ => rfl) code).trans transfer
  exact (or_congr equiv (not_congr equiv)).mp (zf.logic _ _ (fun _ => trivial))

/-- Reflecting the existential gives *some* output in the stage.
Functionality in L(a) identifies it with any proposed output in L(a). -/
theorem replacement_of_mem (h : Reflection E wf a) (mem : ∀ x y, E x y ∨ ¬ E x y)
    (zf : ZF E (UniverseClass U)) :
    Replacement E (Constructible E wf a) := by
  intro n φ ρ params b hb functional
  obtain ⟨k, hk, bk⟩ := hb
  obtain ⟨i, hi, sub, pi⟩ := common_level_of_mem E wf a zf mem ρ params hk
  obtain ⟨j, hj, incl, graph, existsOut⟩ := h.reflect i hi φ
  let M := level E wf a j
  have tr := level_transitive E wf a hj.1
  have toL : Included M (Constructible E wf a) := fun _ hz => ⟨j, hj, hz⟩
  have bj := incl (sub bk)
  have pj : InClass M ρ := fun l => incl (pi l)
  -- A graph assignment (y,x,ρ) is read inside the context (x,y,b,ρ).
  let f : Fin (n+2) → Fin (n+3) :=
    extend newest.succ (extend newest (fun l => l.succ.succ.succ))
  let ψ : Formula (n+2) := .bex newest.succ (φ.rename f)
  have transfer {x y : U} (mx : M x) (my : M y) :
      (φ.rename f).Realize E M (extend x (extend y (extend b ρ))) ↔
        φ.Realize E (Constructible E wf a) (extend y (extend x ρ)) := by
    refine (φ.realize_rename E M f (extend y (extend x ρ)) _ ?_).trans
      (graph _ ((pj.extend mx).extend my))
    rintro ⟨_ | _ | l, _⟩ <;> rfl
  obtain ⟨c, hc, spec⟩ := h.define zf hj ψ (pj.extend bj)
  refine ⟨c, hc, fun y hy => (spec y).trans ?_⟩
  constructor
  · rintro ⟨my, x, mx, xb, g⟩
    exact ⟨x, toL mx, xb, (transfer mx my).mp g⟩
  · rintro ⟨x, hx, xb, g⟩
    have mx := tr xb bj
    obtain ⟨z, mz, gz⟩ := (existsOut _ (pj.extend mx)).mpr ⟨y, hy, g⟩
    have eq : z = y := (functional x hx xb).unique
      ⟨toL mz, (graph _ ((pj.extend mx).extend mz)).mp gz⟩ ⟨hy, g⟩
    have my : M y := eq ▸ mz
    exact ⟨my, x, mx, xb, (transfer mx my).mpr g⟩

/-- No external excluded middle or choice operation is needed. -/
theorem innerModel (h : Reflection E wf a) (zf : ZF E (UniverseClass U)) :
    InnerModel E (Constructible E wf a) := by
  refine innerModel_of_logic E wf a zf (h.logic zf) ?_
    ⟨h.power zf, h.replacement_of_mem zf.mem_em zf⟩
  intro i hi
  obtain ⟨s, hs⟩ := h.represented i hi
  exact (or_congr (hs i) (not_congr (hs i))).mp (zf.mem_em i s)

theorem replacement (h : Reflection E wf a) (em : EM) (zf : ZF E (UniverseClass U)) :
    Replacement E (Constructible E wf a) :=
  h.replacement_of_mem (fun _ _ => em _) zf

theorem remainder (h : Reflection E wf a) (em : EM) (zf : ZF E (UniverseClass U)) :
    Remainder E wf a :=
  ⟨h.power zf, h.replacement em zf⟩

end Reflection
end Tsumugi.SetTheory.Constructible
