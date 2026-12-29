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

namespace Reflection

variable {E : MembershipRel U} {wf : _root_.WellFounded E} {a : U}

/-- The ambient model supplies the object. Its definition over the stage
places that object in L(a). -/
theorem define (h : Reflection E wf a) (zf : ZF E (UniverseClass U))
    {i : U} (hi : IsOrdinal E i) {n : Nat} (φ : Formula (n+1)) {ρ : Fin n → U}
    (params : InClass (level E wf a i) ρ) :
    ∃ b, Constructible E wf a b ∧ ∀ z, E z b ↔
      level E wf a i z ∧ φ.Realize E (level E wf a i) (extend z ρ) := by
  obtain ⟨s, hs⟩ := h.represented i hi
  have hp : InClass (fun z => E z s) ρ := fun k => (hs _).mpr (params k)
  obtain ⟨b, _, d, spec⟩ := zf.definableSubset (transitive_universe E) trivial φ hp
  refine ⟨b, of_def E wf a zf hi ((def_congr E hs b).mp d), fun z => (spec z).trans ?_⟩
  have same (hz : E z s) := φ.realize_congr E hs (hp.extend hz)
  exact ⟨fun hz => ⟨(hs z).mp hz.1, (same hz.1).mp hz.2⟩, fun hz =>
    let m := (hs z).mpr hz.1
    ⟨m, (same m).mpr hz.2⟩⟩

theorem power (h : Reflection E wf a) (zf : ZF E (UniverseClass U)) (x : U)
    (hx : Constructible E wf a x) : ∃ p, IsPower E (Constructible E wf a) x p := by
  obtain ⟨i, hi, xi, bound⟩ := h.bounded x hx
  have tr := level_transitive E wf a hi.1
  let φ : Formula 2 := .ball newest (.mem newest newest.succ.succ)
  obtain ⟨p, hp, spec⟩ := h.define zf hi φ (ρ := fun _ => x) (fun _ => xi)
  refine ⟨p, hp, fun y hy => (spec y).trans (Iff.trans ?_ (subsetIn_iff (transitive E wf a) hy).symm)⟩
  exact ⟨fun g _ hz => g.2 _ (tr hz g.1) hz,
    fun sub => ⟨bound y hy sub, fun _ _ hz => sub hz⟩⟩

/-- Reflecting the existential gives *some* output in the stage.
Functionality in L(a) identifies it with any proposed output in L(a). -/
theorem replacement (h : Reflection E wf a) (em : EM) (zf : ZF E (UniverseClass U)) :
    Replacement E (Constructible E wf a) := by
  intro n φ ρ params b hb functional
  obtain ⟨k, hk, bk⟩ := hb
  obtain ⟨i, hi, sub, pi⟩ := common_level E wf a em zf ρ params hk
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

theorem remainder (h : Reflection E wf a) (em : EM) (zf : ZF E (UniverseClass U)) :
    Remainder E wf a :=
  ⟨h.power zf, h.replacement em zf⟩

end Reflection
end Tsumugi.SetTheory.Constructible
