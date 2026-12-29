import Tsumugi.SetTheory.Reflection
import Tsumugi.SetTheory.RealCoding

/-!
# From first-order definitions of the levels to bounds

A formula in the outer structure, uniform in the ordinal and the object,
allows two uses of outer Replacement. The first collects the preceding
levels. The second collects the least stages of constructible subsets.
No simultaneous choice of witnesses and no unrestricted separation on
Lean predicates is used. Producing the formula remains a separate obligation.
-/

namespace Tsumugi.SetTheory
universe u
variable {U : Type u} {E : MembershipRel U} {wf : _root_.WellFounded E} {a : U}

private theorem unionTwo (zf : ZF E (UniverseClass U)) (x y : U) :
    ∃ b, ∀ z, E z b ↔ E z x ∨ E z y := by
  obtain ⟨p, _, pair⟩ := zf.pair x trivial y trivial
  obtain ⟨b, _, un⟩ := zf.union p trivial
  refine ⟨b, fun z => (un z trivial).trans ?_⟩
  constructor
  · rintro ⟨s, _, hs, hz⟩
    rcases (pair s trivial).mp hs with rfl | rfl
    · exact .inl hz
    · exact .inr hz
  · rintro (hz | hz)
    · exact ⟨x, trivial, (pair x trivial).mpr (.inl rfl), hz⟩
    · exact ⟨y, trivial, (pair y trivial).mpr (.inr rfl), hz⟩

/-- The transitive seed for the chosen coding of Baire space is bounded
by the union of the singleton of the space, the space and ω. -/
theorem BaireCode.seed_bound (c : BaireCode E) (zf : ZF E (UniverseClass U)) :
    ∃ b, ∀ z, Constructible.seed E c.space z → E z b := by
  obtain ⟨p, _, pair⟩ := zf.pair c.space trivial c.space trivial
  obtain ⟨q, hq⟩ := unionTwo zf c.space c.omega
  obtain ⟨b, hb⟩ := unionTwo zf p q
  have tr : Transitive E (fun z => E z b) := by
    intro x y hxy hy
    apply (hb x).mpr
    right
    apply (hq x).mpr
    rcases (hb y).mp hy with hp | h
    · rcases (pair y trivial).mp hp with rfl | rfl <;> exact .inl hxy
    · right
      rcases (hq y).mp h with hr | hn
      · obtain ⟨r, rfl⟩ := (c.mem_space _).mp hr
        obtain ⟨k, _, hk⟩ := (c.mem_real _ r).mp hxy
        exact (c.mem_omega _).mpr ⟨k, hk⟩
      · exact c.omega_ordinal.1 hxy hn
  have hs := (hb c.space).mpr (.inl ((pair _ trivial).mpr (.inl rfl)))
  exact ⟨b, fun _ hz => hz _ tr hs⟩

namespace Constructible

/-- One first-order formula in V defines the binary relation
“i is an ordinal and x belongs to level i”, with finitely many parameters.
Both i and x vary while the formula and its parameters stay fixed. -/
def LevelDefinition (E : MembershipRel U) (wf : _root_.WellFounded E) (a : U) : Prop :=
  ∃ (n : Nat) (φ : Formula (n+2)) (ρ : Fin n → U), ∀ i x,
    φ.Realize E (UniverseClass U) (extend i (extend x ρ)) ↔
      IsOrdinal E i ∧ level E wf a i x

/-- Replacement collects the previous stages as a set. Each new definable
subset is bounded by the union of those stages, so its power set together
with a bound for the seed suffices to apply first-order Separation. -/
theorem LevelDefinition.represented (h : LevelDefinition E wf a)
    (zf : ZF E (UniverseClass U)) (seedBound : ∃ b, ∀ z, seed E a z → E z b) :
    Represented E wf a := by
  obtain ⟨n, φ, ρ, spec⟩ := h
  obtain ⟨b, bound⟩ := seedBound
  let V := UniverseClass U
  -- Use (x,s,j,ρ) to test x ∈ s ↔ x ∈ level j.
  let f : Fin (n+2) → Fin (n+3) :=
    extend newest.succ.succ (extend newest (fun l => l.succ.succ.succ))
  let mem : Formula (n+3) := .mem newest newest.succ
  let graph := Formula.all (.conj (.imp mem (φ.rename f)) (.imp (φ.rename f) mem))
  have describe (j s : U) (hj : IsOrdinal E j) :
      graph.Realize E V (extend s (extend j ρ)) ↔ ∀ x, E x s ↔ level E wf a j x := by
    have read (x : U) :
        (φ.rename f).Realize E V (extend x (extend s (extend j ρ))) ↔ level E wf a j x := by
      refine (φ.realize_rename E V f (extend j (extend x ρ)) _ ?_).trans
        ((spec j x).trans ⟨And.right, fun g => ⟨hj, g⟩⟩)
      rintro ⟨_ | _ | k, _⟩ <;> rfl
    exact ⟨fun g x => ⟨fun hx => (read x).mp ((g x trivial).1 hx),
      fun hx => (g x trivial).2 ((read x).mpr hx)⟩,
      fun g x _ => ⟨fun hx => (read x).mpr ((g x).mp hx),
        fun hx => (g x).mpr ((read x).mp hx)⟩⟩
  intro i hi
  induction i using Tsumugi.WellFounded.inductionProp wf with
  | step i ih =>
    have functional (j : U) (_ : V j) (hj : E j i) :
        HasUnique fun s => V s ∧ graph.Realize E V (extend s (extend j ρ)) := by
      obtain ⟨s, hs⟩ := ih j hj (hi.mem hj)
      refine ⟨⟨s, trivial, (describe j s (hi.mem hj)).mpr hs⟩, ?_⟩
      intro t u ht hu
      exact zf.ext_universe t u fun x =>
        ((describe j t (hi.mem hj)).mp ht.2 x).trans
          ((describe j u (hi.mem hj)).mp hu.2 x).symm
    obtain ⟨family, _, fam⟩ := zf.replacement graph ρ (fun _ => trivial) i trivial functional
    obtain ⟨s, _, un⟩ := zf.union family trivial
    obtain ⟨p, hp⟩ := zf.power s trivial
    obtain ⟨t, ht⟩ := unionTwo zf b p
    have cover (x : U) (hx : level E wf a i x) : E x t := by
      apply (ht x).mpr
      rcases (level_iff E wf a i x).mp hx with hs | ⟨j, hj, d⟩
      · exact .inl (bound x hs)
      right
      apply (hp.2 x trivial).mpr
      intro y _ hy
      obtain ⟨r, hr⟩ := ih j hj (hi.mem hj)
      have rf := (fam r trivial).mpr ⟨j, trivial, hj, (describe j r (hi.mem hj)).mpr hr⟩
      exact (un y trivial).mpr ⟨r, trivial, rf, (hr y).mpr (mem_of_def E hy d)⟩
    let swap : Fin (n+2) → Fin (n+2) :=
      extend newest.succ (extend newest (fun l => l.succ.succ))
    obtain ⟨r, _, hr⟩ := zf.separation (φ.rename swap) (extend i ρ) (fun _ => trivial) t trivial
    refine ⟨r, fun x => (hr x trivial).trans ?_⟩
    have read := (φ.realize_rename E V swap (extend i (extend x ρ)) (extend x (extend i ρ))
      (by rintro ⟨_ | _ | k, _⟩ <;> rfl)).trans (spec i x)
    exact ⟨fun g => ((read.mp g.2).2), fun g => ⟨cover x g, read.mpr ⟨hi, g⟩⟩⟩

/-- Separate the constructible members of the outer power set, then map
each to its least stage by Replacement. Their union bounds all of them.
The outer model's logic suffices for the minimality argument. -/
theorem LevelDefinition.bounded (h : LevelDefinition E wf a)
    (zf : ZF E (UniverseClass U)) {x : U} (hx : Constructible E wf a x) :
    SubsetsBounded E wf a x := by
  obtain ⟨n, φ, ρ, spec⟩ := h
  let V := UniverseClass U
  let occurs (i y : U) := φ.Realize E V (extend i (extend y ρ))
  let earlier := Formula.bex newest φ.weaken
  have earlier_iff (i y : U) :
      earlier.Realize E V (extend i (extend y ρ)) ↔ ∃ j, E j i ∧ occurs j y := by
    have changeVar (j : U) := φ.realize_weaken E V j i (extend y ρ)
    exact ⟨fun ⟨j, _, hj, hjy⟩ => ⟨j, hj, (changeVar j).mp hjy⟩,
      fun ⟨j, hj, hjy⟩ => ⟨j, trivial, hj, (changeVar j).mpr hjy⟩⟩
  let least := Formula.conj φ earlier.neg
  have least_ex (y i : U) (hi : occurs i y) :
      ∃ j, least.Realize E V (extend j (extend y ρ)) := by
    induction i using Tsumugi.WellFounded.inductionProp wf with
    | step i ih =>
      cases zf.logic earlier (extend i (extend y ρ)) (fun _ => trivial) with
      | inl e =>
        obtain ⟨j, hj, hjy⟩ := (earlier_iff i y).mp e
        exact ih j hj hjy
      | inr e => exact ⟨i, hi, e⟩
  obtain ⟨p, hp⟩ := zf.power x trivial
  obtain ⟨d, _, hd⟩ := zf.separation (.ex φ) ρ (fun _ => trivial) p trivial
  have domain (y : U) : E y d ↔ Constructible E wf a y ∧ Subset E y x := by
    refine (hd y trivial).trans ?_
    constructor
    · rintro ⟨hy, i, _, g⟩
      exact ⟨⟨i, (spec i y).mp g⟩, ((hp.mem_iff (transitive_universe E) y).mp hy).2⟩
    · rintro ⟨⟨i, hi, g⟩, sub⟩
      exact ⟨(hp.mem_iff (transitive_universe E) y).mpr ⟨trivial, sub⟩, i, trivial,
        (spec i y).mpr ⟨hi, g⟩⟩
  have functional (y : U) (_ : V y) (hy : E y d) :
      HasUnique fun i => V i ∧ least.Realize E V (extend i (extend y ρ)) := by
    obtain ⟨i, hi, g⟩ := ((domain y).mp hy).1
    obtain ⟨j, hj⟩ := least_ex y i ((spec i y).mpr ⟨hi, g⟩)
    refine ⟨⟨j, trivial, hj⟩, ?_⟩
    rintro k l ⟨_, hk, nk⟩ ⟨_, hl, nl⟩
    rcases compare_ordinals_of_mem E wf zf.mem_em zf.ext_universe k l
        ((spec k y).mp hk).1 ((spec l y).mp hl).1 with e | e | e
    · exact False.elim (nl ((earlier_iff l y).mpr ⟨k, e, hk⟩))
    · exact e
    · exact False.elim (nk ((earlier_iff k y).mpr ⟨l, e, hl⟩))
  obtain ⟨r, _, image⟩ := zf.replacement least ρ (fun _ => trivial) d trivial functional
  obtain ⟨b, _, un⟩ := zf.union r trivial
  have ord {i : U} (hi : E i r) : IsOrdinal E i := by
    obtain ⟨y, _, _, g, _⟩ := (image i trivial).mp hi
    exact ((spec i y).mp g).1
  have ob : IsOrdinal E b := by
    constructor
    · intro k j hkj hj
      obtain ⟨i, _, hi, hji⟩ := (un j trivial).mp hj
      exact (un k trivial).mpr ⟨i, trivial, hi, (ord hi).1 hkj hji⟩
    · intro j hj
      obtain ⟨i, _, hi, hji⟩ := (un j trivial).mp hj
      exact (ord hi).2 hji
  have total (y : U) (hy : Constructible E wf a y) (sub : Subset E y x) :
      level E wf a b y := by
    have hy' := (domain y).mpr ⟨hy, sub⟩
    obtain ⟨i, _, g, no⟩ := (functional y trivial hy').exists_witness
    have hi := (image i trivial).mpr ⟨y, trivial, hy', g, no⟩
    apply (level_iff E wf a b y).mpr
    rcases (level_iff E wf a i y).mp ((spec i y).mp g).2 with s | ⟨j, hj, t⟩
    · exact .inl s
    · exact .inr ⟨j, (un j trivial).mpr ⟨i, trivial, hi, hj⟩, t⟩
  exact ⟨b, ob, total x hx (fun _ g => g), total⟩

/-- The only reflection input concerns graph formulas and existence of
outputs. Neither representation nor the power-set bound is a field here. -/
def GraphReflection (E : MembershipRel U) (wf : _root_.WellFounded E) (a : U) : Prop :=
  ∀ i, IsOrdinal E i → ∀ {n : Nat} (φ : Formula (n+2)),
    ∃ j, IsOrdinal E j ∧ Included (level E wf a i) (level E wf a j) ∧
      Reflects E (level E wf a j) (Constructible E wf a) φ ∧
      Reflects E (level E wf a j) (Constructible E wf a) (.ex φ)

theorem LevelDefinition.reflection (h : LevelDefinition E wf a)
    (zf : ZF E (UniverseClass U)) (seedBound : ∃ b, ∀ z, seed E a z → E z b)
    (reflect : GraphReflection E wf a) : Reflection E wf a :=
  ⟨h.represented zf seedBound, fun _ hx => h.bounded zf hx, reflect⟩

end Constructible
end Tsumugi.SetTheory
