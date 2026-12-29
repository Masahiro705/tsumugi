import Tsumugi.SetTheory.Constructible
import Tsumugi.SetTheory.ZF

/-!
# ZF obligations for L(a)

Transitivity handles Extensionality and Foundation. The stage equations
give Pairing and Union, and the presence of every ordinal gives Infinity.
Bounded Separation follows from ambient Separation and absoluteness.
For arbitrary formulas we derive Separation from internal Replacement.
Only Replacement and Power Set remain as explicit hypotheses.
-/

namespace Tsumugi.SetTheory

universe u
variable {U : Type u} {E : MembershipRel U}

/-- Restrict an arbitrary inductive set `b` to the ordinals in it whose
members also lie in `b`. The result is an inductive ordinal. -/
theorem ZF.inductiveOrdinal (zf : ZF E (UniverseClass U)) :
    ∃ i, IsOrdinal E i ∧ InductiveSet E (UniverseClass U) i := by
  obtain ⟨b, _, ⟨o, _, hob, ho⟩, closed⟩ := zf.infinity
  let φ : Formula 2 := .conj Constructible.ordinalFormula (.ball newest (.mem newest newest.succ.succ))
  let ρ : Fin 1 → U := fun _ => b
  obtain ⟨i, _, hi⟩ := zf.separation φ ρ (fun _ => trivial) b trivial
  have spec (x : U) : E x i ↔ E x b ∧ IsOrdinal E x ∧ Subset E x b := by
    refine (hi x trivial).trans (and_congr Iff.rfl ?_)
    refine and_congr (Constructible.realize_ordinal E (transitive_universe E) trivial ρ) ?_
    exact ⟨fun h z hz => h z trivial hz, fun h _ _ hz => h hz⟩
  refine ⟨i, ⟨?_, ?_⟩, ⟨o, trivial, ?_, ho⟩, ?_⟩
  · intro x y hxy hy
    obtain ⟨_, ord, sub⟩ := (spec y).mp hy
    exact (spec x).mpr ⟨sub hxy, ord.mem hxy, fun _ h => sub (ord.1 h hxy)⟩
  · intro x hx
    exact ((spec x).mp hx).2.1.1
  · apply (spec o).mpr
    exact ⟨hob, ⟨fun _ _ _ h => False.elim (ho _ trivial h),
      fun _ h => False.elim (ho _ trivial h)⟩, fun _ h => False.elim (ho _ trivial h)⟩
  · intro x _ hx
    obtain ⟨hxb, ord, sub⟩ := (spec x).mp hx
    obtain ⟨s, _, hsb, hs⟩ := closed x trivial hxb
    refine ⟨s, trivial, (spec s).mpr ⟨hsb, ⟨?_, ?_⟩, ?_⟩, hs⟩
    · intro z y hzy hy
      apply (hs z trivial).mpr
      left
      rcases (hs y trivial).mp hy with h | rfl
      · exact ord.1 hzy h
      · exact hzy
    · intro y hy
      rcases (hs y trivial).mp hy with h | rfl
      · exact ord.2 h
      · exact ord.1
    · intro y hy
      rcases (hs y trivial).mp hy with h | rfl
      · exact sub h
      · exact hxb

/-- Excluded middle restricted to first-order statements with internal parameters. -/
def FormulaEM (E : MembershipRel U) (M : Class U) : Prop :=
  ∀ {n : Nat} (φ : Formula n) (ρ : Fin n → U), InClass M ρ →
    φ.Realize E M ρ ∨ ¬ φ.Realize E M ρ

/-- Atomic membership is covered by the ambient model's own logic. -/
theorem ZF.mem_em (zf : ZF E (UniverseClass U)) (x y : U) : E x y ∨ ¬ E x y :=
  zf.logic (.mem newest newest.succ : Formula 2) (extend x (fun _ => y)) (fun _ => trivial)

/-- For a nonempty comprehension, map each rejected element to one
accepted element. The image under this definable map is the desired set.
The argument works with the guarded quantifiers of any domain. -/
theorem Replacement.separation_of_logic {M : Class U} (rep : Replacement E M)
    (logic : FormulaEM E M)
    (empty : ∃ o, M o ∧ ∀ z, M z → ¬ E z o) : Separation E M := by
  intro n φ ρ hρ a ha
  let P (x : U) := φ.Realize E M (extend x ρ)
  have testEx : (∃ c, M c ∧ E c a ∧ P c) ∨ ¬ ∃ c, M c ∧ E c a ∧ P c := by
    let θ := Formula.bex newest φ.weaken
    have transfer : θ.Realize E M (extend a ρ) ↔ ∃ c, M c ∧ E c a ∧ P c :=
      exists_congr fun c => and_congr Iff.rfl
        (and_congr Iff.rfl (φ.realize_weaken E M c a ρ))
    exact (or_congr transfer (not_congr transfer)).mp (logic θ _ (hρ.extend ha))
  cases testEx with
  | inr none =>
    obtain ⟨o, ho, e⟩ := empty
    exact ⟨o, ho, fun z hz => ⟨fun h => False.elim (e z hz h),
      fun h => False.elim (none ⟨z, hz, h⟩)⟩⟩
  | inl some =>
    obtain ⟨c, hc, hca, good⟩ := some
    -- The graph context is (output, input, fallback, parameters).
    let test := φ.weaken.rename Fin.succ
    let ψ := Formula.disj (.conj test (.eq newest newest.succ))
      (.conj test.neg (.eq newest newest.succ.succ))
    let G (x y : U) := ψ.Realize E M (extend y (extend x (extend c ρ)))
    have spec (x y : U) : G x y ↔ (P x ∧ y = x) ∨ (¬ P x ∧ y = c) := by
      have h := (φ.weaken.realize_rename E M Fin.succ (extend x (extend c ρ))
        (extend y (extend x (extend c ρ))) (fun _ => rfl)).trans (φ.realize_weaken E M x c ρ)
      exact or_congr (and_congr h Iff.rfl) (and_congr (not_congr h) Iff.rfl)
    have single (x : U) (hx : M x) (_ : E x a) : HasUnique fun y => M y ∧ G x y := by
      have graph : ∃ t, M t ∧ ∀ y, G x y ↔ y = t := by
        cases logic φ _ (hρ.extend hx) with
        | inl h =>
          exact ⟨x, hx, fun y => (spec x y).trans
            ⟨fun g => g.elim And.right (fun k => False.elim (k.1 h)), fun e => .inl ⟨h, e⟩⟩⟩
        | inr h =>
          exact ⟨c, hc, fun y => (spec x y).trans
            ⟨fun g => g.elim (fun k => False.elim (h k.1)) And.right, fun e => .inr ⟨h, e⟩⟩⟩
      obtain ⟨t, ht, eqn⟩ := graph
      exact ⟨⟨t, ht, (eqn t).mpr rfl⟩,
        fun h g => ((eqn _).mp h.2).trans ((eqn _).mp g.2).symm⟩
    obtain ⟨b, hb, image⟩ := rep ψ (extend c ρ) (hρ.extend hc) a ha single
    refine ⟨b, hb, fun z hz => (image z hz).trans ?_⟩
    constructor
    · rintro ⟨x, _, hx, g⟩
      rcases (spec x z).mp g with ⟨h, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨hx, h⟩
      · exact ⟨hca, good⟩
    · rintro ⟨h, g⟩
      exact ⟨z, hz, h, (spec z z).mpr (.inl ⟨g, rfl⟩)⟩

theorem Replacement.separation {M : Class U} (rep : Replacement E M) (em : EM)
    (empty : ∃ o, M o ∧ ∀ z, M z → ¬ E z o) : Separation E M :=
  rep.separation_of_logic (fun _ _ _ => em _) empty

namespace Constructible

variable (E : MembershipRel U) (wf : _root_.WellFounded E) (a : U)

/-- Remaining obligations, all with the quantifiers of L(a). -/
structure Remainder : Prop where
  power : ∀ x, Constructible E wf a x → ∃ p, IsPower E (Constructible E wf a) x p
  replacement : Replacement E (Constructible E wf a)

theorem remainder_of_zf (h : ZF E (Constructible E wf a)) : Remainder E wf a :=
  ⟨h.power, h.replacement⟩

variable (em : EM) (zf : ZF E (UniverseClass U))

include zf in
theorem of_def {i x : U} (hi : IsOrdinal E i) (hx : Def E (level E wf a i) x) :
    Constructible E wf a x := by
  obtain ⟨j, hj, hij⟩ := zf.nextOrdinal i hi
  exact ⟨j, hj, (level_iff E wf a j x).mpr (.inr ⟨i, hij, hx⟩)⟩

include zf in
/-- A finite tuple of constructible parameters fits in a common stage,
which can be required to contain any previously given stage. -/
theorem common_level_of_mem (mem : ∀ x y, E x y ∨ ¬ E x y)
    {n : Nat} (ρ : Fin n → U) (hρ : InClass (Constructible E wf a) ρ)
    {i : U} (hi : IsOrdinal E i) :
    ∃ j, IsOrdinal E j ∧ Included (level E wf a i) (level E wf a j) ∧
      InClass (level E wf a j) ρ := by
  induction n with
  | zero => exact ⟨i, hi, fun _ h => h, fun k => Fin.elim0 k⟩
  | succ n ih =>
    obtain ⟨j, hj, sub, tail⟩ := ih (fun k => ρ k.succ) (fun k => hρ k.succ)
    obtain ⟨k, hk, head⟩ := hρ newest
    have join : ∃ l, IsOrdinal E l ∧ Included (level E wf a j) (level E wf a l) ∧
        level E wf a l (ρ newest) := by
      rcases compare_ordinals_of_mem E wf mem zf.ext_universe j k hj hk with h | rfl | h
      · exact ⟨k, hk, level_mono E wf a hk.1 h, head⟩
      · exact ⟨j, hj, fun _ hx => hx, head⟩
      · exact ⟨j, hj, fun _ hx => hx, level_mono E wf a hj.1 h head⟩
    obtain ⟨l, hl, sub', head'⟩ := join
    refine ⟨l, hl, fun _ h => sub' (sub h), ?_⟩
    rintro ⟨_ | m, hm⟩
    · exact head'
    · exact sub' (tail ⟨m, Nat.lt_of_succ_lt_succ hm⟩)

include em zf in
theorem common_level {n : Nat} (ρ : Fin n → U) (hρ : InClass (Constructible E wf a) ρ)
    {i : U} (hi : IsOrdinal E i) :
    ∃ j, IsOrdinal E j ∧ Included (level E wf a i) (level E wf a j) ∧
      InClass (level E wf a j) ρ :=
  common_level_of_mem E wf a zf (fun _ _ => em _) ρ hρ hi

include zf in
theorem pair_of_mem (mem : ∀ x y, E x y ∨ ¬ E x y) {x y : U} (hx : Constructible E wf a x) (hy : Constructible E wf a y) :
    ∃ p, Constructible E wf a p ∧ ∀ z, E z p ↔ z = x ∨ z = y := by
  obtain ⟨p, _, hp⟩ := zf.pair x trivial y trivial
  refine ⟨p, ?_, fun z => hp z trivial⟩
  obtain ⟨i, hi, hxi⟩ := hx
  obtain ⟨j, hj, sub, hyj⟩ :=
    common_level_of_mem E wf a zf mem (fun _ : Fin 1 => y) (fun _ => hy) hi
  have hxj := sub hxi
  refine of_def E wf a zf hj ⟨2, .disj (.eq newest newest.succ) (.eq newest newest.succ.succ),
    extend x (fun _ : Fin 1 => y), hyj.extend hxj, fun z => ?_⟩
  refine (hp z trivial).trans ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  rcases h with rfl | rfl
  · exact hxj
  · exact hyj newest

include em zf in
theorem pair {x y : U} (hx : Constructible E wf a x) (hy : Constructible E wf a y) :
    ∃ p, Constructible E wf a p ∧ ∀ z, E z p ↔ z = x ∨ z = y :=
  pair_of_mem E wf a zf (fun _ _ => em _) hx hy

include zf in
theorem union {x : U} (hx : Constructible E wf a x) :
    ∃ b, Constructible E wf a b ∧ ∀ z, E z b ↔ ∃ y, E y x ∧ E z y := by
  obtain ⟨b, _, hb⟩ := zf.union x trivial
  have spec (z : U) : E z b ↔ ∃ y, E y x ∧ E z y :=
    (hb z trivial).trans ⟨fun ⟨y, _, h, g⟩ => ⟨y, h, g⟩,
      fun ⟨y, h, g⟩ => ⟨y, trivial, h, g⟩⟩
  refine ⟨b, ?_, spec⟩
  obtain ⟨i, hi, hxi⟩ := hx
  have tr := level_transitive E wf a hi.1
  refine of_def E wf a zf hi ⟨1, .bex newest.succ (.mem newest.succ newest),
    fun _ => x, fun _ => hxi, fun z => ?_⟩
  refine (spec z).trans ?_
  constructor
  · rintro ⟨y, hy, hz⟩
    exact ⟨tr hz (tr hy hxi), y, tr hy hxi, hy, hz⟩
  · rintro ⟨_, y, _, hy, hz⟩
    exact ⟨y, hy, hz⟩

include zf in
/-- Bounded separation with a given stage containing the parameters.
This version requires no comparison of ordinals. -/
theorem separate_at {j : U} (hj : IsOrdinal E j) {n : Nat} (φ : Formula (n+1))
    (hb : φ.Bounded) {ρ : Fin n → U} (hjρ : InClass (level E wf a j) ρ)
    {x : U} (hxj : level E wf a j x) :
    ∃ b, Constructible E wf a b ∧ ∀ z,
      E z b ↔ E z x ∧ φ.Realize E (Constructible E wf a) (extend z ρ) := by
  have hx : Constructible E wf a x := ⟨j, hj, hxj⟩
  have hρ : InClass (Constructible E wf a) ρ := fun i => ⟨j, hj, hjρ i⟩
  obtain ⟨b, _, h⟩ := zf.separation φ ρ (fun _ => trivial) x trivial
  have tr := transitive E wf a
  have spec (z : U) : E z b ↔ E z x ∧ φ.Realize E (Constructible E wf a) (extend z ρ) := by
    refine (h z trivial).trans (and_congr_right fun hz => ?_)
    exact (φ.absolute hb tr (included_universe _) _ (hρ.extend (tr hz hx))).symm
  refine ⟨b, ?_, spec⟩
  have trj := level_transitive E wf a hj.1
  have incl : Included (level E wf a j) (Constructible E wf a) := fun _ hz => ⟨j, hj, hz⟩
  refine of_def E wf a zf hj ⟨n+1, .conj (.mem newest newest.succ) φ.weaken,
    extend x ρ, hjρ.extend hxj, fun z => ?_⟩
  refine (spec z).trans ?_
  have transfer (hz : level E wf a j z) :=
    (φ.realize_weaken E (level E wf a j) z x ρ).trans
      (φ.absolute hb trj incl _ (hjρ.extend hz))
  exact ⟨fun h => ⟨trj h.1 hxj, h.1, (transfer (trj h.1 hxj)).mpr h.2⟩,
    fun h => ⟨h.2.1, (transfer h.1).mp h.2.2⟩⟩

include em zf in
/-- Bounded Separation is available even before assuming Replacement.
Move the finite parameters into a common level, then transfer truth by Δ₀
absoluteness twice, once to the ambient universe and once to L(a). -/
theorem bounded_separation {n : Nat} (φ : Formula (n+1)) (hb : φ.Bounded)
    {ρ : Fin n → U} (hρ : InClass (Constructible E wf a) ρ)
    {x : U} (hx : Constructible E wf a x) :
    ∃ b, Constructible E wf a b ∧ ∀ z,
      E z b ↔ E z x ∧ φ.Realize E (Constructible E wf a) (extend z ρ) := by
  obtain ⟨i, hi, hxi⟩ := hx
  obtain ⟨j, hj, sub, hjρ⟩ := common_level E wf a em zf ρ hρ hi
  have hxj := sub hxi
  exact separate_at E wf a zf hj φ hb hjρ hxj

include zf in
/-- It suffices to decide formulas of the inner class and membership
of each ordinal in its own level. The latter gives ordinal inclusion. -/
theorem innerModel_of_logic (logic : FormulaEM E (Constructible E wf a))
    (diag : ∀ i, IsOrdinal E i → level E wf a i i ∨ ¬ level E wf a i i)
    (rest : Remainder E wf a) : InnerModel E (Constructible E wf a) := by
  have tr := transitive E wf a
  have ord : ∀ ⦃i⦄, IsOrdinal E i → Constructible E wf a i :=
    fun i hi => of_def E wf a zf hi
      (ordinal_def_of_mem E wf a zf.mem_em diag zf.ext_universe i hi)
  have empty : ∃ o, Constructible E wf a o ∧ ∀ z, Constructible E wf a z → ¬ E z o := by
    obtain ⟨o, _, ho⟩ := zf.empty
    have ho' : IsOrdinal E o :=
      ⟨fun _ _ _ h => False.elim (ho _ trivial h), fun _ h => False.elim (ho _ trivial h)⟩
    exact ⟨o, ord ho', fun x _ => ho x trivial⟩
  refine ⟨tr, ord, ⟨logic, ?_, empty, ?_, ?_, rest.power, ?_, ?_,
    Replacement.separation_of_logic rest.replacement logic empty, rest.replacement⟩⟩
  · intro x hx y hy h
    exact zf.ext_universe x y fun z =>
      ⟨fun hz => (h z (tr hz hx)).mp hz, fun hz => (h z (tr hz hy)).mpr hz⟩
  · intro x hx y hy
    obtain ⟨p, hp, h⟩ := pair_of_mem E wf a zf zf.mem_em hx hy
    exact ⟨p, hp, fun z _ => h z⟩
  · intro x hx
    obtain ⟨b, hb, h⟩ := union E wf a zf hx
    exact ⟨b, hb, fun z _ => (h z).trans
      ⟨fun ⟨y, hy, hz⟩ => ⟨y, tr hy hx, hy, hz⟩, fun ⟨y, _, hy, hz⟩ => ⟨y, hy, hz⟩⟩⟩
  · obtain ⟨i, hi, ⟨o, _, ho, h⟩, closed⟩ := zf.inductiveOrdinal
    have hL := ord hi
    refine ⟨i, hL, ⟨o, tr ho hL, ho, fun z _ => h z trivial⟩, ?_⟩
    intro x _ hx
    obtain ⟨y, _, hy, succ⟩ := closed x trivial hx
    exact ⟨y, tr hy hL, hy, fun z _ => succ z trivial⟩
  · rintro x hx ⟨y, _, hy⟩
    obtain ⟨z, _, hz, h⟩ := zf.foundation x trivial ⟨y, trivial, hy⟩
    exact ⟨z, tr hz hx, hz, fun w _ => h w trivial⟩

include em zf in
/-- Assemble the inner model with just the two remaining obligations. -/
theorem innerModel (rest : Remainder E wf a) : InnerModel E (Constructible E wf a) :=
  innerModel_of_logic E wf a zf (fun _ _ _ => em _) (fun _ _ => em _) rest

end Constructible
end Tsumugi.SetTheory
