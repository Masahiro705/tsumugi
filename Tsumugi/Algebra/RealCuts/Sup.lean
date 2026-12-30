import Tsumugi.Algebra.RealCuts.Order

/-!
# Least upper bounds

The union of a nonempty bounded family is a cut. The witnesses for
nonemptiness and boundedness stay in Prop. They are never selected as data.
The empty and unbounded families have no assigned supremum.
-/

namespace Tsumugi.RealCut

universe u

def UpperBound (S : RealCut → Prop) (u : RealCut) : Prop :=
  ∀ x, S x → x ≤ u

def IsLUB (S : RealCut → Prop) (u : RealCut) : Prop :=
  UpperBound S u ∧ ∀ v, UpperBound S v → u ≤ v

def sup (S : RealCut → Prop) (hne : ∃ x, S x) (hb : ∃ u, UpperBound S u) : RealCut where
  lower p := ∃ x, S x ∧ p ∈ x
  inhabited := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨p, hp⟩ := x.inhabited
    exact ⟨p, x, hx, hp⟩
  proper := by
    obtain ⟨u, hu⟩ := hb
    obtain ⟨p, hp⟩ := u.proper
    exact ⟨p, fun ⟨x,hx,h⟩ => hp (hu x hx h)⟩
  downward := by
    rintro _ _ lt ⟨x,hx,h⟩
    exact ⟨x, hx, x.downward lt h⟩
  rounded := by
    rintro _ ⟨x,hx,h⟩
    obtain ⟨q,hq,lt⟩ := x.rounded h
    exact ⟨q, ⟨x,hx,hq⟩, lt⟩

theorem mem_sup {S : RealCut → Prop} {hne : ∃ x, S x} {hb : ∃ u, UpperBound S u}
    {q : Rational} : q ∈ sup S hne hb ↔ ∃ x, S x ∧ q ∈ x := Iff.rfl

theorem isLUB_sup (S : RealCut → Prop) (hne : ∃ x, S x) (hb : ∃ u, UpperBound S u) :
    IsLUB S (sup S hne hb) := by
  constructor
  · exact fun x hx _ hp => ⟨x,hx,hp⟩
  · rintro _ h _ ⟨x,hx,hp⟩
    exact h x hx hp

theorem IsLUB.unique {S : RealCut → Prop} {x y : RealCut} (h : IsLUB S x) (k : IsLUB S y) :
    x = y := le_antisymm (h.2 y k.1) (k.2 x h.1)

theorem hasUnique_lub (S : RealCut → Prop) (hne : ∃ x, S x) (hb : ∃ u, UpperBound S u) :
    HasUnique (IsLUB S) :=
  ⟨⟨_, isLUB_sup S hne hb⟩, fun a b => a.unique b⟩

def supremum : PartialMap (RealCut → Prop) RealCut where
  Defined S := (∃ x, S x) ∧ ∃ u, UpperBound S u
  eval S h := sup S h.1 h.2

theorem supremum_graph {S : RealCut → Prop} {x : RealCut} :
    supremum.Graph S x ↔ (∃ z, S z) ∧ IsLUB S x := by
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨h.1, isLUB_sup S h.1 h.2⟩
  · rintro ⟨hne,h⟩
    exact ⟨⟨hne, x, h.1⟩, (isLUB_sup S hne ⟨x,h.1⟩).unique h⟩

theorem no_empty_lub (x : RealCut) : ¬ IsLUB (fun _ => False) x := by
  intro h
  obtain ⟨y, p, hn, hp⟩ := exists_lt x
  exact hn (h.2 y (fun _ e => False.elim e) hp)

theorem no_universal_upper_bound (u : RealCut) : ¬ UpperBound (fun _ => True) u := by
  intro h
  obtain ⟨n,p,hn,hp⟩ := exists_int_gt u
  exact hn (h (ofRat (Rational.ofInt n)) trivial hp)

/-- Every cut is the supremum of its strict rational lower bounds. -/
theorem isLUB_rationals (x : RealCut) :
    IsLUB (fun y => ∃ p : Rational, p ∈ x ∧ y = ofRat p) x := by
  constructor
  · rintro _ ⟨_,hp,rfl⟩
    exact le_of_lt (ofRat_lt_iff_mem.mpr hp)
  · intro y hy p hp
    obtain ⟨q,hq,hlt⟩ := x.rounded hp
    exact hy (ofRat q) ⟨q,hq,rfl⟩ hlt

/-- Family form with arbitrary index universe. No enumeration is required. -/
theorem family_lub {ι : Sort u} (f : ι → RealCut) (hne : Nonempty ι)
    (hb : ∃ y, ∀ i, f i ≤ y) :
    ∃ x, (∀ i, f i ≤ x) ∧ ∀ y, (∀ i, f i ≤ y) → x ≤ y := by
  let S : RealCut → Prop := fun t => ∃ i, f i = t
  have b {y : RealCut} (h : ∀ i, f i ≤ y) : UpperBound S y := by
    rintro _ ⟨i,rfl⟩
    exact h i
  obtain ⟨i⟩ := hne
  obtain ⟨v,hv⟩ := hb
  have h := isLUB_sup S ⟨_, i, rfl⟩ ⟨v, b hv⟩
  exact ⟨_, fun j => h.1 _ ⟨j,rfl⟩, fun y k => h.2 y (b k)⟩

def LowerBound (S : RealCut → Prop) (l : RealCut) : Prop :=
  ∀ x, S x → l ≤ x

def IsGLB (S : RealCut → Prop) (l : RealCut) : Prop :=
  LowerBound S l ∧ ∀ v, LowerBound S v → v ≤ l

private theorem boundedBelow (S : RealCut → Prop) (hne : ∃ x, S x) :
    ∃ x, UpperBound (LowerBound S) x := by
  obtain ⟨x,hx⟩ := hne
  exact ⟨x, fun _ h => h x hx⟩

/-- The raw intersection of open rays can contain its endpoint. Taking the
supremum of lower bounds yields the correct open cut. -/
def inf (S : RealCut → Prop) (hne : ∃ x, S x) (hb : ∃ l, LowerBound S l) : RealCut :=
  sup (LowerBound S) hb (boundedBelow S hne)

theorem isGLB_inf (S : RealCut → Prop) (hne : ∃ x, S x) (hb : ∃ l, LowerBound S l) :
    IsGLB S (inf S hne hb) := by
  have k := isLUB_sup (LowerBound S) hb (boundedBelow S hne)
  exact ⟨fun x hx => k.2 x (fun _ h => h x hx), k.1⟩

theorem mem_inf {S : RealCut → Prop} {hne : ∃ x, S x} {hb : ∃ l, LowerBound S l}
    {p : Rational} :
    p ∈ inf S hne hb ↔ ∃ q : Rational, p < q ∧ ∀ x, S x → q ∈ x := by
  constructor
  · intro hp
    obtain ⟨q,hq,lt⟩ := (inf S hne hb).rounded hp
    exact ⟨q, lt, fun x hx => (isGLB_inf S hne hb).1 x hx hq⟩
  · rintro ⟨q,lt,h⟩
    exact (isGLB_inf S hne hb).2 (ofRat q)
      (fun x hx => le_of_lt (ofRat_lt_iff_mem.mpr (h x hx))) lt

end Tsumugi.RealCut
