import Tsumugi.SetTheory.Foundation

/-!
# Constructive first-order set theories

All quantified objects, including auxiliary witnesses, belong to M. Relations
are coded by first-order formulas. Neither theory requires accessibility of
the ambient relation, minimal elements, or a decision procedure.
-/

namespace Tsumugi.SetTheory

universe u
variable {U : Type u} (E : MembershipRel U) (M : Class U)

/-- Totality on a with a set b of possible outputs. -/
def Covers (a b : U) (R : U → U → Prop) : Prop :=
  ∀ x, M x → E x a → ∃ y, M y ∧ E y b ∧ R x y

/-- In addition, every member of b must serve some input. -/
def Collects (a b : U) (R : U → U → Prop) : Prop :=
  Covers E M a b R ∧ ∀ y, M y → E y b → ∃ x, M x ∧ E x a ∧ R x y

def Collection : Prop :=
  ∀ {n : Nat} (φ : Formula (n+2)) (ρ : Fin n → U), InClass M ρ →
    ∀ a, M a →
      (∀ x, M x → E x a → ∃ y, M y ∧ φ.Realize E M (extend y (extend x ρ))) →
      ∃ b, M b ∧ Covers E M a b (fun x y => φ.Realize E M (extend y (extend x ρ)))

def StrongCollection : Prop :=
  ∀ {n : Nat} (φ : Formula (n+2)) (ρ : Fin n → U), InClass M ρ →
    ∀ a, M a →
      (∀ x, M x → E x a → ∃ y, M y ∧ φ.Realize E M (extend y (extend x ρ))) →
      ∃ b, M b ∧ Collects E M a b (fun x y => φ.Realize E M (extend y (extend x ρ)))

/-- The family c must work uniformly for all internal parameters u.
The graph sees (y,x,u,ρ). The explicit bound on d is obtained in the
usual schema by conjoining membership in b to the graph. -/
def SubsetCollection : Prop :=
  ∀ {n : Nat} (φ : Formula (n+3)) (ρ : Fin n → U), InClass M ρ →
    ∀ a, M a → ∀ b, M b → ∃ c, M c ∧ ∀ u, M u →
      let R := fun x y => φ.Realize E M (extend y (extend x (extend u ρ)))
      Covers E M a b R → ∃ d, M d ∧ E d c ∧ SubsetIn E M d b ∧ Collects E M a d R

/-- Strong Infinity, using the least internal inductive set. -/
def StrongInfinity : Prop :=
  ∃ a, M a ∧ InductiveSet E M a ∧ ∀ b, M b → InductiveSet E M b → SubsetIn E M a b

structure ConstructiveBase : Prop where
  ext : ∀ x, M x → ∀ y, M y → (∀ z, M z → (E z x ↔ E z y)) → x = y
  pair : Pairing E M
  union : ∀ a, M a → ∃ b, M b ∧ ∀ x, M x → (E x b ↔ ∃ y, M y ∧ E y a ∧ E x y)
  infinity : StrongInfinity E M
  induction : SetInduction E M

structure IZF : Prop extends ConstructiveBase E M where
  separation : Separation E M
  power : ∀ a, M a → ∃ p, IsPower E M a p
  collection : Collection E M

structure CZF : Prop extends ConstructiveBase E M where
  separation : BoundedSeparation E M
  collection : StrongCollection E M
  subsetCollection : SubsetCollection E M

variable {E M}

theorem ConstructiveBase.empty (base : ConstructiveBase E M) : EmptySetExists E M := by
  obtain ⟨_, _, ⟨⟨o, ho, _, empty⟩, _⟩, _⟩ := base.infinity
  exact ⟨o, ho, empty⟩

theorem StrongCollection.collection (h : StrongCollection E M) : Collection E M := by
  intro n φ ρ env a ha total
  obtain ⟨b, hb, cover, _⟩ := h φ ρ env a ha total
  exact ⟨b, hb, cover⟩

/-- Cut away the superfluous outputs by a formula of the object language. -/
theorem Separation.restrictCover (sep : Separation E M)
    {n : Nat} (φ : Formula (n+2)) {ρ : Fin n → U} (env : InClass M ρ)
    {a b : U} (ha : M a) (hb : M b)
    (covered : Covers E M a b (fun x y => φ.Realize E M (extend y (extend x ρ)))) :
    ∃ c, M c ∧ SubsetIn E M c b ∧
      Collects E M a c (fun x y => φ.Realize E M (extend y (extend x ρ))) := by
  let f : Fin (n+2) → Fin (n+3) :=
    extend newest.succ (extend newest (fun l => l.succ.succ.succ))
  let ψ : Formula (n+2) := .bex newest.succ (φ.rename f)
  have transfer (x y : U) :
      (φ.rename f).Realize E M (extend x (extend y (extend a ρ))) ↔
        φ.Realize E M (extend y (extend x ρ)) := by
    refine φ.realize_rename E M f (extend y (extend x ρ)) _ ?_
    rintro ⟨_ | _ | l, _⟩ <;> rfl
  obtain ⟨c, hc, spec⟩ := sep ψ _ (env.extend ha) b hb
  refine ⟨c, hc, fun y hy yc => ((spec y hy).mp yc).1, ?_, ?_⟩
  · intro x hx xa
    obtain ⟨y, hy, yb, g⟩ := covered x hx xa
    exact ⟨y, hy, (spec y hy).mpr ⟨yb, x, hx, xa, (transfer x y).mpr g⟩, g⟩
  · intro y hy yc
    obtain ⟨x, hx, xa, g⟩ := ((spec y hy).mp yc).2
    exact ⟨x, hx, xa, (transfer x y).mp g⟩

theorem Collection.strong (h : Collection E M) (sep : Separation E M) :
    StrongCollection E M := by
  intro n φ ρ env a ha total
  obtain ⟨b, hb, covered⟩ := h φ ρ env a ha total
  obtain ⟨c, hc, _, good⟩ := Separation.restrictCover sep φ env ha hb covered
  exact ⟨c, hc, good⟩

theorem StrongCollection.replacement (h : StrongCollection E M) : Replacement E M := by
  intro n φ ρ env a ha fn
  obtain ⟨b, hb, covered, sound⟩ := h φ ρ env a ha fun x hx xa => (fn x hx xa).exists_witness
  refine ⟨b, hb, fun y hy => ⟨sound y hy, ?_⟩⟩
  rintro ⟨x, hx, xa, g⟩
  obtain ⟨z, hz, zb, gz⟩ := covered x hx xa
  have eq : z = y := (fn x hx xa).unique ⟨hz, gz⟩ ⟨hy, g⟩
  exact eq ▸ zb

/-- The internal power set of b works uniformly in the extra parameter. -/
theorem IZF.subsetCollection (h : IZF E M) : SubsetCollection E M := by
  intro n φ ρ env a ha b hb
  obtain ⟨p, hp, power⟩ := h.power b hb
  refine ⟨p, hp, ?_⟩
  intro u hu _R covered
  obtain ⟨d, hd, sub, good⟩ :=
    Separation.restrictCover h.separation φ (env.extend hu) ha hb covered
  exact ⟨d, hd, (power d hd).mpr sub, sub, good⟩

theorem IZF.toCZF (h : IZF E M) : CZF E M :=
  ⟨h.toConstructiveBase, Separation.bounded h.separation,
    Collection.strong h.collection h.separation, h.subsetCollection⟩

theorem IZF.replacement (h : IZF E M) : Replacement E M :=
  StrongCollection.replacement (Collection.strong h.collection h.separation)

theorem CZF.replacement (h : CZF E M) : Replacement E M :=
  StrongCollection.replacement h.collection

theorem IZF.foundation_iff_formulaEM (h : IZF E M) : Foundation E M ↔ FormulaEM E M :=
  SetTheory.foundation_iff_formulaEM h.toConstructiveBase.empty h.pair h.separation h.induction

theorem CZF.foundation_iff_boundedFormulaEM (h : CZF E M) :
    Foundation E M ↔ BoundedFormulaEM E M :=
  SetTheory.foundation_iff_boundedFormulaEM h.toConstructiveBase.empty h.pair h.separation h.induction

/-- With full Separation, even bounded EM suffices to recover full internal EM. -/
theorem IZF.formulaEM_of_bounded (h : IZF E M) (logic : BoundedFormulaEM E M) :
    FormulaEM E M :=
  formulaEM_of_mem (mem_of_empty_pair h.toConstructiveBase.empty h.pair) h.separation logic

end Tsumugi.SetTheory
