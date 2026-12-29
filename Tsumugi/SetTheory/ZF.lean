import Tsumugi.SetTheory.Basic
import Tsumugi.Logic.UniqueChoice

/-!
# ZF and choice in a specified domain

Each quantifier over objects is guarded by `M`, even in the bounded
clauses. Thus the definitions also apply to a nontransitive structure.
The fixed axioms are written out semantically. The two schemas use the
first-order syntax, including a finite tuple of internal parameters.
-/

namespace Tsumugi.SetTheory

universe u
variable {U : Type u} (E : MembershipRel U) (M : Class U)

def SubsetIn (x a : U) : Prop := ∀ z, M z → E z x → E z a

def IsPower (a p : U) : Prop :=
  M p ∧ ∀ x, M x → (E x p ↔ SubsetIn E M x a)

def InductiveSet (a : U) : Prop :=
  (∃ o, M o ∧ E o a ∧ ∀ z, M z → ¬ E z o) ∧
  ∀ x, M x → E x a → ∃ y, M y ∧ E y a ∧ ∀ z, M z → (E z y ↔ E z x ∨ z = x)

def Separation : Prop :=
  ∀ {n : Nat} (φ : Formula (n+1)) (ρ : Fin n → U), InClass M ρ →
    ∀ a, M a → ∃ b, M b ∧ ∀ x, M x →
      (E x b ↔ E x a ∧ φ.Realize E M (extend x ρ))

/-- Bound variables are ordered as output, input, parameters. The graph
need only be total and functional on the set being mapped. -/
def Replacement : Prop :=
  ∀ {n : Nat} (φ : Formula (n+2)) (ρ : Fin n → U), InClass M ρ →
    ∀ a, M a →
      (∀ x, M x → E x a →
        HasUnique fun y => M y ∧ φ.Realize E M (extend y (extend x ρ))) →
      ∃ b, M b ∧ ∀ y, M y →
        (E y b ↔ ∃ x, M x ∧ E x a ∧ φ.Realize E M (extend y (extend x ρ)))

/-- Classical first-order ZF. The logic field is confined to formulas of
this structure. It supplies no decision procedure for arbitrary Lean types. -/
structure ZF : Prop where
  logic : ∀ {n : Nat} (φ : Formula n) (ρ : Fin n → U), InClass M ρ →
    φ.Realize E M ρ ∨ ¬ φ.Realize E M ρ
  ext : ∀ x, M x → ∀ y, M y → (∀ z, M z → (E z x ↔ E z y)) → x = y
  empty : ∃ a, M a ∧ ∀ x, M x → ¬ E x a
  pair : ∀ x, M x → ∀ y, M y → ∃ a, M a ∧ ∀ z, M z → (E z a ↔ z = x ∨ z = y)
  union : ∀ a, M a → ∃ b, M b ∧ ∀ x, M x → (E x b ↔ ∃ y, M y ∧ E y a ∧ E x y)
  power : ∀ a, M a → ∃ p, IsPower E M a p
  infinity : ∃ a, M a ∧ InductiveSet E M a
  foundation : ∀ a, M a → (∃ x, M x ∧ E x a) →
    ∃ x, M x ∧ E x a ∧ ∀ y, M y → E y a → ¬ E y x
  separation : Separation E M
  replacement : Replacement E M

/-- A family of disjoint nonempty sets. Its union is implicit. -/
def IsPartition (f : U) : Prop :=
  (∀ a, M a → E a f → ∃ x, M x ∧ E x a) ∧
  ∀ a, M a → E a f → ∀ b, M b → E b f →
    ∀ x, M x → E x a → E x b → a = b

/-- The choice set is an object in the same domain as the family. -/
def IsTransversal (f t : U) : Prop :=
  M t ∧ (∀ x, M x → E x t → ∃ a, M a ∧ E a f ∧ E x a) ∧
    ∀ a, M a → E a f → HasUnique fun x => M x ∧ E x a ∧ E x t

/-- AC in the partition formulation. In particular the witness is a set
of representatives, with no Lean selector in its type. -/
def InternalAC : Prop := ∀ f, M f → IsPartition E M f → ∃ t, IsTransversal E M f t

structure ZFC : Prop extends ZF E M where
  ac : InternalAC E M

/-- The ordinal clause concerns the ambient well-founded, extensional
structure. Its well-foundedness is supplied separately for recursions. -/
structure InnerModel : Prop where
  transitive : Transitive E M
  ordinals : ∀ ⦃i⦄, IsOrdinal E i → M i
  zf : ZF E M

variable {E M} {N : Class U} {x a p : U}

theorem subsetIn_iff (tr : Transitive E M) (hx : M x) :
    SubsetIn E M x a ↔ Subset E x a :=
  ⟨fun sub _ h => sub _ (tr h hx) h, fun sub _ _ h => sub h⟩

/-- The extra conjunct survives even though subsethood itself is absolute. -/
theorem IsPower.mem_iff (hp : IsPower E M a p) (tr : Transitive E M) (x : U) :
    E x p ↔ M x ∧ Subset E x a := by
  constructor
  · intro h
    have hx := tr h hp.1
    exact ⟨hx, (subsetIn_iff tr hx).mp ((hp.2 x hx).mp h)⟩
  · rintro ⟨hx, sub⟩
    exact (hp.2 x hx).mpr ((subsetIn_iff tr hx).mpr sub)

theorem IsPower.trace {q : U} (hp : IsPower E M a p) (hq : IsPower E N a q)
    (tm : Transitive E M) (tn : Transitive E N) (incl : Included M N) (x : U) :
    E x p ↔ M x ∧ E x q := by
  refine (hp.mem_iff tm x).trans ?_
  exact ⟨fun h => ⟨h.1, (hq.mem_iff tn x).mpr ⟨incl h.1, h.2⟩⟩,
    fun h => ⟨h.1, ((hq.mem_iff tn x).mp h.2).2⟩⟩

theorem ZF.separate (zf : ZF E M) (tr : Transitive E M) {n : Nat}
    (φ : Formula (n+1)) {ρ : Fin n → U} (hρ : InClass M ρ) (ha : M a) :
    ∃ b, M b ∧ ∀ x, E x b ↔ E x a ∧ φ.Realize E M (extend x ρ) := by
  obtain ⟨b, hb, h⟩ := zf.separation φ ρ hρ a ha
  exact ⟨b, hb, fun x =>
    ⟨fun hx => (h x (tr hx hb)).mp hx, fun hx => (h x (tr hx.1 ha)).mpr hx⟩⟩

theorem ZF.ext_universe (zf : ZF E (UniverseClass U)) (x y : U)
    (h : ∀ z, E z x ↔ E z y) : x = y :=
  zf.ext x trivial y trivial fun z _ => h z

theorem ZF.hasOrdinal (zf : ZF E (UniverseClass U)) : ∃ i, IsOrdinal E i := by
  obtain ⟨o, _, h⟩ := zf.empty
  exact ⟨o, fun _ _ _ hy => False.elim (h _ trivial hy),
    fun _ hy => False.elim (h _ trivial hy)⟩

/-- Pairing and Union produce the next ordinal in the ambient structure. -/
theorem ZF.nextOrdinal (zf : ZF E (UniverseClass U)) (i : U) (hi : IsOrdinal E i) :
    ∃ j, IsOrdinal E j ∧ E i j := by
  obtain ⟨s, _, hs⟩ := zf.pair i trivial i trivial
  obtain ⟨p, _, hp⟩ := zf.pair i trivial s trivial
  obtain ⟨j, _, hj⟩ := zf.union p trivial
  have succ (x : U) : E x j ↔ E x i ∨ x = i := by
    refine (hj x trivial).trans ?_
    constructor
    · rintro ⟨y, _, hy, hx⟩
      rcases (hp y trivial).mp hy with rfl | rfl
      · exact .inl hx
      · exact .inr (((hs x trivial).mp hx).elim id id)
    · rintro (hx | hx)
      · exact ⟨i, trivial, (hp i trivial).mpr (.inl rfl), hx⟩
      · exact ⟨s, trivial, (hp s trivial).mpr (.inr rfl), (hs x trivial).mpr (.inl hx)⟩
  refine ⟨j, ⟨?_, ?_⟩, (succ i).mpr (.inr rfl)⟩
  · intro x y hxy hy
    apply (succ x).mpr
    left
    rcases (succ y).mp hy with h | rfl
    · exact hi.1 hxy h
    · exact hxy
  · intro x hx
    rcases (succ x).mp hx with h | rfl
    · exact hi.2 h
    · exact hi.1

/-- Disjointness and nonemptiness of the parts descend by transitivity. -/
theorem IsPartition.restrict {f : U} (p : IsPartition E N f) (tr : Transitive E M)
    (incl : Included M N) (hf : M f) : IsPartition E M f := by
  constructor
  · intro a _ ha
    have ma := tr ha hf
    obtain ⟨x, _, hx⟩ := p.1 a (incl ma) ha
    exact ⟨x, tr hx ma, hx⟩
  · intro a ma ha b mb hb x mx
    exact p.2 a (incl ma) ha b (incl mb) hb x (incl mx)

/-- Check a given transversal in a larger domain. This does not move
the existence of transversals in the opposite direction. -/
theorem IsTransversal.lift {f t : U} (h : IsTransversal E M f t)
    (tr : Transitive E M) (incl : Included M N) (hf : M f) : IsTransversal E N f t := by
  refine ⟨incl h.1, ?_, ?_⟩
  · intro x _ hx
    obtain ⟨a, ma, ha, hxa⟩ := h.2.1 x (tr hx h.1) hx
    exact ⟨a, incl ma, ha, hxa⟩
  · intro a _ ha
    have one := h.2.2 a (tr ha hf) ha
    obtain ⟨x, mx, hx⟩ := one.exists_witness
    exact ⟨⟨x, incl mx, hx⟩, fun p q =>
      one.unique ⟨tr p.2.2 h.1, p.2⟩ ⟨tr q.2.2 h.1, q.2⟩⟩

end Tsumugi.SetTheory
