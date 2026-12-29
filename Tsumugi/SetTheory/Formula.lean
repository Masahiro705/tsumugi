/-!
# First-order formulas over a class of sets

The carrier `U` and membership relation `E` are fixed while the domain of
quantification varies. Parameters range over a finite context. In particular,
the predicates used for definition over a level can be restricted to actual
formulas with parameters from that level.

All semantic clauses are given in `Prop`. No global choice or decision
procedure is needed to compare their truth in two domains.
-/

namespace Tsumugi.SetTheory

universe u v

abbrev Class (U : Type u) := U → Prop
abbrev MembershipRel (U : Type u) := U → U → Prop

variable {U : Type u} {V : Type v} {n : Nat}

def Included (M N : Class U) : Prop := ∀ ⦃x⦄, M x → N x

/-- The class contains every member of every one of its sets. -/
def Transitive (E : MembershipRel U) (M : Class U) : Prop :=
  ∀ ⦃x y⦄, E x y → M y → M x

/-- All the parameters in an assignment are in the domain. -/
def InClass (M : Class U) (ρ : Fin n → U) : Prop := ∀ i, M (ρ i)

/-- The newest variable, written without modular arithmetic. -/
def newest : Fin (n+1) := ⟨0, Nat.succ_pos n⟩

/-- Bind the new variable at index zero. Old variables move up by one. -/
def extend (x : U) (ρ : Fin n → U) : Fin (n+1) → U
  | ⟨0, _⟩ => x
  | ⟨i+1, hi⟩ => ρ ⟨i, Nat.lt_of_succ_lt_succ hi⟩

theorem extend_zero (x : U) (ρ : Fin n → U) : extend x ρ newest = x := rfl

theorem extend_succ (x : U) (ρ : Fin n → U) (i : Fin n) :
    extend x ρ i.succ = ρ i := rfl

theorem InClass.extend {M : Class U} {ρ : Fin n → U} {x : U}
    (hρ : InClass M ρ) (hx : M x) : InClass M (extend x ρ)
  | ⟨0, _⟩ => hx
  | ⟨i+1, hi⟩ => hρ ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- Formulas in the language of equality and membership. In a bounded
quantifier the bounding variable belongs to the *old* context. -/
inductive Formula : Nat → Type where
  | eq {n : Nat} (i j : Fin n) : Formula n
  | mem {n : Nat} (i j : Fin n) : Formula n
  | bot {n : Nat} : Formula n
  | imp {n : Nat} (p q : Formula n) : Formula n
  | conj {n : Nat} (p q : Formula n) : Formula n
  | disj {n : Nat} (p q : Formula n) : Formula n
  | all {n : Nat} (p : Formula (n+1)) : Formula n
  | ex {n : Nat} (p : Formula (n+1)) : Formula n
  | ball {n : Nat} (i : Fin n) (p : Formula (n+1)) : Formula n
  | bex {n : Nat} (i : Fin n) (p : Formula (n+1)) : Formula n

namespace Formula

def neg (p : Formula n) : Formula n := .imp p .bot

/-- Satisfaction relativized to `M`. Even bounded quantifiers check the
domain, so this definition also works for nontransitive structures. -/
def Realize {n : Nat} (φ : Formula n) (E : MembershipRel U) (M : Class U)
    (ρ : Fin n → U) : Prop :=
  match φ with
  | .eq i j => ρ i = ρ j
  | .mem i j => E (ρ i) (ρ j)
  | .bot => False
  | .imp p q => p.Realize E M ρ → q.Realize E M ρ
  | .conj p q => p.Realize E M ρ ∧ q.Realize E M ρ
  | .disj p q => p.Realize E M ρ ∨ q.Realize E M ρ
  | .all p => ∀ x, M x → p.Realize E M (extend x ρ)
  | .ex p => ∃ x, M x ∧ p.Realize E M (extend x ρ)
  | .ball i p => ∀ x, M x → E x (ρ i) → p.Realize E M (extend x ρ)
  | .bex i p => ∃ x, M x ∧ E x (ρ i) ∧ p.Realize E M (extend x ρ)

/-- Every quantifier has a set bound (the Δ₀ fragment). -/
def Bounded {n : Nat} (φ : Formula n) : Prop :=
  match φ with
  | .eq _ _ | .mem _ _ | .bot => True
  | .imp p q | .conj p q | .disj p q => p.Bounded ∧ q.Bounded
  | .all _ | .ex _ => False
  | .ball _ p | .bex _ p => p.Bounded

variable {E : MembershipRel U} {M N : Class U}

/-- Δ₀ absoluteness with parameters. Only the smaller class needs to be
transitive. A bound in that class ensures that all the larger domain's
candidate witnesses are already in the smaller one. -/
theorem absolute (φ : Formula n) (hb : φ.Bounded) (ht : Transitive E M)
    (h : Included M N) (ρ : Fin n → U) (hρ : InClass M ρ) :
    φ.Realize E M ρ ↔ φ.Realize E N ρ := by
  induction φ with
  | eq | mem | bot => exact Iff.rfl
  | imp _ _ p q => exact imp_congr (p hb.1 ρ hρ) (q hb.2 ρ hρ)
  | conj _ _ p q => exact and_congr (p hb.1 ρ hρ) (q hb.2 ρ hρ)
  | disj _ _ p q => exact or_congr (p hb.1 ρ hρ) (q hb.2 ρ hρ)
  | all | ex => exact False.elim hb
  | ball i _ ih =>
    constructor
    · intro a x _ hx
      have hm : M x := ht hx (hρ i)
      exact (ih hb _ (hρ.extend hm)).mp (a x hm hx)
    · intro a x hm hx
      exact (ih hb _ (hρ.extend hm)).mpr (a x (h hm) hx)
  | bex i _ ih =>
    constructor
    · rintro ⟨x, hm, hx, a⟩
      exact ⟨x, h hm, hx, (ih hb _ (hρ.extend hm)).mp a⟩
    · rintro ⟨x, _, hx, a⟩
      have hm : M x := ht hx (hρ i)
      exact ⟨x, hm, hx, (ih hb _ (hρ.extend hm)).mpr a⟩

private theorem extend_map {f : V → U} {ρ : Fin n → V} {σ : Fin n → U}
    (h : ∀ i, f (ρ i) = σ i) (x : V) :
    ∀ i, f (extend x ρ i) = extend (f x) σ i
  | ⟨0, _⟩ => rfl
  | ⟨i+1, hi⟩ => h ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- Evaluating a formula in a presentation of the class by an injective map
agrees with evaluating the relativized formula. Parameters are compared
pointwise, so the proof needs no function extensionality. -/
theorem realize_image (φ : Formula n) (E : MembershipRel U) (M : Class U)
    (f : V → U) (inj : ∀ ⦃x y⦄, f x = f y → x = y)
    (image : ∀ x, M x ↔ ∃ y, f y = x)
    (ρ : Fin n → V) (σ : Fin n → U) (h : ∀ i, f (ρ i) = σ i) :
    φ.Realize (fun x y => E (f x) (f y)) (fun _ => True) ρ ↔ φ.Realize E M σ := by
  have inside (x : V) : M (f x) := (image _).mpr ⟨x, rfl⟩
  induction φ with
  | eq i j =>
    change ρ i = ρ j ↔ σ i = σ j
    rw [← h i, ← h j]
    exact ⟨congrArg f, fun e => inj e⟩
  | mem i j =>
    change E (f (ρ i)) (f (ρ j)) ↔ E (σ i) (σ j)
    rw [h i, h j]
  | bot => exact Iff.rfl
  | imp _ _ p q => exact imp_congr (p ρ σ h) (q ρ σ h)
  | conj _ _ p q => exact and_congr (p ρ σ h) (q ρ σ h)
  | disj _ _ p q => exact or_congr (p ρ σ h) (q ρ σ h)
  | all _ ih =>
    constructor
    · intro a x hx
      obtain ⟨y, rfl⟩ := (image _).mp hx
      exact (ih _ _ (extend_map h y)).mp (a y trivial)
    · intro a y _
      exact (ih _ _ (extend_map h y)).mpr (a _ (inside y))
  | ex _ ih =>
    constructor
    · rintro ⟨y, _, a⟩
      exact ⟨_, inside y, (ih _ _ (extend_map h y)).mp a⟩
    · rintro ⟨x, hx, a⟩
      obtain ⟨y, rfl⟩ := (image _).mp hx
      exact ⟨y, trivial, (ih _ _ (extend_map h y)).mpr a⟩
  | ball i _ ih =>
    constructor
    · intro a x hx he
      obtain ⟨y, rfl⟩ := (image _).mp hx
      rw [← h i] at he
      exact (ih _ _ (extend_map h y)).mp (a y trivial he)
    · intro a y _ he
      exact (ih _ _ (extend_map h y)).mpr (a _ (inside y) (h i ▸ he))
  | bex i _ ih =>
    constructor
    · rintro ⟨y, _, he, a⟩
      exact ⟨_, inside y, h i ▸ he, (ih _ _ (extend_map h y)).mp a⟩
    · rintro ⟨x, hx, he, a⟩
      obtain ⟨y, rfl⟩ := (image _).mp hx
      rw [← h i] at he
      exact ⟨y, trivial, he, (ih _ _ (extend_map h y)).mpr a⟩

/-- The guarded semantics is precisely ordinary satisfaction on the subtype
with its induced membership relation. No transitivity assumption is needed. -/
theorem realize_subtype (φ : Formula n) (E : MembershipRel U) (M : Class U)
    (ρ : Fin n → Subtype M) :
    φ.Realize (fun x y : Subtype M => E x.val y.val) (fun _ => True) ρ ↔
      φ.Realize E M (fun i => (ρ i).val) := by
  apply φ.realize_image E M Subtype.val (fun _ _ h => Subtype.ext h) _ ρ _ (fun _ => rfl)
  exact fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, he⟩ => he ▸ y.property⟩

/-- Extensionally equal domains interpret a formula in the same way.
Use a common subtype to avoid converting predicates to equal functions. -/
theorem realize_congr (φ : Formula n) (E : MembershipRel U)
    (eqn : ∀ z, M z ↔ N z) {ρ : Fin n → U} (hρ : InClass M ρ) :
    φ.Realize E M ρ ↔ φ.Realize E N ρ := by
  let σ : Fin n → Subtype M := fun i => ⟨ρ i, hρ i⟩
  refine (φ.realize_subtype E M σ).symm.trans (φ.realize_image E N
    Subtype.val (fun _ _ he => Subtype.ext he) ?_ σ _ (fun _ => rfl))
  exact fun y => (eqn y).symm.trans
    ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, fun ⟨u, he⟩ => he ▸ u.property⟩

/-! ## Renaming variables -/

variable {k : Nat}

/-- A renaming underneath one binder. -/
def lift (f : Fin n → Fin k) : Fin (n+1) → Fin (k+1) :=
  extend newest (fun i => (f i).succ)

private theorem extend_lift {ρ : Fin n → U} {σ : Fin k → U} {f : Fin n → Fin k}
    (h : ∀ j, σ (f j) = ρ j) (x : U) :
    ∀ j, extend x σ (lift f j) = extend x ρ j
  | ⟨0, _⟩ => rfl
  | ⟨i+1, hi⟩ => h ⟨i, Nat.lt_of_succ_lt_succ hi⟩

def rename {n k : Nat} (φ : Formula n) (f : Fin n → Fin k) : Formula k :=
  match φ with
  | .eq a b => .eq (f a) (f b)
  | .mem a b => .mem (f a) (f b)
  | .bot => .bot
  | .imp p q => .imp (p.rename f) (q.rename f)
  | .conj p q => .conj (p.rename f) (q.rename f)
  | .disj p q => .disj (p.rename f) (q.rename f)
  | .all p => .all (p.rename (lift f))
  | .ex p => .ex (p.rename (lift f))
  | .ball a p => .ball (f a) (p.rename (lift f))
  | .bex a p => .bex (f a) (p.rename (lift f))

theorem bounded_rename (φ : Formula n) (f : Fin n → Fin k) :
    (φ.rename f).Bounded ↔ φ.Bounded := by
  induction φ generalizing k with
  | eq | mem | bot | all | ex => exact Iff.rfl
  | imp _ _ p q | conj _ _ p q | disj _ _ p q => exact and_congr (p f) (q f)
  | ball _ _ p | bex _ _ p => exact p (lift f)

theorem realize_rename (φ : Formula n) (E : MembershipRel U) (M : Class U)
    (f : Fin n → Fin k) (ρ : Fin n → U) (σ : Fin k → U) (h : ∀ j, σ (f j) = ρ j) :
    (φ.rename f).Realize E M σ ↔ φ.Realize E M ρ := by
  induction φ generalizing k with
  | eq a b =>
    change σ (f a) = σ (f b) ↔ ρ a = ρ b
    rw [h a, h b]
  | mem a b =>
    change E (σ (f a)) (σ (f b)) ↔ E (ρ a) (ρ b)
    rw [h a, h b]
  | bot => exact Iff.rfl
  | imp _ _ p q => exact imp_congr (p f ρ σ h) (q f ρ σ h)
  | conj _ _ p q => exact and_congr (p f ρ σ h) (q f ρ σ h)
  | disj _ _ p q => exact or_congr (p f ρ σ h) (q f ρ σ h)
  | all _ ih =>
    exact forall_congr' fun x => imp_congr Iff.rfl (ih _ _ _ (extend_lift h x))
  | ex _ ih =>
    exact exists_congr fun x => and_congr Iff.rfl (ih _ _ _ (extend_lift h x))
  | ball a _ ih =>
    exact forall_congr' fun x => imp_congr Iff.rfl
      (imp_congr (show E x (σ (f a)) ↔ E x (ρ a) by rw [h a]) (ih _ _ _ (extend_lift h x)))
  | bex a _ ih =>
    exact exists_congr fun x => and_congr Iff.rfl
      (and_congr (show E x (σ (f a)) ↔ E x (ρ a) by rw [h a]) (ih _ _ _ (extend_lift h x)))

/-- Insert an unused parameter while leaving the candidate variable at zero. -/
def weaken (φ : Formula (n+1)) : Formula (n+2) := φ.rename (lift Fin.succ)

theorem realize_weaken (φ : Formula (n+1)) (E : MembershipRel U) (M : Class U)
    (x y : U) (ρ : Fin n → U) :
    φ.weaken.Realize E M (extend x (extend y ρ)) ↔ φ.Realize E M (extend x ρ) :=
  φ.realize_rename E M (lift Fin.succ) _ _ (extend_lift (fun _ => rfl) x)

/-! ## Relativization to a set parameter -/

/-- Bind every quantifier to the set at index `i` in the new context.
The renaming `f` tracks the old variables. For an already bounded quantifier
both restrictions must be enforced. -/
def relativize {n k : Nat} (φ : Formula n) (i : Fin k) (f : Fin n → Fin k) : Formula k :=
  match φ with
  | .eq a b => .eq (f a) (f b)
  | .mem a b => .mem (f a) (f b)
  | .bot => .bot
  | .imp p q => .imp (p.relativize i f) (q.relativize i f)
  | .conj p q => .conj (p.relativize i f) (q.relativize i f)
  | .disj p q => .disj (p.relativize i f) (q.relativize i f)
  | .all p => .ball i (p.relativize i.succ (lift f))
  | .ex p => .bex i (p.relativize i.succ (lift f))
  | .ball a p => .ball i (.imp (.mem newest (f a).succ) (p.relativize i.succ (lift f)))
  | .bex a p => .bex i (.conj (.mem newest (f a).succ) (p.relativize i.succ (lift f)))

theorem bounded_relativize (φ : Formula n) (i : Fin k) (f : Fin n → Fin k) :
    (φ.relativize i f).Bounded := by
  induction φ generalizing k with
  | eq | mem | bot => exact True.intro
  | imp _ _ p q | conj _ _ p q | disj _ _ p q => exact ⟨p i f, q i f⟩
  | all _ p | ex _ p => exact p i.succ (lift f)
  | ball _ _ p | bex _ _ p => exact ⟨True.intro, p i.succ (lift f)⟩

/-- Syntactic and semantic relativization agree. The set coded by `σ i`
may be empty and need not be transitive. -/
theorem realize_relativize (φ : Formula n) (i : Fin k) (f : Fin n → Fin k)
    (ρ : Fin n → U) (σ : Fin k → U) (h : ∀ j, σ (f j) = ρ j)
    (domain : ∀ x, N x ↔ M x ∧ E x (σ i)) :
    (φ.relativize i f).Realize E M σ ↔ φ.Realize E N ρ := by
  induction φ generalizing k with
  | eq a b =>
    change σ (f a) = σ (f b) ↔ ρ a = ρ b
    rw [h a, h b]
  | mem a b =>
    change E (σ (f a)) (σ (f b)) ↔ E (ρ a) (ρ b)
    rw [h a, h b]
  | bot => exact Iff.rfl
  | imp _ _ p q => exact imp_congr (p i f ρ σ h domain) (q i f ρ σ h domain)
  | conj _ _ p q => exact and_congr (p i f ρ σ h domain) (q i f ρ σ h domain)
  | disj _ _ p q => exact or_congr (p i f ρ σ h domain) (q i f ρ σ h domain)
  | all _ ih =>
    constructor
    · intro a x hx
      obtain ⟨hm, he⟩ := (domain x).mp hx
      exact (ih i.succ _ _ _ (extend_lift h x) domain).mp (a x hm he)
    · intro a x hm he
      exact (ih i.succ _ _ _ (extend_lift h x) domain).mpr (a x ((domain x).mpr ⟨hm, he⟩))
  | ex _ ih =>
    constructor
    · rintro ⟨x, hm, he, a⟩
      exact ⟨x, (domain x).mpr ⟨hm, he⟩, (ih i.succ _ _ _ (extend_lift h x) domain).mp a⟩
    · rintro ⟨x, hx, a⟩
      obtain ⟨hm, he⟩ := (domain x).mp hx
      exact ⟨x, hm, he, (ih i.succ _ _ _ (extend_lift h x) domain).mpr a⟩
  | ball j _ ih =>
    constructor
    · intro a x hx hj
      obtain ⟨hm, he⟩ := (domain x).mp hx
      rw [← h j] at hj
      exact (ih i.succ _ _ _ (extend_lift h x) domain).mp (a x hm he hj)
    · intro a x hm he hj
      have hx := (domain x).mpr ⟨hm, he⟩
      change E x (σ (f j)) at hj
      exact (ih i.succ _ _ _ (extend_lift h x) domain).mpr (a x hx (h j ▸ hj))
  | bex j _ ih =>
    constructor
    · rintro ⟨x, hm, he, hj, a⟩
      change E x (σ (f j)) at hj
      exact ⟨x, (domain x).mpr ⟨hm, he⟩, h j ▸ hj, (ih i.succ _ _ _ (extend_lift h x) domain).mp a⟩
    · rintro ⟨x, hx, hj, a⟩
      obtain ⟨hm, he⟩ := (domain x).mp hx
      rw [← h j] at hj
      exact ⟨x, hm, he, hj, (ih i.succ _ _ _ (extend_lift h x) domain).mpr a⟩

/-- A form for the separation schema. The candidate stays at zero, the
domain set becomes the first parameter, and all other parameters shift. -/
def over (φ : Formula (n+1)) : Formula (n+2) :=
  φ.relativize (Fin.succ newest) (lift Fin.succ)

theorem bounded_over (φ : Formula (n+1)) : φ.over.Bounded :=
  φ.bounded_relativize _ _

theorem realize_over (φ : Formula (n+1)) (ht : Transitive E M) {s : U}
    (hs : M s) (ρ : Fin n → U) (x : U) :
    φ.over.Realize E M (extend x (extend s ρ)) ↔
      φ.Realize E (fun z => E z s) (extend x ρ) := by
  apply φ.realize_relativize (Fin.succ newest) (lift Fin.succ) _ _ (extend_lift (fun _ => rfl) x)
  exact fun z => ⟨fun hz => ⟨ht hz hs, hz⟩, fun hz => hz.2⟩

end Formula
end Tsumugi.SetTheory
