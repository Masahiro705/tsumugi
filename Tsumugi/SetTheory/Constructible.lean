import Tsumugi.SetTheory.Basic
import Tsumugi.Order.AccRec
import Tsumugi.Order.WellFounded
import Tsumugi.Logic.Principles

/-!
# Constructibility over a set

Everything is relative to the ambient membership relation `E`. A class is a
predicate on its carrier. At the next stage only **represented** subsets
definable by a first-order formula with finitely many parameters qualify.
We do not assume the levels themselves are coded by objects.

We use the convention L₀(a) = TC({a}). The single recursion equation takes
the seed together with all earlier successor steps. This gives the usual
zero, successor and limit equations without a test for the kind of an ordinal.
The recursion is external, so it requires actual well-foundedness of `E`.
-/

namespace Tsumugi.SetTheory

universe u
variable {U : Type u}

namespace Constructible

variable (E : MembershipRel U)

/-- Least transitive class containing `a` as an element. -/
def seed (a : U) : Class U :=
  fun x => ∀ M : Class U, Transitive E M → M a → M x

theorem seed_contains (a : U) : seed E a a := fun _ _ h => h

theorem seed_transitive (a : U) : Transitive E (seed E a) :=
  fun _ _ h hy M tr ha => tr h (hy M tr ha)

theorem seed_le {M : Class U} (tr : Transitive E M) {a : U} (ha : M a) :
    Included (seed E a) M :=
  fun _ hx => hx M tr ha

/-- Definability as a subset of the given domain, with parameters from it.
The biconditional tests **all** ambient members of the candidate `x`. -/
def Def (M : Class U) : Class U :=
  fun x => ∃ (n : Nat) (φ : Formula (n+1)) (ρ : Fin n → U), InClass M ρ ∧
    ∀ z, E z x ↔ M z ∧ φ.Realize E M (extend z ρ)

theorem mem_of_def {M : Class U} {x y : U} (h : E x y) (hy : Def E M y) : M x := by
  obtain ⟨_, _, _, _, eqn⟩ := hy
  exact ((eqn x).mp h).1

/-- Two presentations with the same elements have the same definable
subsets. The proof uses the same subtype to evaluate formulas on both
sides, so it needs no extensionality principle. -/
theorem def_congr {M N : Class U} (h : ∀ z, M z ↔ N z) (x : U) :
    Def E M x ↔ Def E N x := by
  have move {A B : Class U} (eqn : ∀ z, A z ↔ B z) (defn : Def E A x) : Def E B x := by
    obtain ⟨n, φ, ρ, hρ, spec⟩ := defn
    refine ⟨n, φ, ρ, fun i => (eqn _).mp (hρ i), fun z => (spec z).trans ?_⟩
    have same (hz : A z) := φ.realize_congr E eqn (hρ.extend hz)
    exact ⟨fun hz => ⟨(eqn z).mp hz.1, (same hz.1).mp hz.2⟩, fun hz =>
      let ha := (eqn z).mpr hz.1
      ⟨ha, (same ha).mpr hz.2⟩⟩
  exact ⟨move h, move (fun z => (h z).symm)⟩

/-- The formula `z ∈ y` defines `y` over any transitive class containing it. -/
theorem le_def {M : Class U} (tr : Transitive E M) : Included M (Def E M) := by
  intro y hy
  refine ⟨1, .mem newest newest.succ, fun _ => y, fun _ => hy, fun z => ?_⟩
  exact ⟨fun h => ⟨tr h hy, h⟩, fun h => h.2⟩

/-- A recursion step at `i` uses classes already computed at its members. -/
def step (a i : U) (prev : (j : U) → E j i → Class U) : Class U :=
  fun x => seed E a x ∨ ∃ j h, Def E (prev j h) x

variable (wf : _root_.WellFounded E) (a : U)

/-- The definition also assigns values at non-ordinals. Only ordinal stages
enter the final class. -/
noncomputable def level (i : U) : Class U :=
  AccRec.fix (C := fun _ => Class U) wf (step E a) i

theorem level_iff (i x : U) :
    level E wf a i x ↔ seed E a x ∨ ∃ j, E j i ∧ Def E (level E wf a j) x := by
  unfold level
  rw [AccRec.fix_eq]
  exact or_congr Iff.rfl ⟨fun ⟨j, h, d⟩ => ⟨j, h, d⟩, fun ⟨j, h, d⟩ => ⟨j, h, d⟩⟩

/-- A different construction satisfying the recursion on ordinals agrees
there, regardless of its values elsewhere. -/
theorem level_unique_iff (f : U → Class U)
    (recursion : ∀ i, IsOrdinal E i → ∀ x,
      f i x ↔ seed E a x ∨ ∃ j, E j i ∧ Def E (f j) x)
    (i : U) (hi : IsOrdinal E i) : ∀ x, f i x ↔ level E wf a i x := by
  induction i using Tsumugi.WellFounded.inductionProp wf with
  | step i ih =>
    intro x
    refine (recursion i hi x).trans (Iff.trans ?_ (level_iff E wf a i x).symm)
    exact or_congr Iff.rfl (exists_congr fun j => and_congr_right fun h =>
      def_congr E (ih j h (hi.mem h)) x)

/-- Extensional form of `level_unique_iff`. -/
theorem level_unique (f : U → Class U)
    (recursion : ∀ i, IsOrdinal E i → ∀ x,
      f i x ↔ seed E a x ∨ ∃ j, E j i ∧ Def E (f j) x)
    (i : U) (hi : IsOrdinal E i) : f i = level E wf a i :=
  funext fun x => propext (level_unique_iff E wf a f recursion i hi x)

theorem level_zero {i : U} (empty : ∀ j, ¬ E j i) (x : U) :
    level E wf a i x ↔ seed E a x := by
  refine (level_iff E wf a i x).trans ?_
  exact ⟨fun h => h.elim id (fun ⟨j, hj, _⟩ => False.elim (empty j hj)), Or.inl⟩

theorem level_mono {i j : U} (tr : IsTransitiveSet E j) (h : E i j) :
    Included (level E wf a i) (level E wf a j) := by
  intro x hx
  apply (level_iff E wf a j x).mpr
  cases (level_iff E wf a i x).mp hx with
  | inl hx => exact .inl hx
  | inr hx =>
    obtain ⟨k, hk, hkx⟩ := hx
    exact .inr ⟨k, tr hk h, hkx⟩

theorem level_transitive {i : U} (tr : IsTransitiveSet E i) :
    Transitive E (level E wf a i) := by
  intro x y h hy
  cases (level_iff E wf a i y).mp hy with
  | inl hy => exact (level_iff E wf a i x).mpr (.inl (seed_transitive E a h hy))
  | inr hy =>
    obtain ⟨j, hj, hjy⟩ := hy
    exact level_mono E wf a tr hj (mem_of_def E h hjy)

/-- At a successor, every earlier contribution is now definable by a
membership test using that contribution as a parameter. -/
theorem level_succ {i j : U} (tr : IsTransitiveSet E i)
    (succ : ∀ k, E k j ↔ E k i ∨ k = i) (x : U) :
    level E wf a j x ↔ Def E (level E wf a i) x := by
  refine (level_iff E wf a j x).trans ?_
  have lift := le_def E (level_transitive E wf a tr)
  constructor
  · rintro (hx | ⟨k, hk, hkx⟩)
    · exact lift ((level_iff E wf a i x).mpr (.inl hx))
    · cases (succ k).mp hk with
      | inl h => exact lift ((level_iff E wf a i x).mpr (.inr ⟨k, h, hkx⟩))
      | inr h => exact h ▸ hkx
  · exact fun hx => .inr ⟨i, (succ i).mpr (.inr rfl), hx⟩

theorem level_limit {i : U} (tr : IsTransitiveSet E i) (pos : ∃ j, E j i)
    (limit : ∀ j, E j i → ∃ k, E k i ∧ E j k) (x : U) :
    level E wf a i x ↔ ∃ j, E j i ∧ level E wf a j x := by
  constructor
  · intro hx
    cases (level_iff E wf a i x).mp hx with
    | inl h =>
      obtain ⟨j, hj⟩ := pos
      exact ⟨j, hj, (level_iff E wf a j x).mpr (.inl h)⟩
    | inr h =>
      obtain ⟨j, hj, hx⟩ := h
      obtain ⟨k, hk, hjk⟩ := limit j hj
      exact ⟨k, hk, (level_iff E wf a k x).mpr (.inr ⟨j, hjk, hx⟩)⟩
  · rintro ⟨j, hj, hx⟩
    exact level_mono E wf a tr hj hx

end Constructible

/-- L(a) as an external class over a well-founded universe. -/
def Constructible (E : MembershipRel U) (wf : _root_.WellFounded E) (a : U) : Class U :=
  fun x => ∃ i, IsOrdinal E i ∧ Constructible.level E wf a i x

namespace Constructible

variable (E : MembershipRel U) (wf : _root_.WellFounded E) (a : U)

theorem transitive : Transitive E (Constructible E wf a) := by
  rintro x y h ⟨i, hi, hy⟩
  exact ⟨i, hi, level_transitive E wf a hi.1 h hy⟩

theorem contains (ord : ∃ i, IsOrdinal E i) : Constructible E wf a a := by
  obtain ⟨i, hi⟩ := ord
  exact ⟨i, hi, (level_iff E wf a i a).mpr (.inl (seed_contains E a))⟩

include wf in
/-- Ordinal comparison in the ambient structure. The induction on the
second variable is nested inside the induction on the first. -/
theorem compare_ordinals_of_mem (mem : ∀ x y, E x y ∨ ¬ E x y)
    (ext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y) (i j : U)
    (hi : IsOrdinal E i) (hj : IsOrdinal E j) : E i j ∨ i = j ∨ E j i := by
  induction i using Tsumugi.WellFounded.inductionProp wf generalizing j with
  | step i ih =>
    induction j using Tsumugi.WellFounded.inductionProp wf with
    | step j jh =>
      cases mem i j with
      | inl h => exact .inl h
      | inr hij =>
        cases mem j i with
        | inl h => exact .inr (.inr h)
        | inr hji =>
          right
          left
          apply ext
          intro z
          constructor
          · intro hzi
            rcases ih z hzi j (hi.mem hzi) hj with hz | rfl | hz
            · exact hz
            · exact False.elim (hji hzi)
            · exact False.elim (hji (hi.1 hz hzi))
          · intro hzj
            rcases jh z hzj (hj.mem hzj) with hz | rfl | hz
            · exact False.elim (hij (hj.1 hz hzj))
            · exact False.elim (hij hzj)
            · exact hz

include wf in
theorem compare_ordinals (em : EM)
    (ext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y) (i j : U)
    (hi : IsOrdinal E i) (hj : IsOrdinal E j) : E i j ∨ i = j ∨ E j i :=
  compare_ordinals_of_mem E wf (fun _ _ => em _) ext i j hi hj

/-- The most recent variable is a transitive set. -/
private def transitiveFormula {n : Nat} : Formula (n+1) :=
  .ball newest (.ball newest (.mem newest newest.succ.succ))

/-- The most recent variable is a transitive set of transitive sets. -/
def ordinalFormula {n : Nat} : Formula (n+1) :=
  .conj transitiveFormula (.ball newest transitiveFormula)

theorem realize_ordinal {M : Class U} (tr : Transitive E M) {x : U} (hx : M x)
    {n : Nat} (ρ : Fin n → U) :
    ordinalFormula.Realize E M (extend x ρ) ↔ IsOrdinal E x := by
  constructor
  · intro h
    refine ⟨fun z y hzy hyx => ?_, fun y hyx z w hzw hwy => ?_⟩
    · have hy := tr hyx hx
      exact h.1 y hy hyx z (tr hzy hy) hzy
    · have hy := tr hyx hx
      have hw := tr hwy hy
      exact h.2 y hy hyx w hw hwy z (tr hzw hw) hzw
  · intro h
    exact ⟨fun _ _ hy _ _ hz => h.1 hz hy,
      fun _ _ hy _ _ hw _ _ hz => h.2 hy hz hw⟩

/-- If `i` is not already present by stage `i`, its elements are precisely
the ordinals of that stage. This argument works even for a large seed. -/
theorem ordinal_def_of_mem
    (memEM : ∀ x y, E x y ∨ ¬ E x y)
    (diag : ∀ i, IsOrdinal E i → level E wf a i i ∨ ¬ level E wf a i i)
    (ext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y)
    (i : U) (hi : IsOrdinal E i) : Def E (level E wf a i) i := by
  induction i using Tsumugi.WellFounded.inductionProp wf with
  | step i ih =>
    have tr := level_transitive E wf a hi.1
    cases diag i hi with
    | inl h => exact le_def E tr h
    | inr absent =>
      refine ⟨0, ordinalFormula, Fin.elim0, fun z => Fin.elim0 z, fun z => ?_⟩
      constructor
      · intro hz
        have hz' := hi.mem hz
        have mem := (level_iff E wf a i z).mpr (.inr ⟨z, hz, ih z hz hz'⟩)
        exact ⟨mem, (realize_ordinal E tr mem Fin.elim0).mpr hz'⟩
      · rintro ⟨mem, ord⟩
        have hz := (realize_ordinal E tr mem Fin.elim0).mp ord
        rcases compare_ordinals_of_mem E wf memEM ext z i hz hi with h | rfl | h
        · exact h
        · exact False.elim (absent mem)
        · exact False.elim (absent (tr h mem))

theorem ordinal_def (em : EM) (ext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y)
    (i : U) (hi : IsOrdinal E i) : Def E (level E wf a i) i :=
  ordinal_def_of_mem E wf a (fun _ _ => em _) (fun _ _ => em _) ext i hi

/-- Every ambient ordinal belongs to L(a) when the ordinals have no last
element. No assumption that L(a) itself satisfies ZF is required. -/
theorem ordinals (em : EM) (ext : ∀ x y, (∀ z, E z x ↔ E z y) → x = y)
    (unbounded : ∀ i, IsOrdinal E i → ∃ j, IsOrdinal E j ∧ E i j) :
    ∀ ⦃i⦄, IsOrdinal E i → Constructible E wf a i := by
  intro i hi
  obtain ⟨j, hj, hij⟩ := unbounded i hi
  exact ⟨j, hj, (level_iff E wf a j i).mpr
    (.inr ⟨i, hij, ordinal_def E wf a em ext i hi⟩)⟩

end Constructible
end Tsumugi.SetTheory
