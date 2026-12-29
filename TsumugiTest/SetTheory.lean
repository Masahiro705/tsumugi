import Tsumugi.SetTheory

/-!
# Domain changes, coding and the two-world interface

Small structures below are regression tests of the semantics. They make
no claim to satisfy ZF. The examples at the end use the actual hierarchy.
-/

namespace TsumugiTest.SetTheory

open Tsumugi Tsumugi.SetTheory Tsumugi.Game

-- In the transitive initial segment {0,1}, 1 belongs to no set.
-- In the larger domain 2 supplies a witness.
private def small (i : Nat) := i < 2
private def hasContainer : Formula 1 := .ex (.mem 1 0)

example : hasContainer.Realize Nat.lt (UniverseClass Nat) (fun _ => 1) :=
  ⟨2, trivial, Nat.lt_succ_self _⟩

example : ¬ hasContainer.Realize Nat.lt small (fun _ => 1) := by
  rintro ⟨i, hi, h⟩
  exact Nat.not_le_of_lt hi h

-- An empty domain still has the correct semantics for both quantifiers.
example : (Formula.all (.bot : Formula 1)).Realize Nat.lt (fun _ => False) Fin.elim0 :=
  fun _ h => h

example : ¬ (Formula.ex (.eq (0 : Fin 1) 0)).Realize Nat.lt (fun _ => False) Fin.elim0 :=
  fun ⟨_, h, _⟩ => h

-- The extra guard on an already bounded quantifier matters if the
-- bounding set extends outside the domain of relativization.
example : ¬ (Formula.bex (0 : Fin 1) (.eq 0 0)).over.Realize Nat.lt
    (UniverseClass Nat) (extend 2 (extend 0 Fin.elim0)) := by
  rintro ⟨n, _, hn, _⟩
  exact Nat.not_lt_zero n hn

-- A concrete Δ₀ test with a witness and a free parameter.
example : (Formula.bex (0 : Fin 1) (.mem 0 1)).Realize Nat.lt small (fun _ => 1) ↔
    (Formula.bex (0 : Fin 1) (.mem 0 1)).Realize Nat.lt (UniverseClass Nat) (fun _ => 1) :=
  Formula.absolute (.bex (0 : Fin 1) (.mem 0 1)) trivial (fun _ _ h g => Nat.lt_trans h g)
    (included_universe small) (fun _ => 1) (fun _ => Nat.lt_succ_self 1)

example : History.decode (History.encode []) = [] := rfl
example : History.decode (History.encode [0, 2, 1]) = [0, 2, 1] := by decide
example : bit (fun _ => 0) 0 := rfl
example : ¬ bit (fun _ => 0) 1 := by intro h; cases h
example : bit (fun _ => 0) 2 := rfl

namespace Sample

/-- Real atoms and three possible payoff objects. -/
inductive Obj where
  | atom (x : Play)
  | space
  | startsZero
  | extra

def edge (W : Payoff) (x y : Obj) : Prop :=
  Obj.casesOn (motive := fun _ => Prop) x
    (fun p => Obj.casesOn (motive := fun _ => Prop) y
      (fun _ => False) True (p 0 = 0) (W p))
    False False False

def inside (x : Obj) : Prop :=
  Obj.casesOn (motive := fun _ => Prop) x (fun _ => True) True True False

theorem transitive (W : Payoff) : Transitive (edge W) inside := by
  intro x y h _
  cases x <;> cases y <;> first | exact trivial | exact h

theorem all : AllReals inside Obj.atom := fun _ => trivial

/-- Every real, every strategy and a nonconstant payoff are present. -/
theorem innerAD (W : Payoff) : InternalAD (edge W) inside Obj.atom .space := by
  intro a ha _
  cases a with
  | atom _ => exact .inr ⟨fun _ => 0, trivial, fun _ _ _ h => h⟩
  | space => exact .inl ⟨fun _ => 0, trivial, fun _ _ _ => trivial⟩
  | startsZero => exact .inl ⟨fun _ => 0, trivial, fun _ _ h => h 0 rfl⟩
  | extra => exact False.elim ha

/-- Only the additional payoff changes the answer. -/
theorem contrast (W : Payoff) (bad : ¬ Determined W) :
    InternalAD (edge W) inside Obj.atom .space ∧
      ¬ InternalAD (edge W) (UniverseClass Obj) Obj.atom .space := by
  refine ⟨innerAD W, fun ad => ?_⟩
  have sub : Subset (edge W) .extra .space := by
    intro z h
    cases z <;> first | exact trivial | exact h
  exact ad.excludes (fun _ => trivial) sub bad trivial

/-- A nonvacuous instance using only a single tail section. -/
theorem fromSection (h : HasSection) :
    ∃ W, InternalAD (edge W) inside Obj.atom .space ∧
      ¬ InternalAD (edge W) (UniverseClass Obj) Obj.atom .space := by
  obtain ⟨s, hs⟩ := h
  exact ⟨win s, contrast _ (undetermined s hs)⟩

end Sample

namespace Nontransitive

inductive Obj where
  | atom (x : Play)
  | space
  | bad
  | stray

-- Use the eliminator directly, as for Sample. Keep this finite table
-- independent of the equation compiler's recursion machinery.
def M (x : Obj) : Prop :=
  Obj.casesOn (motive := fun _ => Prop) x (fun _ => True) True True False

def edge (W : Payoff) (x y : Obj) : Prop :=
  Obj.casesOn (motive := fun _ => Prop) x
    (fun p => Obj.casesOn (motive := fun _ => Prop) y
      (fun _ => False) True (W p) False)
    False False
    (Obj.casesOn (motive := fun _ => Prop) y (fun _ => False) False True False)

/-- A nontransitive domain sees only reals in `bad`. The ambient domain
also sees `stray`, so the ambient subset test discards this game. -/
theorem mismatch (W : Payoff) (bad : ¬ Determined W) : InternalAD (edge W) M Obj.atom .space ∧
    ¬ InternalADIn (edge W) M Obj.atom .space ∧ ¬ Transitive (edge W) M := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha sub
    cases a with
    | atom _ => exact .inr ⟨fun _ => 0, trivial, fun _ _ _ h => h⟩
    | space => exact .inl ⟨fun _ => 0, trivial, fun _ _ _ => trivial⟩
    | bad => exact False.elim (show False from sub (z := .stray) trivial)
    | stray => exact False.elim ha
  · intro ad
    have h : SubsetIn (edge W) M .bad .space := by
      intro x hx hx'
      cases x <;> first | exact trivial | exact hx' | exact hx
    exact bad ((internalDetermined_iff (M := M) (real := Obj.atom) (fun _ => trivial)
      (payoff (edge W) Obj.atom .bad)).mp (ad .bad trivial h))
  · intro ht
    exact ht (x := .stray) (y := .bad) trivial trivial

theorem fromSection (h : HasSection) :
    ∃ W, InternalAD (edge W) M Obj.atom .space ∧
      ¬ InternalADIn (edge W) M Obj.atom .space ∧ ¬ Transitive (edge W) M := by
  obtain ⟨s, hs⟩ := h
  exact ⟨_, mismatch _ (undetermined s hs)⟩

end Nontransitive

universe u
variable {U : Type u} {E : MembershipRel U} {wf : _root_.WellFounded E} {c : BaireCode E}

example (w : Worlds E wf c) : InternalADIn E (LReal E wf c) c.real c.space := w.adIn

example (v : ZF E (UniverseClass U)) (d : Constructible.LevelDefinition E wf c.space)
    (reflect : Constructible.GraphReflection E wf c.space) : InnerModel E (LReal E wf c) :=
  LReal.innerModel_of_definition wf c v d reflect

example (v : ZFC E (UniverseClass U)) (h : Constructible.Reflection E wf c.space)
    (ad : InternalAD E (LReal E wf c) c.real c.space) : Worlds E wf c :=
  Worlds.ofReflectionIn v h ((LReal.adIn_iff wf c).mpr ad)

-- The same parameter supplies both branches without installing an instance.
theorem twoDomains (w : Worlds E wf c) :
    (ZFC E (UniverseClass U) ∧ ¬ InternalAD E (UniverseClass U) c.real c.space) ∧
    (ZF E (LReal E wf c) ∧ InternalAD E (LReal E wf c) c.real c.space ∧
      ¬ InternalAC E (LReal E wf c)) :=
  ⟨⟨w.outer, w.notAD⟩, w.inner, w.ad, w.notAC⟩

example (w : Worlds E wf c) {a : U} (ha : LReal E wf c a) (sub : Subset E a c.space) :
    Determined (payoff E c.real a) :=
  w.detOn _ ⟨a, ha, sub, rfl⟩

-- The separation already follows without assuming inner Power Set or Replacement.
example (v : ZF E (UniverseClass U)) (ad : InternalAD E (LReal E wf c) c.real c.space) :
    ¬ InternalAC E (LReal E wf c) :=
  LReal.not_ac wf c v ad

-- An external Δ₀ definition of the missing payoff must use an outside parameter.
example (w : Worlds E wf c) :
    ∃ a, Subset E a c.space ∧ ∀ {n : Nat} (φ : Formula (n+1)) (ρ : Fin n → U),
      φ.Bounded → InClass (LReal E wf c) ρ →
      ¬ ∀ x, E (c.real x) a ↔ φ.Realize E (UniverseClass U) (extend (c.real x) ρ) := by
  obtain ⟨a, sub, _, bad⟩ := w.missingPayoff
  exact ⟨a, sub, fun φ _ hb hρ h =>
    w.ad.parameters_escape c w.inner (LReal.transitive wf c) (LReal.space wf c) bad φ hb h hρ⟩

end TsumugiTest.SetTheory
