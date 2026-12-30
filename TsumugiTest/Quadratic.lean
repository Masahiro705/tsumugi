import Tsumugi.Algebra.Quadratic
import TsumugiTest.DirectionExamples
import TsumugiTactic.Audit

/-! Characteristic two, a nonreduced base, and exact axiom budgets. -/

namespace TsumugiTest.Quadratic
open Tsumugi Tsumugi.Quadratic Tsumugi.RCLike

attribute [local instance] DirectionExamples.boolRing

local instance : IsField Bool where
  zero_ne_one := by decide
  exists_inv a h := by
    cases a
    · exact False.elim (h rfl)
    · exact ⟨true,rfl⟩

theorem irreducible : NoRoot true true := by intro a; cases a <;> decide

abbrev F4 := Quadratic true true

theorem four_field : IsField F4 := isField_iff.mpr ⟨inferInstance,irreducible⟩

theorem four_conjugate : (gen : F4).conj = gen*gen ∧ (gen : F4).conj ≠ gen :=
  ⟨rfl, by decide⟩

/-- In F₄ no square root of −1 can complete a basis over F₂. -/
theorem four_not_rc : ¬ IsRCLike (scalar true true) := by
  intro h
  obtain ⟨x,⟨b,hb⟩,ht,_⟩ := isRCLike_iff.mp h
  rw [trace_char_two rfl] at ht
  change x.coeff * 1 = 0 at ht
  rw [mul_one] at ht
  rw [ht, zero_mul] at hb
  exact zero_ne_one hb

abbrev Dual := Quadratic false false

theorem nilpotent : (gen : Dual) ≠ 0 ∧ (gen : Dual)*gen = 0 :=
  ⟨by decide,rfl⟩

/-- The algebra with u² = 1 in characteristic two is the dual numbers
in the translated basis v = 1 + u. The generator is a unit here. -/
theorem translated :
    Presents (scalar false true) ⟨true,true⟩ false false ∧
      IsUnit (gen : Imaginary Bool) ∧ ¬ IsField (Imaginary Bool) :=
  ⟨(change_iff _).mpr ⟨⟨true,rfl⟩,rfl,rfl⟩,
   ⟨gen,rfl⟩, fun h => noRoot_of_isField h true rfl⟩

/-- Zero divisors already in the base. A nonzero coefficient need not
give a basis. Conversely 1 + ε works since it squares to 1. -/
theorem dual_basis :
    let e := (gen : Dual)
    let s := scalar (0 : Dual) 0
    e ≠ 0 ∧ ¬ s.HasBasis [⟨0,e⟩] ∧ s.HasBasis [⟨e,1+e⟩] := by
  refine ⟨nilpotent.1,?_,(basis_iff _).mpr ⟨1+gen,rfl⟩⟩
  intro h
  obtain ⟨d,hd⟩ := (basis_iff _).mp h
  change (gen : Dual)*d = 1 at hd
  have k := congrArg (fun x : Dual => gen*x) hd
  change (gen : Dual)*(gen*d) = gen*1 at k
  rw [← mul_assoc, nilpotent.2, zero_mul, mul_one] at k
  exact nilpotent.1 k.symm

/-- In this base t = ε has square zero without vanishing. -/
theorem disc_zero_not_identity :
    discriminant (gen : Dual) 0 = 0 ∧
      ¬ (∀ x : Quadratic (gen : Dual) 0, x.conj = x) :=
  ⟨rfl, fun h => nilpotent.1 (conj_identity_iff.mp h).2⟩

#tsumugi_inputs isField_iff []
#tsumugi_inputs unit_iff []
#tsumugi_inputs presentation [ScalarMap.HasBasis]
#tsumugi_inputs basis_iff []
#tsumugi_inputs fieldOfNoRoot []
#tsumugi_inputs isRCLike_iff []
#tsumugi_check four_field []
#tsumugi_check dual_basis []
#tsumugi_check four_not_rc []
#tsumugi_check translated []
#tsumugi_check disc_zero_not_identity []

end TsumugiTest.Quadratic

open Lean

-- Stronger local budget than the repository-wide shared limit. Include
-- private helpers, generated declarations and declarations outside the namespace.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut names := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`Tsumugi.Algebra.Quadratic).isPrefixOf m then
      for c in data.constNames do names := names.push c
  if names.isEmpty then throwError "Quadratic audit has no targets"
  let idx ← ofExcept (TsumugiTactic.Dependencies.index env names)
  for c in names do
    let deps ← ofExcept (idx.get c)
    unless deps.isEmpty && (← collectAxioms c).isEmpty do
      throwError "Quadratic declaration {c} exceeds its empty axiom budget: {deps}"
  logInfo m!"Quadratic audit: {names.size} declarations, no axioms."
