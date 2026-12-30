import Tsumugi.Logic.Choice
import Tsumugi.Logic.ExcludedMiddle
import Tsumugi.Logic.Quotient

/-!
# The two-point argument for excluded middle

We select simultaneously from all inhabited subsets of one fixed `Bool`.
Arbitrary predicates on that finite carrier need not be decidable.
-/

namespace Tsumugi

universe u v

abbrev BoolSubset := {U : Bool → Prop // ∃ b, U b}

/-- Membership in the chosen subset, uniformly in the subset. -/
def BoolChoice : Prop := ∃ c : BoolSubset → Bool, ∀ S : BoolSubset, S.val (c S)

theorem AC.boolChoice (ac : AC.{0,0}) : BoolChoice :=
  ac.select (X := fun _ : BoolSubset => Bool) (R := fun S => S.val) (fun S => S.property)

/-- Under P, the two subsets coincide, so their selected values must agree. -/
theorem BoolChoice.toEM (sel : BoolChoice) : EM := by
  obtain ⟨c, hc⟩ := sel
  intro P
  let U : BoolSubset := ⟨fun b => b = false ∨ P, false, Or.inl rfl⟩
  let V : BoolSubset := ⟨fun b => b = true ∨ P, true, Or.inl rfl⟩
  have eq (h : P) : U = V :=
    Subtype.ext (predicateExt fun _ => ⟨fun _ => Or.inr h, fun _ => Or.inr h⟩)
  cases hc U with
  | inr hp => exact Or.inl hp
  | inl a =>
    cases hc V with
    | inr hp => exact Or.inl hp
    | inl b =>
      right
      intro hp
      have bad : false = true := a.symm.trans ((congrArg c (eq hp)).trans b)
      cases bad

/-- Lifting the two-point family prevents a universe mismatch from hiding EM. -/
theorem AC.toEMAt (ac : AC.{u,v}) : EM := by
  apply BoolChoice.toEM
  have h (S : ULift.{u} BoolSubset) : ∃ b : ULift.{v} Bool, S.down.val b.down := by
    obtain ⟨b, hb⟩ := S.down.property
    exact ⟨⟨b⟩, hb⟩
  obtain ⟨f, hf⟩ := ac.select (X := fun _ : ULift.{u} BoolSubset => ULift.{v} Bool)
    (R := fun S b => S.down.val b.down) h
  exact ⟨fun S => (f ⟨S⟩).down, fun S => hf ⟨S⟩⟩

theorem AC.toEM (ac : AC.{0,0}) : EM := ac.boolChoice.toEM

/-- Prefer false whenever it is available. -/
theorem EM.boolChoice (em : EM) (uc : UniqueChoice.{0}) : BoolChoice := by
  let f (S : BoolSubset) := @ite Bool (S.val false) (em.decidable uc _) false true
  refine ⟨f, fun S => ?_⟩
  letI := em.decidable uc (S.val false)
  by_cases h : S.val false
  · have e : f S = false := ite_eq_left h
    exact e.symm ▸ h
  · have e : f S = true := ite_eq_right h
    rw [e]
    obtain ⟨b, hb⟩ := S.property
    cases b with
    | false => exact False.elim (h hb)
    | true => exact hb

theorem boolChoice_iff_em (uc : UniqueChoice.{0}) : BoolChoice ↔ EM :=
  ⟨BoolChoice.toEM, fun em => em.boolChoice uc⟩

end Tsumugi
