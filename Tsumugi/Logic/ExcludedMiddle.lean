import Tsumugi.Logic.Principles
import Tsumugi.Logic.UniqueChoice

/-!
# Classical reasoning without a global instance

Use `em P` for a disjunction in a proof. To branch in a definition, install
`letI := em.decidable uc P` locally. This produces no algorithm for deciding
arbitrary predicates. Use an existing decidability instance when available.
-/

namespace Tsumugi.EM

universe u

theorem byContradiction (em : EM) {P : Prop} (h : ¬ ¬ P) : P :=
  (em P).elim id (fun hn => False.elim (h hn))

/-- Borrow a local decision inside a proof. No selector is required because
the conclusion is a proposition independent of the decision. -/
theorem withDecidable (em : EM) (P : Prop) {Q : Prop} (k : Decidable P → Q) : Q :=
  (em P).elim (fun hp => k (.isTrue hp)) (fun hn => k (.isFalse hn))

/-- A decision is unique by proof irrelevance. Only its existence uses EM. -/
def decidable (em : EM) (uc : UniqueChoice.{0}) (P : Prop) : Decidable P :=
  uc.select inferInstance
    (em.withDecidable P (fun d => ⟨d⟩))

/-- A local fallback for a type without computational equality. -/
def decidableEq (em : EM) (uc : UniqueChoice.{0}) (α : Sort u) : DecidableEq α :=
  fun x y => em.decidable uc (x = y)

end Tsumugi.EM

namespace Tsumugi

theorem EM.toWEM (em : EM) : WEM := fun P => em (¬ P)

theorem EM.toLPO (em : EM) : LPO := by
  intro b
  exact (em (∃ n, b n = true)).imp_right fun no n =>
    Bool.eq_false_iff.mpr fun h => no ⟨n, h⟩

theorem em_of_double_negation (dne : ∀ P : Prop, ¬ ¬ P → P) : EM := by
  intro P
  exact dne _ fun h => h (.inr fun hp => h (.inl hp))

theorem em_of_decidable (d : ∀ P : Prop, Decidable P) : EM := fun P => @Decidable.em P (d P)

theorem em_of_decidableEqProp (d : DecidableEq Prop) : EM := by
  intro P
  cases d P True with
  | isTrue eq => exact .inl (eq.symm ▸ trivial)
  | isFalse no => exact .inr fun hp => no (propext ⟨fun _ => trivial, fun _ => hp⟩)

end Tsumugi
