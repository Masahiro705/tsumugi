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
