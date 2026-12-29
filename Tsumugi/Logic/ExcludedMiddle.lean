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

/-- A decision is unique by proof irrelevance. Only its existence uses EM. -/
def decidable (em : EM) (uc : UniqueChoice.{0}) (P : Prop) : Decidable P :=
  uc.select inferInstance
    ((em P).elim (fun h => ⟨isTrue h⟩) (fun h => ⟨isFalse h⟩))

/-- A local fallback for a type without computational equality. -/
def decidableEq (em : EM) (uc : UniqueChoice.{0}) (α : Sort u) : DecidableEq α :=
  fun x y => em.decidable uc (x = y)

end Tsumugi.EM
