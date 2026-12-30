import TsumugiTactic.Semantics.Notation
import TsumugiTactic.Chain
import TsumugiTactic.Logic

/-! Proof search with individually checked candidates. -/

namespace TsumugiTactic

/-- Try cheap, direct proofs first, then bounded logical search and simplification.
Each candidate must close the goal within the shared policy. -/
macro "ts_auto" : tactic =>
  `(tactic| first
    | ts_guard (assumption)
    | ts_guard (rfl)
    | ts_guard (ts_chain)
    | ts_guard (exact Decidable.em _)
    | ts_guard (exact Decidable.not_not)
    | ts_guard (apply Decidable.byContradiction; assumption)
    | ts_guard (decide)
    | ts_guard (solve_by_elim (maxDepth := 4) only [*, And.intro, Or.inl, Or.inr, Iff.intro,
        And.left, And.right, False.elim, True.intro])
    | ts_guard (simp)
    | fail "ts_auto failed. Try ts_cases or supply an explicit lemma inside ts_guard.")

/-- Try a caller-specified local set of lemmas before the default search.
This does not register or modify any global simplification rules. -/
macro "ts_auto " "[" hs:term,+ "]" : tactic =>
  `(tactic| first
    | ts_guard (solve_by_elim (maxDepth := 4) only [*, $[$hs:term],*])
    | ts_guard (simp only [$[$hs:term],*])
    | ts_auto)

end TsumugiTactic
