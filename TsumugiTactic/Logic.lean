import TsumugiTactic.Audit
import Tsumugi.Logic.ExcludedMiddle

/-!
# Logical tactics with explicit inputs

The default branches ask for a checked local decision. Supplying `using em`
permits elimination of a disjunction into a proposition. Data-valued choices
require an explicit unique selector and a proof of uniqueness.
-/

namespace TsumugiTactic

/-- Use the available decision. Do not silently accept a classical fallback. -/
macro "ts_cases " h:ident " : " p:term : tactic =>
  `(tactic| refine @Decidable.byCases $p _ (by ts_guard (exact inferInstance))
    (fun $h:ident => ?_) (fun $h:ident => ?_))

/-- Split a propositional goal using the supplied excluded middle. -/
macro "ts_cases " h:ident " : " p:term " using " em:term : tactic =>
  `(tactic| rcases (show Tsumugi.EM from $em) $p with $h:ident | $h:ident)

/-- Prove a decidable proposition by contradiction. -/
macro "ts_contra " h:ident : tactic =>
  `(tactic| refine @Decidable.byContradiction _ (by ts_guard (exact inferInstance))
    (fun $h:ident => ?_))

/-- Prove a proposition by contradiction using the supplied excluded middle. -/
macro "ts_contra " h:ident " using " em:term : tactic =>
  `(tactic| refine Tsumugi.EM.byContradiction $em (fun $h:ident => ?_))

/-- Introduce a decision for this proposition only, in a proof in Prop. -/
macro "ts_with_decidable " p:term " using " em:term : tactic =>
  `(tactic| (refine Tsumugi.EM.withDecidable $em $p ?_; intro decision))

/-- Give names to the unique witness and its certificate. -/
macro "ts_unique " x:ident hx:ident " from " h:term " using " uc:term : tactic =>
  `(tactic| obtain ⟨$x:ident, $hx:ident⟩ := Tsumugi.UniqueChoice.witness $uc $h)

/-- Name the dependent function of pointwise unique witnesses and its specification. -/
macro "ts_unique_fn " f:ident hf:ident " from " h:term " using " uc:term : tactic =>
  `(tactic| (
    let $f:ident := Tsumugi.UniqueChoice.chooseFn $uc $h
    have $hf:ident := Tsumugi.UniqueChoice.chooseFn_spec $uc $h))

end TsumugiTactic
