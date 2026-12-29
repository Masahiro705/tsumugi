import TsumugiTest.Examples
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Axiom regression tests

Double backticks resolve the names at elaboration time. Check the entire set
for each declaration, including the absence of any additional dependencies.
An explicit argument such as `uc` belongs to the signature, not this set.
-/

open Lean Tsumugi

run_cmd do
  let check := fun (expected names : Array Name) => do
    for name in names do
      let actual ← collectAxioms name
      unless actual == expected.qsort Name.lt do
        throwError "{name}: expected {expected}, found {actual}"
  check #[] #[
    ``HasUnique, ``UniqueChoice, ``UniqueChoice.witness, ``UniqueChoice.choose,
    ``UniqueChoice.choose_spec, ``UniqueChoice.choose_eq, ``UniqueChoice.ofWitness,
    ``UniqueChoice.chooseFn, ``UniqueChoice.chooseFn_spec,
    ``Tsumugi.WellFounded.inductionProp, ``Tsumugi.WellFounded.Graph,
    ``Tsumugi.WellFounded.Graph.of_eq,
    ``AccRec.atAcc, ``AccRec.atAcc_intro, ``AccRec.fix, ``AccRec.fix_eq,
    ``TsumugiTest.inverse, ``TsumugiTest.left_inverse, ``TsumugiTest.right_inverse,
    ``TsumugiTest.lastStep]
  check #[``Quot.sound] #[
    ``Tsumugi.WellFounded.Graph.unique, ``Tsumugi.WellFounded.Graph.hasUnique,
    ``Tsumugi.WellFounded.fix, ``Tsumugi.WellFounded.fix_spec, ``Tsumugi.WellFounded.fix_eq,
    ``Tsumugi.WellFounded.fix_unique, ``Tsumugi.WellFounded.fix_independent,
    ``TsumugiTest.agrees_direct, ``TsumugiTest.last_eq]
  check #[``Classical.choice] #[``UniqueChoice.ofClassical]
  check #[``Classical.choice, ``Quot.sound] #[``TsumugiTest.agrees_standard]
