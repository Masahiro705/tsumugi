# Tsumugi · 紬

A mathematics library in Lean 4.37.1 with no Mathlib or external package
dependency. The aim is to share proofs across different assumptions about
choice, classical reasoning and determinacy.

[日本語の入門と設計方針](docs/Guide.ja.md) · [Recursion](docs/Recursion.md) · [Examples](TsumugiTest/Applications.lean) · [Contributing](CONTRIBUTING.md)

## Start here

Install [Elan](https://github.com/leanprover/elan) and run `lake build`.
The default build includes the tests. To check that every source file is
covered and replay the compiled declarations through Lean’s kernel, run
`sh scripts/check.sh` (Python 3 standard library is used for documentation checks).

```lean
import Tsumugi

open Tsumugi

-- A unique preimage gives an inverse with a certificate.
example {α β : Type} (uc : UniqueChoice.{0}) (f : α → β)
    (h : ∀ b, HasUnique fun a => f a = b) (b : β) :
    f (uc.chooseFn h b) = b :=
  uc.chooseFn_spec h b

-- A proof of dependent choice suffices for countable choice.
example (dc : DC.{0}) : CountableChoice.{0} := dc.toCountableChoice

#check Tsumugi.WellFounded.fix_eq
#print axioms Tsumugi.WellFounded.fix_eq
```

Every standalone `lean`/`lean4` fenced example in this README, `CONTRIBUTING.md`, and `docs/` is also compiled in CI. For mathematical claims about a theorem’s type, use a typed `example` (not just `#check`); this catches changes in required arguments. Prose, including claims of mathematical minimality, still requires review.

The type of `fix_eq` asks for a unique selector. Its axiom report contains
`Quot.sound` because of function extensionality. Inspect both the signature
and the report to learn what a proof uses.

## Choose an import

| Import | Contents |
| --- | --- |
| [Tsumugi](Tsumugi.lean) | Shared logic, least natural witnesses and well-founded recursion |
| [Tsumugi.Tactic](Tsumugi/Tactic.lean) | Checked proof search, explicit logical inputs and [dependency diagnostics (日本語)](docs/Tactics.ja.md) |
| [Tsumugi.Logic](Tsumugi/Logic.lean) | Definitions of principles and proved implications |
| [Tsumugi.Topology.Baire](Tsumugi/Topology/Baire.lean) | Exactly when closure in Baire space is witnessed by sequences |
| [Tsumugi.Game](Tsumugi/Game.lean) | Games on natural numbers, finite horizons, countable choice and the obstruction to full determinacy |
| [Tsumugi.SetTheory](Tsumugi/SetTheory.lean) | Relativized formulas, ZF schemas, constructible levels and games in V and L(ℝ) |
| [Tsumugi.Logic.Classical](Tsumugi/Logic/Classical.lean) | Opt-in implementations from standard Lean choice |
| [Tsumugi.Game.Classical](Tsumugi/Game/Classical.lean) | Standard Lean witnesses of failure of full determinacy |
| [Tsumugi.Order.AccRec](Tsumugi/Order/AccRec.lean) | Direct accessibility recursion for comparison on the pinned toolchain |

The mathematical library declares no new axioms and installs no global
classical instances. Shared modules permit only `propext` and `Quot.sound`
as transitive axioms. Both classical adapters may also use `Classical.choice`.
This is a checked property of declarations. The underlying Lean environment
still provides its usual axioms.

## Check a proof as you write it

```lean
import Tsumugi.Tactic
open Tsumugi

theorem eliminateDoubleNegation (em : EM) (P : Prop) : ¬ ¬ P ↔ P := by
  ts_with_decidable P using em
  ts_auto

#tsumugi_check eliminateDoubleNegation []
```

Here the explicit input `em` supplies a decision inside a proof. The empty
list checks that the finished declaration uses no axiom constants.
Use `ts_guard (…)` on each candidate inside `first`, then `#tsumugi_audit`
on a declaration to locate an unexpected dependency. The optional tactic
implementation can use Lean's elaborator, including choice. The [same
mathematical bound](TsumugiTest/Policy.lean) still applies to all shared
proofs it generates. [Examples](TsumugiTest/Tactic.lean) · [Boundaries](TsumugiTest/TacticBoundary.lean)

## One result, two proofs

In a request game the first player names a natural number. The second writes
an infinite sequence answering that request. An application can ask for
determinacy of these games alone.

```lean
import Tsumugi.Game

open Tsumugi Tsumugi.Game

example (ac : AC.{0,0}) : DetOn Requests := detOnRequestsOfAC ac
example (ad : AD) : DetOn Requests := ad.detOn Requests

example (em : EM) (det : DetOn Requests) : CountableChoiceBaire :=
  (detOnRequests_iff em).mp det

#check requestsBoundary
#print axioms Game.incompatible
```

With excluded middle, `DetOn Requests` is equivalent to countable choice
for subsets of Baire space. The proof works for genuinely infinite games.
For games settled by a uniform finite number of moves, `solveFinite` builds
a certified strategy by taking the least winning move using UC and EM.

For a topological application, [closure by sequences](Tsumugi/Topology/Baire/Basic.lean)
in Baire space is equivalent to the same choice principle. The [reverse
implication](Tsumugi/Topology/Baire.lean) needs only the property at the zero
sequence. Neither direction requires EM. The common statement lives in
[Data/Baire.lean](Tsumugi/Data/Baire.lean) so topology and games can be
imported independently.

Full `AD` quantifies over **all** payoffs on the ambient plays. A section
of [one quotient](Tsumugi/Game/Tail.lean) already produces an undetermined
game. Thus `AC.{0,0} → ¬ AD`. In standard Lean the hypothesis `AD` is
refutable. The conditional proofs are audited without general choice.
They do not construct a model of AD or establish relative consistency.

## ZFC in V and determinacy in L(ℝ)

[Worlds](Tsumugi/SetTheory/Worlds.lean) lets one proof use both domains of
the same membership relation. A play and a strategy each have a real code.
A payoff requires a set of real codes, and the two domains can disagree
about which sets exist.

```lean
import Tsumugi.SetTheory

open Tsumugi.SetTheory Tsumugi.Game
universe u
variable {U : Type u} {E : MembershipRel U} {wf : _root_.WellFounded E} {c : BaireCode E}

example (w : Worlds E wf c) (a : U) (ha : LReal E wf c a) (sub : Subset E a c.space) :
    Determined (payoff E c.real a) :=
  w.detOn _ ⟨a, ha, sub, rfl⟩

example (w : Worlds E wf c) :
    InternalAC E (UniverseClass U) ∧ ¬ InternalAC E (LReal E wf c) :=
  ⟨w.outer.ac, w.notAC⟩

#check Worlds.sharedPartition
#check Worlds.powerGap
#print axioms Worlds.powerGap
```

The outer choice set yields an undetermined payoff **represented by an
outer set**. Both the choice set and the payoff must be absent from L(ℝ).
The construction uses formulas for a partition of reals and for the payoff.

The results are conditional on a well-founded presentation with standard
Baire codes. The inner class is computed by transfinite recursion.
`Worlds` assumes the two theories. `Worlds.ofReflection` derives inner ZF
from additional hypotheses on levels, bounds and reflection. Inner AD
remains an input. No existence or consistency theorem is claimed.

[日本語の解説と仮定一覧](docs/InnerModels.ja.md) · [Checked examples](TsumugiTest/SetTheory.lean)

## Where to read the proofs

| Question | Source |
| --- | --- |
| What is the difference between a selector and a proposition? | [Principles](Tsumugi/Logic/Principles.lean), [Choice](Tsumugi/Logic/Choice.lean) |
| Why keep a path in `Prop`? | [Dependent choice](Tsumugi/Logic/DependentChoice.lean) |
| How do quotients give extensionality? | [Quotient](Tsumugi/Logic/Quotient.lean) |
| Why does choosing from subsets of two points imply EM? | [Diaconescu](Tsumugi/Logic/Diaconescu.lean) |
| How do I use EM without general choice? | [Excluded middle](Tsumugi/Logic/ExcludedMiddle.lean), [Least witnesses](Tsumugi/Data/Nat/Least.lean) |
| Where can AC and restricted determinacy meet? | [Compatibility](Tsumugi/Game/Compatibility.lean), [Request games](Tsumugi/Game/CountableChoice.lean) |
| Which declarations are audited? | [Module policy](TsumugiTest/Policy.lean), [Exact checks](TsumugiTest/Axioms.lean) |
