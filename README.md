# Tsumugi · 紬

A mathematics library in Lean 4.37.1 with no Mathlib or external package
dependency. The aim is to share proofs across different assumptions about
choice, classical reasoning and determinacy.

[日本語の入門](docs/Guide.ja.md) · [旧 API からの移行](docs/Compatibility.ja.md) · [不動点と無限経路](docs/Order.ja.md) · [正則性・集合帰納法と排中律](docs/Foundations.ja.md) · [基礎群論と Sylow の定理](docs/Group.ja.md) · [数と線形代数](docs/LinearAlgebra.ja.md) · [実解析・複素解析](docs/Analysis.ja.md) · [実型・複素型のスカラー](docs/RCLike.ja.md) · [定義域と引数順](docs/Definitions.ja.md) · [数値・記法・仕様の監査](docs/Semantics.ja.md) · [Recursion](docs/Recursion.md) · [Examples](TsumugiTest/Applications.lean) · [Contributing](CONTRIBUTING.md)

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
| [Tsumugi.Compat](Tsumugi/Compat.lean) | [Optional views of older signatures](docs/Compatibility.ja.md) for linear independence, equal dimensions, real/complex scalars and ZF |
| [Tsumugi.Audit](Tsumugi/Audit.lean) | All proof rules for checking the logical consequences of inputs, without classical adapters |
| [Tsumugi.SetTheory.Constructive](Tsumugi/SetTheory/Constructive.lean) | Set induction, IZF and CZF, with derived Replacement |
| [Tsumugi.Logic](Tsumugi/Logic.lean) | Definitions of principles and proved implications |
| [Tsumugi.Data.PartialMap](Tsumugi/Data/PartialMap.lean) | Operations with a domain, certified evaluation and optional results when decidable |
| [Tsumugi.Data.Division](Tsumugi/Data/Division.lean) | Euclidean quotient/remainder and exact division on natural numbers and integers, with proofs or optional values |
| [Tsumugi.Algebra](Tsumugi/Algebra.lean) | Partial arithmetic, rational and Gaussian rational fields, located real and complex rings, domain-checked inverses and square roots, finite sums |
| [Tsumugi.Group](Tsumugi/Group.lean) | [Groups and actions](docs/Group.ja.md), quotient groups, all three isomorphism theorems, subgroup correspondence, Cayley, conjugacy, class equation, Cauchy and finite Sylow theory |
| [Tsumugi.Analysis](Tsumugi/Analysis.lean) | [Limits and completeness](docs/Analysis.ja.md), monotone convergence, intermediate values, series, real and complex derivatives, tagged Riemann integration and the fundamental theorem |
| [Tsumugi.Algebra.Quadratic](Tsumugi/Algebra/Quadratic.lean) | [Monic quadratic algebras](docs/Quadratic.ja.md), changes of generator and scalars, field criterion, idempotent classification of automorphisms, compatibility with AdjoinI |
| [Tsumugi.RCLike](Tsumugi/RCLike.lean) | [Classification by products of imaginary directions](docs/RCLike.ja.md), Hermitian forms, frame-independent conjugation, exact coordinate-change and [finite-ring rigidity](docs/FiniteRigid.ja.md), partial lengths and dual maps |
| [Tsumugi.Linear](Tsumugi/Linear.lean) | Bases, quotients, linear maps, matrices, exact solvers, rank, determinants, eigenspaces and orthogonalization |
| [Tsumugi.Topology.Baire](Tsumugi/Topology/Baire.lean) | Exactly when closure in Baire space is witnessed by sequences |
| [Tsumugi.Game](Tsumugi/Game.lean) | Games on natural numbers, finite horizons, countable choice and the obstruction to full determinacy |
| [Tsumugi.SetTheory](Tsumugi/SetTheory.lean) | Relativized formulas, ZF schemas, constructible levels and games in V and L(ℝ) |
| [Tsumugi.Logic.Classical](Tsumugi/Logic/Classical.lean) | Opt-in implementations from standard Lean choice |
| [Tsumugi.Game.Classical](Tsumugi/Game/Classical.lean) | Standard Lean witnesses of failure of full determinacy |
| [Tsumugi.Order](Tsumugi/Order.lean) | [Knaster–Tarski and Kleene iteration](docs/Order.ja.md), induction, coinduction, accessibility, infinite paths and exact choice principles |
| [Tsumugi.Order.AccRec](Tsumugi/Order/AccRec.lean) | Direct accessibility recursion for comparison on the pinned toolchain |
| [Tsumugi.Order.AccGraph](Tsumugi/Order/AccGraph.lean) | The exact domain of the recursion graph and agreement of both implementations |

The mathematical library declares no new axioms and installs no global
classical instances. Shared modules permit only `propext` and `Quot.sound`
as transitive axioms. Both classical adapters may also use `Classical.choice`.
This is a checked property of declarations. The underlying Lean environment
still provides its usual axioms.

## Prove Sylow existence and compute a subgroup

Use `HasOrder G n` to reason from a finite cardinality in `Prop`. With
a duplicate-free `Listing G` and decidable equality, `Listing.sylow` can
also return an actual subgroup with its certificate. It filters elements
by the necessary power condition and stops at the first subgroup.
`Listing.sylow_eq_head?` proves agreement with the previous enumeration,
including the order in which ties are resolved. The worst case remains
exponential. [Run the comparison](scripts/BenchSylow.lean) on a group of order 18.

```lean
import Tsumugi.Group

open Tsumugi

example {G : Type} [Group G] {n p : Nat} (hp : Prime p) (g : HasOrder G n) :
    ∃ P : Subgroup G, P.IsSylow p :=
  Subgroup.sylow_exists hp g

example {G : Type} [Group G] [DecidableEq G] (c : Listing G)
    (g : c.values.length = 6) : {P : Subgroup G // P.IsSylow 2} :=
  c.sylow (a := 1) (m := 3) (by decide) g (by decide)
```

The [triangle example](TsumugiTest/Group.lean) checks the two Sylow
counts in S₃ and identifies the computed subgroups. The
[guide](docs/Group.ja.md) explains the subset proof, its logical inputs,
and why requiring every normal subgroup of a nontrivial finite group to
admit a finite enumeration would already imply excluded middle.

## Distinguish a zero derivative from a missing one

```lean
import Tsumugi.Analysis
open Tsumugi

example (z : Complex) : (Complex.deriv (fun w => w*w)).Graph z (z+z) :=
  Complex.deriv_graph.mpr (hasDerivAt_square z)

example (z : Complex) : ¬ (Complex.deriv AdjoinI.conj).Defined z :=
  Complex.conj_undefined z
```

The real numbers are located Dedekind cuts. A rational separation from
zero suffices to invert a real number. A local field instance can also be
obtained from explicit excluded middle. Cauchy limits, the rules of
differentiation and the integral construction use no such instance.
A uniformly continuous real function on a nondegenerate closed interval
has an integral primitive with the expected relative derivative, including
at the endpoints. See the [boundary tests](TsumugiTest/Analysis.lean).

## Compute with matrices and prove what the result means

```lean
import Tsumugi.Linear
open Tsumugi

example {K : Type} [CommRing K] [IsField K] {n : Nat} (A : Matrix K n n) :
    A.det ≠ 0 ↔ ∃ B, Matrix.IsInverse A B :=
  Matrix.det_ne_zero_iff A

def singular : Matrix Rational 2 2 := Matrix.two 1 1 1 1
example : singular.inverse? = none := by decide
example : (singular.solve? (fun _ => 1)).isSome := by decide
example : singular.rank = 1 := by decide
```

For a proved basis in a finite coordinate space over a field with decidable
equality, `Subspace.IsBasis.coordinates?` computes the unique coefficient
tuple by elimination, returning `none` outside the subspace.
`computedCoordinates` exposes the same result as a partial map without
requiring unique choice. The abstract semiring-level coordinate theorem
and its explicit unique-choice API remain unchanged.

Linear independence means uniqueness of the entire coefficient tuple over
any semiring. Over a nontrivial commutative semiring, every injective
linear map from an m-coordinate space to an n-coordinate space has m ≤ n.
The [proof](Tsumugi/Linear/StrongRankCondition.lean) pairs two inputs and
eliminates a row without determinants, division, additive cancellation or
excluded middle. Both the pointwise theorem and uniqueness of basis length
have empty axiom lists.

```lean
import Tsumugi.Linear.Matrix.FreeRank
open Tsumugi

example {R : Type} [CommSemiring R] [NontrivialSemiring R]
    {m n : Nat} {A : Matrix R n m} (h : Function.Injective A.act) : m ≤ n :=
  Matrix.cols_le_rows_of_injective h

example {R : Type} [CommSemiring R] {n : Nat} {A B : Matrix R n n}
    (h : Matrix.mul A B = Matrix.identity R n) :
    Matrix.mul B A = Matrix.identity R n :=
  Matrix.mul_eq_identity_comm h
```

For results that use a field, three levels keep the assumptions explicit.

1. `[CommRing K] [IsField K]` gives the field laws in `Prop`. It suffices for
   the determinant criterion and the equivalence of injectivity and
   surjectivity in equal finite dimensions.
2. `[Field K]` supplies an inverse operation on nonzero inputs.
   `IsField.toField K uc` builds one with explicit unique choice.
3. `[Field K] [DecidableEq K]` supports branching algorithms such as
   elimination and computation of rank.

Over a field, a disjunction about zero in `Prop` suffices for existence of finite matrix
ranks. For arbitrary subspaces, even finite dimensionality of every subspace
of the line is equivalent to excluded middle. With bases already given,
rank-nullity works over every nontrivial commutative ring. Over a
nontrivial commutative semiring, it suffices that addition in the domain
is cancellative and the map is k-normal. The map sending a pair of
natural numbers to their sum illustrates why extra hypotheses matter.
See the [counterexamples](TsumugiTest/SemiringMaps.lean).

See the [Japanese guide](docs/LinearAlgebra.ja.md) and the
[theorem-by-theorem assumptions audit](docs/LinearAssumptions.ja.md).
Run `lake build TsumugiTest.LinearAlgebra` for regression tests and
`sh scripts/check.sh` for the full audit.

## Check a proof as you write it

```lean
import Tsumugi.Tactic
open Tsumugi

theorem eliminateDoubleNegation (em : EM) (P : Prop) : ¬ ¬ P ↔ P := by
  ts_with_decidable P using em
  ts_auto

#tsumugi_check eliminateDoubleNegation []
#tsumugi_inputs eliminateDoubleNegation [EM]
#tsumugi_audit eliminateDoubleNegation
```

Here the explicit input `em` supplies a decision inside a proof. The empty
list requires no axiom constants, alongside the numeric checks. The
second check records recognized principles in the outer binder types,
in order. Keep a typed example for the full signature. Neither check
establishes the necessity of an assumption.

Run these checks in a file without a `module` header so private imports
are available. The [audit](TsumugiTactic/Dependencies.lean) follows checked
types, bodies and constructors, including cycles. It reports a path for
each axiom. The library policy also compares these results with Lean's
own summaries. Run `sh scripts/check.sh` to generate `.lake/axioms.tsv`.

Use `ts_guard (…)` on each candidate inside `first`, then `#tsumugi_audit`
on a declaration to locate an unexpected dependency. The optional tactic
implementation can use Lean's elaborator, including choice. The [same
mathematical bound](TsumugiTest/Policy.lean) still applies to all shared
proofs it generates. [Examples](TsumugiTest/Tactic.lean) · [Boundaries](TsumugiTest/TacticBoundary.lean)

## Check what a statement says

A local instance can make both digits in `(1 : Nat) = 0` denote 37. Its proof
by reflexivity needs no axioms. The two forms of `#tsumugi_check` and the
`ts_guard` tactics now also check supported Nat and Int interpretations.
Use `#tsumugi_axioms name []` for an exact axiom-only check.

```lean
import Tsumugi.Tactic

def intended : Prop := ∀ n : Nat, n + 0 = n
theorem addZero (n : Nat) : n + 0 = n := by ts_guard! (rfl)
#tsumugi_audit_full addZero : intended

section
  local instance : OfNat Nat 0 := ⟨37⟩
  local instance : OfNat Nat 1 := ⟨37⟩
  theorem misleading : (1 : Nat) = 0 := rfl
end

#tsumugi_axioms misleading []
#tsumugi_audit misleading
/-- error: misleading (type) [TS-NUM mismatch] Nat literal 1 denotes 37 -/
#guard_msgs (substring := true) in
#tsumugi_check misleading []
```

Use `set_option tsumugi.checkNotation true` in a source file to check digit
tokens during elaboration, including anonymous examples and digit-like
Unicode notation. A compiled declaration alone cannot recover every spelling.
`#tsumugi_matches theoremName specName` checks conversion of the whole
proposition against a reviewed definition. `#tsumugi_equiv theoremName
specName using bridgeName` accepts a separate proof of equivalence. None of
these determines whether the reference definition captures human intent.
The audit also reports `TS-LOSS` for verified nonexact standard Nat/Int
division and truncated Nat subtraction on closed inputs. These are advisory
observations, not proof failures. Use the exact division API when a
nonzero divisor and a zero remainder are part of the mathematical domain.
See [scope, diagnostics and examples](docs/Semantics.ja.md).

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

For a single game, `determined_request_iff` gives a characterization
without excluded middle. Either some request has no answer, or a single
function supplies answers satisfying double-negated membership. For
inhabited rows, `chooseOfDeterminedStable` only needs stability of that
relation to turn these into witnesses.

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

## Which logic follows from the inputs?

`ZF.logic` has no axiom constants in its proof. It derives excluded middle
for **internal formulas** from regularity, separation, pairing and the
empty set. The constructive structures use set induction. When migrating a
`ZF` constructor, remove the former first field `logic`. Reading `z.logic`
still works.

```lean
import Tsumugi.Audit
open Tsumugi Tsumugi.SetTheory

#tsumugi_check ZF.logic []
#tsumugi_consequences IZF.replacement []
#tsumugi_consequences ZF.logic [FormulaEM, BoundedFormulaEM]
#tsumugi_consequences Worlds.powerGap [LPO, FormulaEM, BoundedFormulaEM]
```

The last line also detects a consequence for external binary sequences.
The model represents every external play. Two bounded tests on the codes
suffice for LPO. Use `#tsumugi_audit` to see the proof terms.
The checker follows conjunctions and chains of rules to a fixed point.
With full Separation, one internal membership is enough to turn bounded
excluded middle into `FormulaEM`. The corresponding test for arbitrary
Lean propositions uses a bridge such as external Separation.
An empty report only describes the [registered rules](TsumugiTactic/Consequences.lean).
See [the proofs and limits of the check](docs/Foundations.ja.md).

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
`Worlds` assumes the two theories. `Worlds.ofLevelDefinition` derives
inner ZF given a uniform first-order definition of stage membership and
reflection for graphs. It proves stage representation and subset bounds
without a separate external EM argument. Inner AD remains an input.
Use `InternalADIn` to test inclusion of payoff sets inside the given
domain. On transitive domains it agrees with `InternalAD`. No existence
or consistency theorem is claimed.

[日本語の解説と仮定一覧](docs/InnerModels.ja.md) · [Checked examples](TsumugiTest/SetTheory.lean)

## Where to read the proofs

| Question | Source |
| --- | --- |
| What is the difference between a selector and a proposition? | [Principles](Tsumugi/Logic/Principles.lean), [Choice](Tsumugi/Logic/Choice.lean) |
| When does liveness imply the existence of an infinite path? | [Dependent choice and path data](Tsumugi/Order/Paths.lean), [accessibility](Tsumugi/Order/Accessibility.lean), [finite tests and LPO](Tsumugi/Order/Stopping.lean) |
| Why keep a path in `Prop`? | [Dependent choice](Tsumugi/Logic/DependentChoice.lean) |
| How do quotients give extensionality? | [Quotient](Tsumugi/Logic/Quotient.lean) |
| Why does choosing from subsets of two points imply EM? | [Diaconescu](Tsumugi/Logic/Diaconescu.lean) |
| How do I use EM without general choice? | [Excluded middle](Tsumugi/Logic/ExcludedMiddle.lean), [Least witnesses](Tsumugi/Data/Nat/Least.lean) |
| Where can AC and restricted determinacy meet? | [Compatibility](Tsumugi/Game/Compatibility.lean), [Request games](Tsumugi/Game/CountableChoice.lean) |
| Why does the subset action produce a subgroup of each prime power order dividing the group order? | [Binomial arithmetic](Tsumugi/Group/Prime.lean), [Existence](Tsumugi/Group/SylowExistence.lean), [Counting](Tsumugi/Group/Sylow.lean) |
| Which declarations are audited? | [Module policy](TsumugiTest/Policy.lean), [Exact checks](TsumugiTest/Axioms.lean) |
