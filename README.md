# Tsumugi · 紬

Tsumugi is a mathematics library project built from the ground up in Lean 4. Its first goal is to make the assumptions behind a definition or theorem easy to inspect.

## First example

Suppose that for each input there is a unique output. What does it take to turn this fact into a function? What changes if we only need the output inside the proof of another proposition?

The initial milestone is to work through these questions for well-founded recursion. The plan is to prove the induction principle for propositions, construct a data-valued recursor with unique choice supplied as a parameter, and prove its recursion equation.

## Design

- Build on Lean 4 without a Mathlib dependency.
- Introduce unique choice, excluded middle and propositional choice as separate parameters where needed.
- For each central theorem, display both the statement with its parameters and the axiom dependencies reported by Lean.
- Keep examples that instantiate these parameters with classical principles separate from the underlying constructions.

An axiom report describes a particular Lean declaration. A claim of logical necessity would require a separate mathematical argument.

## Planned modules

| Module | Scope |
| --- | --- |
| `Tsumugi.Logic.UniqueChoice` | An interface for extracting a value from a nonempty subsingleton |
| `Tsumugi.Logic.ExcludedMiddle` | Case splits within proofs |
| `Tsumugi.Logic.Choice` | Existence of choice functions |
| `Tsumugi.Order.WellFounded` | Induction, recursion and the recursion equation |
| `TsumugiTest.Axioms` | Regression checks for selected declarations |

**Status** — Design stage. Module names describe the proposed layout.
