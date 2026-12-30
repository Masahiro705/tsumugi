# Adding mathematics to Tsumugi

[日本語ガイド](docs/Guide.ja.md) · [定義と境界例](docs/Definitions.ja.md) · [Proof examples](TsumugiTest/Applications.lean)

## Write the statement first

1. Identify the data already given. A basis, an inverse, or a local decision procedure may suffice.
2. Distinguish existence in `Prop` from an operation returning a value in `Type`. Prefer a witness with a proof when the user needs to compute with the result.
3. If an additional assumption is needed, give it a name and take it as an explicit argument. Use a specific relation, space or family of payoffs when possible. A theorem using a stronger assumption can supply this input later.
4. If uniqueness is available, prove it. When a definition depends on a selector, check whether its value is independent of the selector. See [well-founded recursion](docs/Recursion.md).
5. Specify the domain, indexing convention and argument order. Test an undefined input separately from a valid zero. [PartialMap](Tsumugi/Data/PartialMap.lean) takes the input before the domain proof. Its graph works even without decidability.
6. Use `#tsumugi_audit` in a file without a `module` header. Inspect the explicit and implicit inputs and the paths through types and bodies. Necessity requires a mathematical argument.
7. Fix important claims in a reviewed `def spec : Prop := ...` before
   changing local notation or instances. Use `#tsumugi_audit_full result : spec`
   to check the statement and the numeric conventions on both sides.
   Check original notation with `set_option tsumugi.checkNotation true` in a
   tactic client. See [semantic checks](docs/Semantics.ja.md).

For conditional results, distinguish the axiom budget from the strength of
the hypotheses. Import `Tsumugi.Audit` in a test and use
`#tsumugi_consequences` to pin the consequences found by the current rules.
Keep a negative case with a weaker or unrelated premise. See
[the foundations tests](TsumugiTest/Foundations.lean).

## Preserve existing proofs

Before replacing a public definition or changing arguments, capture a small
client using the old constructors, argument order or elimination pattern in
[Compatibility.lean](TsumugiTest/Compatibility.lean). Keep the weaker current
hypotheses in the main API. Put any necessary conversions under
[Tsumugi.Compat](Tsumugi/Compat.lean) and document the [migration](docs/Compatibility.ja.md).
Check the old and current forms independently, including their axiom sets.

## Choose a module

| Location | What belongs here |
| --- | --- |
| `Tsumugi/Logic` | General principles and implications independent of the application |
| `Tsumugi/Data`, `Tsumugi/Order` | Reusable constructions on concrete types and relations |
| `Tsumugi/<Subject>` | Definitions and theorems for one mathematical field |
| `Tsumugi/<Subject>.lean` | A short public import list for that field |
| `TsumugiTactic` | Optional metaprograms only. Put mathematical lemmas under `Tsumugi` so they receive the shared audit. |
| `TsumugiTest` | Examples, comparisons of implementations and checks |

Keep `import Tsumugi` small. Import only the modules a proof uses. A new subject can have its own entry point without changing `Tsumugi.lean`. Put shared statements below the subjects that use them. For example, [Baire space](Tsumugi/Data/Baire.lean) is available to [topology](Tsumugi/Topology/Baire/Basic.lean) and [games](Tsumugi/Game/CountableChoice.lean) without either importing the other.

The adapters `Tsumugi.Logic.Classical` and `Tsumugi.Game.Classical` are explicit entry points for standard Lean choice. Keep adapter imports out of shared modules, including indirect imports. Avoid global instances for logical principles. `letI := em.decidable uc P` is sufficient for a local branch if the proof already has `em` and `uc`.

## Add a tactic

Use [Tsumugi.Tactic](Tsumugi/Tactic.lean) as the public import. Keep the
default import lightweight. Place positive examples in
[Tactic.lean](TsumugiTest/Tactic.lean), which is audited as shared mathematics.
Put deliberately classical comparisons in
[TacticBoundary.lean](TsumugiTest/TacticBoundary.lean). Include an example
that must fail, and pin the axioms of the successful alternative. Each
`ts_guard` checks one focused goal. The final declaration check also sees
the enclosing proof and its signature.

## Add a test and run the checks

- Import a new public entry point in [Targets.lean](TsumugiTest/Targets.lean) if it is not already reachable. Keep this module free of test assertions. The [policy](TsumugiTest/Policy.lean) and version report use the same roots. They visit library declarations by defining module, including private and generated names.
- Put examples in [Applications.lean](TsumugiTest/Applications.lean) or import a new test module in [TsumugiTest.lean](TsumugiTest.lean). Include the boundary case, such as the empty prefix or a zero-step game.
- Record the expected transitive axioms of important declarations in [Axioms.lean](TsumugiTest/Axioms.lean). Include the test module there if one of its names is being checked.
- Pin recognized outer input heads with `#tsumugi_inputs` in [Audit.lean](TsumugiTest/Audit.lean). Preserve order and repetitions. Test the entire signature independently, including any conditions on the supplied relation.
- Write standalone `lean` or `lean4` fenced examples in `README.md`, `CONTRIBUTING.md` and `docs/**/*.md`. Each is compiled separately with the project toolchain and warnings as errors. Use a fully typed `example : ExpectedType := @theoremName` to document an important theorem’s signature, including its explicit hypotheses; `#check` alone cannot detect a changed signature. Review mathematical prose and axiom claims separately (a typecheck is not a proof of minimality).
- Run `sh scripts/check.sh` from the project root (requires Python 3 for the documentation checker). It builds with warnings as errors, checks for files omitted from the imports, compiles the documentation examples, and replays the modules with `leanchecker`. During development, `lake build Tsumugi.Topology.Baire` or `lake test` gives a shorter feedback loop.

The replay step defaults to two Lean workers. Set `LEAN_NUM_THREADS` to choose a different limit.

The shared modules allow `propext` and `Quot.sound`. Many declarations use neither. The two adapters and the optional metaprograms also allow `Classical.choice`. Introducing a new axiom or an unfinished proof fails the library policy. The policy checks proof dependencies in this repository. It makes no claim about the consistency of an alternative mathematical universe.

Before a toolchain upgrade, save a copy of `.lake/axioms.tsv` from a passing run. Compare it with the report generated on the new version before adjusting any expectations. Investigate discrepancies with Lean's summaries, including dependencies introduced through inferred instances. See the [version check](docs/Tactics.ja.md) for commands.
