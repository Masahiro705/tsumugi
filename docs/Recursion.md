# Unique choice and well-founded recursion

## From a unique witness to a function

[UniqueChoice.lean](../Tsumugi/Logic/UniqueChoice.lean) separates two kinds of information.
A proof of `HasUnique P` establishes existence and uniqueness in `Prop`.
A value of `UniqueChoice` provides an operation that extracts an element of
a nonempty subsingleton. Apply it to the subtype of witnesses to obtain
both a value and a proof that it satisfies `P`. The converse construction is
`UniqueChoice.ofWitness`.

```lean
import Tsumugi

open Tsumugi

example {α β : Type} (uc : UniqueChoice.{0}) (f : α → β)
    (h : ∀ b, HasUnique fun a => f a = b) (b : β) :
    f (uc.chooseFn h b) = b :=
  uc.chooseFn_spec h b

-- Pin the entire recursion equation, including its selector input.
universe u v
example : ∀ {α : Sort u} {r : α → α → Prop} {C : α → Type v}
    (uc : UniqueChoice.{v}) (wf : _root_.WellFounded r)
    (F : (x : α) → ((y : α) → r y x → C y) → C x) (x : α),
    Tsumugi.WellFounded.fix uc wf F x =
      F x (fun y _ => Tsumugi.WellFounded.fix uc wf F y) :=
  @Tsumugi.WellFounded.fix_eq

#print axioms Tsumugi.WellFounded.fix_eq
```

The parameter `uc` is explicit. To supply it using general choice, import
[Tsumugi.Logic.Classical](../Tsumugi/Logic/Classical.lean) and pass
`Tsumugi.UniqueChoice.ofClassical`. This implementation is noncomputable.

## Why the recursion equation holds

[WellFounded.lean](../Tsumugi/Order/WellFounded.lean) constructs a dependent function
`f : (x : α) → C x` for a well-founded relation `r` and a step `F`. The step can
ask for `f y` whenever it has a proof of `r y x`.

1. **At most one value.** A derivation of `Graph F x a` contains derivations for the
   recursive calls used to produce `a`. Induction on one derivation shows that two
   outputs at the same input agree. This works for any relation. Function
   extensionality identifies the two functions supplied to `F`.
2. **Existence.** Induct on accessibility with a proposition as the motive.
   Unique choice assembles the predecessor values into a function so that
   applying `F` gives a value at the current input.
3. **Recursion.** Choose the unique graph value at each input. Both sides of
   `f x = F x (fun y _ => f y)` now have graph derivations, so they agree.
   Use `fix_eq` to rewrite by this propositional equality.
4. **Uniqueness.** Every solution has a graph derivation at every input.
   Thus `fix_unique` characterizes the function and `fix_independent` shows
   that changing the selector preserves the result.

[Examples.lean](../TsumugiTest/Examples.lean) proves the two inverse laws, constructs
the last element of `Fin (n + 1)` for every `n`, and proves agreement with
Lean's `WellFounded.fix` for all dependent families `C : α → Type v`.

## Reading the axiom reports

Read the signature together with the axiom report. For example, `uc` appears
in the type of `fix_eq` and is an input to the theorem. The report lists
the axioms Lean finds transitively in the declaration.

| Declaration under `Tsumugi` | Explicit selector | Reported axioms |
| --- | --- | --- |
| `UniqueChoice.choose`, `UniqueChoice.chooseFn_spec` | yes | none |
| `WellFounded.inductionProp`, `WellFounded.Graph.of_eq` | no | none |
| `WellFounded.Graph.unique` | no | `Quot.sound` |
| `WellFounded.fix`, `fix_eq`, `fix_unique` | yes | `Quot.sound` |
| `WellFounded.fix_independent` | two | `Quot.sound` |
| `UniqueChoice.ofClassical` | no | `Classical.choice` |
| `AccRec.fix`, `AccRec.fix_eq` | no | none |

The optional [AccRec.lean](../Tsumugi/Order/AccRec.lean) uses Lean 4.37.1's
ability to eliminate an accessibility proof directly into data. It gives
a second, noncomputable definition with no selector. The theorem
`TsumugiTest.agrees_direct` proves that both constructions agree.
The graph construction uses only propositional elimination of accessibility.
