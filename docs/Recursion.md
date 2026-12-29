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

1. **At most one value.** A derivation of `Graph F x a` contains a derivation for
   every predecessor of `x`, even if `F` ignores some of them. Induction shows that two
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

## When can I omit the selector?

If direct elimination of accessibility into data is available, use
[AccRec.lean](../Tsumugi/Order/AccRec.lean) for a noncomputable recursive
function and its unfolding rule. [AccGraph.lean](../Tsumugi/Order/AccGraph.lean)
imports both approaches and connects them.

At an individual input `x`, a graph derivation exists exactly when `Acc r x`
holds. From a derivation we can forget each value and keep its predecessor
tree. In the other direction `AccRec.atAcc` computes the value by recursion
on that tree, and `Graph.of_acc` certifies it. For example, if the only edge
on two points is a loop at the second point, a graph value exists at the
first point only. This remains true even for a constant step function.

```lean
import Tsumugi.Order.AccGraph
open Tsumugi

universe u v
variable {α : Sort u} {r : α → α → Prop} {C : α → Type v}
    (wf : _root_.WellFounded r)
    (F : (x : α) → ((y : α) → r y x → C y) → C x)

example (x : α) : (∃ a, Tsumugi.WellFounded.Graph F x a) ↔ Acc r x :=
  Tsumugi.WellFounded.Graph.exists_iff_acc F

example (x : α) : HasUnique (Tsumugi.WellFounded.Graph F x) :=
  Tsumugi.WellFounded.Graph.hasUnique_direct wf F x

example (uc : UniqueChoice.{v}) :
    Tsumugi.WellFounded.fix uc wf F = AccRec.fix wf F :=
  Tsumugi.WellFounded.fix_eq_accRec uc wf F
```

For a proof restricted to propositional elimination of accessibility,
`Graph.hasUnique uc wf F x` still gives the selector-based route.
The two implementations agree for every selector. This agreement
does not produce a selector for arbitrary inhabited subsingletons.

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
| `AccRec.fix`, `AccRec.fix_eq`, `AccRec.fix_spec` | no | none |
| `WellFounded.Graph.exists_iff_acc` | no | none |
| `WellFounded.Graph.hasUnique_iff_acc`, `WellFounded.Graph.hasUnique_direct` | no | `Quot.sound` |
| `AccRec.fix_unique` | no | `Quot.sound` |
| `WellFounded.fix_eq_accRec` | yes | `Quot.sound` |
