import Lean.Elab.Tactic

/-!
# Short chains of local facts

Search in the metaprogram. The proof term contains just the hypotheses along
a shortest path and ordinary reflexivity, symmetry and transitivity lemmas.
-/

namespace TsumugiTactic
open Lean Meta Elab Tactic

private structure Rules where
  trans : Name
  symm : Option Name := none
  refl : Option Name := none

private def rulesFor (rel : Expr) : MetaM Rules := do
  if rel.isAppOfArity ``Eq 1 then
    return { trans := ``Eq.trans, symm := some ``Eq.symm, refl := some ``Eq.refl }
  if rel.isConstOf ``Iff then
    return { trans := ``Iff.trans, symm := some ``Iff.symm, refl := some ``Iff.refl }
  if rel.isAppOfArity ``LE.le 2 then
    if (rel.getArg! 0).isConstOf ``Nat then
      return { trans := ``Nat.le_trans, refl := some ``Nat.le_refl }
    if (rel.getArg! 0).isConstOf ``Int then
      return { trans := ``Int.le_trans, refl := some ``Int.le_refl }
  if rel.isAppOfArity ``LT.lt 2 then
    if (rel.getArg! 0).isConstOf ``Nat then return { trans := ``Nat.lt_trans }
    if (rel.getArg! 0).isConstOf ``Int then return { trans := ``Int.lt_trans }
  throwError "ts_chain expects =, ↔, or a standard Nat or Int comparison (≤ or <)"

private def findChain (target : Expr) : MetaM Expr := do
  let .app (.app rel a) b := target.consumeMData
    | throwError "ts_chain expects a binary relation, got {target}"
  let rules ← rulesFor rel
  let start := a.consumeMData
  let stop := b.consumeMData
  if start == stop then
    if let some refl := rules.refl then return ← mkAppM refl #[start]
  let mut edges : ExprMap (Array (Expr × Expr)) := {}
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let .app (.app r x) y := (← instantiateMVars decl.type).consumeMData | continue
    unless rel == r do continue
    let x := x.consumeMData
    let y := y.consumeMData
    let h := decl.toExpr
    edges := edges.insert x ((edges.getD x #[]).push (y, h))
    if let some symm := rules.symm then
      edges := edges.insert y ((edges.getD y #[]).push (x, ← mkAppM symm #[h]))
  -- No initial proof is needed, so strict relations need no reflexivity.
  let mut queue : Array (Expr × Option Expr) := #[(start, none)]
  let mut seen : ExprSet := {start}
  let mut i := 0
  while i < queue.size do
    let (x, path) := queue[i]!
    i := i + 1
    for (y, h) in edges.getD x #[] do
      if seen.contains y && y != stop then continue
      let proof ← match path with
        | none => pure h
        | some prev => mkAppM rules.trans #[prev, h]
      if y == stop then return proof
      seen := seen.insert y
      queue := queue.push (y, some proof)
  throwError "ts_chain found no chain of local hypotheses proving {target}"

/-- Close a goal by chaining local proofs of the same relation. Equality and
equivalence work in either direction. Standard Nat and Int comparisons are
directed. Endpoints must match syntactically. -/
elab "ts_chain" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let proof ← findChain target
  unless ← isDefEq (← inferType proof) target do
    throwError "ts_chain could not apply the standard relation rules to {target}"
  closeMainGoal `ts_chain proof

end TsumugiTactic
