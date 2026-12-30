import TsumugiTactic.Semantics.Numerals
import Lean.Linter.Basic
import Lean.Elab.InfoTree.Util

/-!
# Reading digits at their source

A compiled declaration loses local notation. An anonymous example need not
leave a declaration at all. Inspect the elaborator's own term and expansion
records while the command is available. Never expand a macro a second time.

This checks numeric literal tokens and single-atom notation made of fullwidth
or mathematical digits interpreted at Nat or Int. Other types have their own
conventions. The trace also shows other macro expansions for manual review.
-/

open Lean Elab Command

register_option tsumugi.checkNotation : Bool := {
  defValue := false
  descr := "Check the values of written Nat and Int digits, including anonymous examples"
}

namespace TsumugiTactic.Semantics

private def mathDigit? (c : Char) : Option Nat :=
  let u := c.toNat
  if 0xff10 ≤ u && u ≤ 0xff19 then some (u - 0xff10)
  -- Five adjacent sets of ten digits in Mathematical Alphanumeric Symbols.
  else if 0x1d7ce ≤ u && u ≤ 0x1d7ff then some ((u - 0x1d7ce) % 10)
  else none

private def writtenNumber? (stx : Syntax) : Option (String × Nat) := do
  -- Exclude generated tokens and never scan the contents of comments or strings.
  let .node _ _ #[.atom (.original ..) token] := stx | none
  if let some n := stx.isNatLit? then return (token, n)
  guard (!token.isEmpty)
  let mut n := 0
  for c in token.toList do
    n := 10 * n + (← mathDigit? c)
  return (token, n)

private def checkWritten (ctx : ContextInfo) (t : TermInfo) (report : Bool) : CommandElabM Unit := do
  let some (token, n) := writtenNumber? t.stx | return
  -- Restore the recorded metavariable assignments and local instances, even
  -- when elaboration was deferred or the declaration itself has been discarded.
  let result ← ctx.runMetaM t.lctx do
    let e ← instantiateMVars t.expr
    -- A local letI can retain assigned metavariables inside its value.
    let lctx ← if e.hasFVar then instantiateLCtxMVars t.lctx else pure t.lctx
    Meta.withLCtx lctx #[] do
      let some _ ← numericType? (← Meta.inferType e) | return none
      return some (← readInteger? e)
  let some value := result | return
  if value == some (Int.ofNat n) then return
  let msg := match value with
    | some k => s!"TS-NOTATION: {token} denotes {k} (expected {n})"
    | none => s!"TS-NOTATION: could not confirm the value of {token} (expected {n})"
  if report then logInfoAt t.stx msg else logErrorAt t.stx msg

/-- Check written digits using completed Lean info trees. In report mode,
show the recorded macro expansions and emit findings as information. -/
def inspectNotationTrees (trees : Array InfoTree) (report : Bool) : CommandElabM Unit := do
  for tree in trees do
    tree.visitM' (preNode := fun ctx info _ => do
      match info with
      | .ofTermInfo t => checkWritten ctx t report
      | .ofMacroExpansionInfo m =>
        if report then logInfoAt m.stx m!"TS-EXPANSION: {m.stx} → {m.output}"
      | _ => pure ()
      return true)

/-- Elaborate the command once. Include deferred proof elaboration. -/
def inspectNotation (cmd : Syntax) (report : Bool) : CommandElabM Unit := do
  let start := (← getInfoTrees).size
  withEnableInfoTree true <| elabCommand cmd
  if (← get).messages.hasErrors then return
  let trees := (← getInfoState).substituteLazy.get.trees.toArray.extract start
  if trees.isEmpty then throwErrorAt cmd "TS-NOTATION: no elaboration data"
  inspectNotationTrees trees report

/-- Check written digit values in one command, including an anonymous example. -/
elab "#tsumugi_notation " "in " cmd:command : command => inspectNotation cmd false

/-- Display macro expansions and findings from this command for review. -/
elab "#tsumugi_notation? " "in " cmd:command : command => inspectNotation cmd true

private def notationLinter : Linter where
  run := withSetOptionIn fun _ => do
    unless tsumugi.checkNotation.get (← getOptions) do return
    if (← get).messages.hasErrors then return
    unless (← getInfoState).enabled do
      throwError "TS-NOTATION: elaboration data is disabled"
    inspectNotationTrees (← getInfoTrees).toArray false

initialize addLinter notationLinter

end TsumugiTactic.Semantics
