import TsumugiTactic.Semantics.Numerals
import TsumugiTactic.Semantics.Operators
import Lean.Meta.ForEachExpr
import Lean.Meta.AppBuilder
import Lean.Meta.SynthInstance
import Lean.Meta.PPGoal

/-!
# Checking statements before normalization

Visit binder domains, lambdas, let values and bodies in the correct local
context. Preserve each application until its instance has been inspected.
A failed kernel operation aborts the check. Domain and vacuity observations
are advisory.
-/

namespace TsumugiTactic.Semantics
open Lean Meta

private def domainNote? (e : Expr) : MetaM (Option Finding) := do
  let some op := e.getAppFn.constName? | return none
  let arity := match op with
    | ``HDiv.hDiv | ``HMod.hMod => 6
    | ``Div.div | ``Mod.mod => 4
    | ``Nat.div | ``Nat.mod | ``Int.ediv | ``Int.emod => 2
    | _ => 0
  unless arity != 0 && e.getAppNumArgs == arity do return none
  if arity > 2 then
    let some ty ← numericType? (e.getArg! 0) | return none
    if arity == 6 then
      unless (← numericType? (e.getArg! 1)) == some ty &&
          (← numericType? (e.getArg! 2)) == some ty do return none
    if (← operatorIssue? e).isSome then return none
  if (← readInteger? e.appArg!) == some 0 then
    return some ⟨.info, "TS-DOMAIN", s!"{op} has a zero divisor. Check the intended domain."⟩
  return none

/-- Report arithmetic information loss on closed, supported expressions.
It is advisory: Euclidean quotients and truncated subtraction are legitimate
operations. In particular, it does not infer an intended rational expression. -/
private def lossNote? (e : Expr) : MetaM (Option Finding) := do
  let some op := e.getAppFn.constName? | return none
  let (arity, isDiv) := match op with
    | ``HDiv.hDiv => (6, true)
    | ``Div.div => (4, true)
    | ``Nat.div | ``Int.ediv => (2, true)
    | ``HSub.hSub => (6, false)
    | ``Sub.sub => (4, false)
    | ``Nat.sub => (2, false)
    | _ => (0, false)
  unless arity != 0 && e.getAppNumArgs == arity do return none
  let x := e.appFn!.appArg!
  let y := e.appArg!
  if x.hasFVar || y.hasFVar then return none
  let some ty ← numericType? (← inferType x) | return none
  unless (← numericType? (← inferType y)) == some ty &&
      (← numericType? (← inferType e)) == some ty do return none
  if (← operatorIssue? e).isSome then return none
  let some a ← readInteger? x | return none
  let some b ← readInteger? y | return none
  let some actual ← readInteger? e | return none
  if isDiv then
    if b != 0 && a % b != 0 && actual == a / b then
      return some ⟨.info, "TS-LOSS", s!"{ty} division {a} / {b} gives quotient {actual}, remainder {a % b}; not rational division."⟩
  else if ty == ``Nat && a < b && actual == 0 then
    return some ⟨.info, "TS-LOSS", s!"Nat subtraction {a} - {b} truncates to 0; signed difference is {a-b}."⟩
  return none

/-- Inspect distinct subterms of the expression in the current local context. -/
def inspectExpr (e : Expr) (report := false) : MetaM (Array Finding) := do
  if e.hasExprMVar || e.hasLooseBVars then
    throwError "unresolved variable during semantic audit"
  let results ← IO.mkRef (#[] : Array Finding)
  forEachExpr e fun x => do
    unless x.isApp do return
    if let some f ← numeralIssue? x report then results.modify (·.push f)
    if let some issue ← operatorIssue? x then
      results.modify (·.push ⟨.unresolved, "TS-OP", issue⟩)
    if report then
      if let some f ← domainNote? x then results.modify (·.push f)
      -- An inconclusive evaluation must not make the advisory check fail.
      let loss ← try lossNote? x catch _ => pure none
      if let some f := loss then results.modify (·.push f)
  return ← results.get

/-- Flag a few reasons for reviewing the strength of a claim. These hints
cannot determine which assumptions are necessary. -/
private def reviewStatement (type : Expr) : MetaM (Array Finding) := do
  forallTelescope type fun xs body => do
    let mut notes : Array Finding := #[]
    for x in xs do
      let d ← x.fvarId!.getDecl
      let t := d.type.consumeMData
      let emptyFin ← if t.isAppOfArity ``Fin 1 then sameValue t.appArg! (mkRawNatLit 0) else pure false
      if t.isConstOf ``False || t.isConstOf ``Empty || emptyFin then
        notes := notes.push ⟨.info, "TS-EMPTY", s!"{d.userName} has an empty input type"⟩
      if t.isAppOfArity ``And 2 then
        let a := t.getArg! 0
        let b := t.getArg! 1
        if (← sameValue (mkNot a) b) || (← sameValue a (mkNot b)) then
          notes := notes.push ⟨.info, "TS-EMPTY", s!"{d.userName} requires contradictory conjuncts"⟩
    let body := body.consumeMData
    if body.isAppOfArity ``Eq 3 then
      let ty := body.getArg! 0
      let a := body.getArg! 1
      let b := body.getArg! 2
      notes := notes.push ⟨.info, "TS-CARRIER", s!"equality in {← ppExpr ty}"⟩
      if ← sameValue a b then
        let mut values := ""
        if let some l ← readInteger? a then
          if let some r ← readInteger? b then values := s!" ({l} = {r})"
        notes := notes.push ⟨.info, "TS-REFL", "the two sides are definitionally equal" ++ values⟩
      let finOne ← if ty.isAppOfArity ``Fin 1 then sameValue ty.appArg! (mkRawNatLit 1) else pure false
      if finOne then
        notes := notes.push ⟨.info, "TS-SINGLE", "the equality is in Fin 1"⟩
      else if let some _ ← synthInstance? (← mkAppM ``Subsingleton #[ty]) then
        notes := notes.push ⟨.info, "TS-SINGLE", s!"a Subsingleton instance is available for {← ppExpr ty}"⟩
    return notes

structure Located where
  name : Name
  origin : String
  finding : Finding

def Located.render (r : Located) : String :=
  s!"{r.name} ({r.origin}) {r.finding.render}"

private def libraryBase (env : Environment) (n : Name) : Bool := Id.run do
  let some idx := env.getModuleIdxFor? n | return false
  let mod := env.header.moduleNames[idx.toNat]!
  return #[`Init, `Lean, `Std, `Lake].any (·.isPrefixOf mod)

/-- Check the declaration's type and direct body. In deep mode follow definitions
referenced by the signature or defining value outside Lean's standard modules.
Do not expand theorem proofs as part of that reference walk. The library batch
checks each declaration directly once. -/
def inspectDecl (root : Name) (report := false) (deep := true) : MetaM (Array Located) := do
  let env := (← getEnv).setExporting false
  if env.header.isModule then
    throwError "Semantic audit requires private imports. Omit the module header in the audit file."
  let kernel := env.checked.get
  let mut seen : NameSet := {}
  let mut todo := #[root]
  let mut rows : Array Located := #[]
  while let some n := todo.back? do
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    if n != root && libraryBase env n then continue
    let some d := kernel.find? n | throwError "missing declaration during semantic audit: {n}"
    if n != root && !d.isDefinition && !(d matches .opaqueInfo _) then continue
    for f in ← inspectExpr d.type (report && n == root) do
      rows := rows.push ⟨n, "type", f⟩
    if report && n == root then
      for f in ← reviewStatement d.type do rows := rows.push ⟨n, "type", f⟩
    if deep then todo := todo ++ d.type.getUsedConstants
    if let some value := d.value? (allowOpaque := true) then
      for f in ← inspectExpr value (report && n == root && !d.isTheorem) do
        rows := rows.push ⟨n, "body", f⟩
      if deep && !d.isTheorem then todo := todo ++ value.getUsedConstants
  return rows

def requireClean (rows : Array Located) : MetaM Unit := do
  let problems := rows.filter (·.finding.blocks)
  unless problems.isEmpty do
    throwError "{String.intercalate "\n" (problems.toList.map Located.render)}"

end TsumugiTactic.Semantics
