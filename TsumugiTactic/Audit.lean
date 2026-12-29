import TsumugiTactic.Policy
import Lean.Elab.Tactic
import Lean.Meta.CollectFVars

/-!
# Interactive checks

A candidate must close one focused goal. Check its type, term, and reachable
local declarations before committing to that branch of `first`. The completed
declaration is authoritative. In particular a bare hypothesis has no visible
proof here and later elaboration can still introduce additional dependencies.
-/

namespace TsumugiTactic
open Lean Elab Tactic

private def checkExpr (allowed : Array Name) (origin : MessageData) (e : Expr) :
    MetaM Unit := do
  if e.hasExprMVar then
    throwError "ts_guard: unresolved metavariable in {origin}"
  let env ← getEnv
  for c in e.getUsedConstants do
    unless env.contains c do
      throwError "ts_guard: unknown constant {c} in {origin}"
    let bad ← violations c allowed
    unless bad.isEmpty do
      throwError "ts_guard: {origin} uses {c}, which depends on {bad}. Allowed: {allowed}"

private def checkCandidate (g : MVarId) (allowed : Array Name) : MetaM Unit := do
  let target ← instantiateMVars (← g.getType)
  let proof ← instantiateMVars (mkMVar g)
  checkExpr allowed "target" target
  checkExpr allowed "term" proof
  -- A bare getUsedConstants misses names hidden behind local definitions.
  let used ← (Lean.collectFVars (Lean.collectFVars {} target) proof).addDependencies
  for id in used.fvarIds do
    let d ← id.getDecl
    checkExpr allowed m!"type of {d.userName}" (← instantiateMVars d.type)
    if let some v := d.value? (allowNondep := true) then
      checkExpr allowed m!"value of {d.userName}" (← instantiateMVars v)

private def runChecked (seq : Syntax) (allowed : Array Name) : TacticM Unit :=
  withMainContext do
    let g ← getMainGoal
    Term.withoutErrToSorry <| withoutRecover <| focus do
      evalTactic seq
      unless (← getUnsolvedGoals).isEmpty do
        throwError "ts_guard: the candidate did not close the focused goal"
      checkCandidate g allowed

/-- Close one goal within the shared axiom policy. Use inside each branch of `first`. -/
elab "ts_guard " "(" t:tacticSeq ")" : tactic => runChecked t sharedAxioms

/-- As for `ts_guard`, with an empty set of allowed axiom constants. -/
elab "ts_guard! " "(" t:tacticSeq ")" : tactic => runChecked t #[]

private def resolveDecl (n : Syntax) : Command.CommandElabM Name :=
  Command.liftCoreM <| realizeGlobalConstNoOverloadWithInfo n

/-- Enforce the shared upper bound on a finished declaration, including its type. -/
elab "#tsumugi_check " n:ident : command => do
  let decl ← resolveDecl n
  let bad ← violations decl
  unless bad.isEmpty do
    throwErrorAt n "{decl} depends on {bad} outside {sharedAxioms}. Run #tsumugi_audit {decl}"

/-- Require the exact axiom set, e.g. `#tsumugi_check myLemma []`. -/
elab "#tsumugi_check " n:ident " [" axs:ident,* "]" : command => do
  let decl ← resolveDecl n
  let expected ← axs.getElems.mapM fun ax => resolveDecl ax
  let actual ← collectAxioms decl
  unless actual == expected.qsort Name.lt do
    throwErrorAt n "{decl}: expected {expected}, found {actual}"

private def bodyConstants : ConstantInfo → Array Name
  | .defnInfo d => d.value.getUsedConstants
  | .thmInfo d => d.value.getUsedConstants
  | .opaqueInfo d => d.value.getUsedConstants
  | .inductInfo d => d.ctors.toArray
  | _ => #[]

/-- A shortest visible path. Imported modules can expose an axiom summary
without exposing every proof. Never infer absence from a missing path. -/
private def pathTo (root ax : Name) : CoreM (Option (List Name)) := do
  let env := (← getEnv).setExporting false
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut queue := #[(root, [root])]
  let mut i := 0
  while i < queue.size do
    let (cur, path) := queue[i]!
    i := i + 1
    if cur == ax then return some path.reverse
    if let some d := env.find? cur then
      for dep in d.type.getUsedConstants ++ bodyConstants d do
        if seen.contains dep then continue
        seen := seen.insert dep
        if (← collectAxioms dep).contains ax then
          queue := queue.push (dep, dep :: path)
  return none

/-- Display the signature, all axioms and the direct sources of disallowed
dependencies in the type and body, together with one visible path per axiom. -/
elab "#tsumugi_audit " n:ident : command => do
  let root ← resolveDecl n
  let some d := (← getEnv).find? root | throwErrorAt n "unknown declaration {root}"
  let actual ← collectAxioms root
  logInfo m!"{root} : {d.type}\naxioms: {actual}"
  for ax in actual do
    if sharedAxioms.contains ax then continue
    let viaType ← d.type.getUsedConstants.filterM fun c => do return (← collectAxioms c).contains ax
    let viaBody ← (bodyConstants d).filterM fun c => do return (← collectAxioms c).contains ax
    let path ← Command.liftCoreM <| pathTo root ax
    let witness := match path with
      | some ns => String.intercalate " → " (ns.map toString)
      | none => "dependency confirmed, full path unavailable"
    logInfo m!"{ax} outside shared policy\ntype via: {viaType}\nbody/constructors via: {viaBody}\n{witness}"

end TsumugiTactic
