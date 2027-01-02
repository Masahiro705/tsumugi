import TsumugiTactic.Policy
import TsumugiTactic.Consequences
import TsumugiTactic.Semantics.Inspect
import TsumugiTactic.Semantics.Specification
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
  for f in ← Semantics.inspectExpr e do
    if f.blocks then throwError "ts_guard: {origin} {f.render}"
  let actual ← ofExcept (Dependencies.reachable (← getEnv) e.getUsedConstants)
  let bad := actual.filter fun ax => !allowed.contains ax
  unless bad.isEmpty do
    throwError "ts_guard: {origin} depends on {bad}. Allowed: {allowed}"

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
      let lctx ← instantiateLCtxMVars (← getLCtx)
      Meta.withLCtx lctx (← Meta.getLocalInstances) do checkCandidate g allowed

/-- Close one goal within the shared axiom policy. Use inside each branch of `first`. -/
elab "ts_guard " "(" t:tacticSeq ")" : tactic => runChecked t sharedAxioms

/-- As for `ts_guard`, with an empty set of allowed axiom constants. -/
elab "ts_guard! " "(" t:tacticSeq ")" : tactic => runChecked t #[]

private def resolveDecl (n : Syntax) : Command.CommandElabM Name :=
  Command.liftCoreM <| realizeGlobalConstNoOverloadWithInfo n

private def checkMeaning (decl : Name) : Command.CommandElabM Unit := do
  Command.liftTermElabM do
    Semantics.requireClean (← Semantics.inspectDecl decl)

/-- Check the supported numeric conventions independently of the axiom policy. -/
elab "#tsumugi_semantics " n:ident : command => do checkMeaning (← resolveDecl n)

/-- Enforce the shared axiom bound and the numeric policy. -/
elab "#tsumugi_check " n:ident : command => do
  let decl ← resolveDecl n
  let bad ← violations decl
  unless bad.isEmpty do
    throwErrorAt n "{decl} depends on {bad} outside {sharedAxioms}. Run #tsumugi_audit {decl}"
  checkMeaning decl

private def checkAxioms (n : Syntax) (axs : Array (TSyntax `ident)) :
    Command.CommandElabM Name := do
  let decl ← resolveDecl n
  let expected ← axs.mapM fun ax => resolveDecl ax
  let actual ← directAxioms decl
  unless actual == expected.qsort Name.lt do
    throwErrorAt n "{decl}: expected {expected}, found {actual}"
  return decl

/-- Check just the axiom set, even in a deliberate counterexample to a convention. -/
elab "#tsumugi_axioms " n:ident " [" axs:ident,* "]" : command => do
  discard <| checkAxioms n axs.getElems

/-- Require the exact axiom set and the numeric policy. -/
elab "#tsumugi_check " n:ident " [" axs:ident,* "]" : command => do
  checkMeaning (← checkAxioms n axs.getElems)

/-- A shortest path in the actual declarations, including through a cycle.
Do not prune edges using exported axiom summaries. -/
private def pathTo (env : Environment) (root ax : Name) : Option (List Name) := do
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut queue := #[(root, [root])]
  let mut i := 0
  while i < queue.size do
    let (cur, path) := queue[i]!
    i := i + 1
    if cur == ax then return path.reverse
    let d ← env.checked.get.find? cur
    for dep in Dependencies.refs d do
      if seen.contains dep then continue
      seen := seen.insert dep
      queue := queue.push (dep, dep :: path)
  none

/-- A syntactic inventory. Keep names here to avoid importing mathematical
subjects into the tactic implementation. Arbitrary predicates still appear
in the full signature and in the list of binders. -/
private def category (n : Name) : Option String :=
  if #[`Tsumugi.EM, `Tsumugi.WEM, `Tsumugi.LPO, `Tsumugi.ZeroCases, `Tsumugi.StableZero,
      `Decidable, `DecidableEq, `DecidablePred].contains n then some "logic"
  else if #[`Tsumugi.AC, `Tsumugi.DC, `Tsumugi.CountableChoice, `Tsumugi.CountableChoiceOn,
      `Tsumugi.CountableChoiceBaire, `Tsumugi.BoolChoice, `Tsumugi.SplitSurjections,
      `Tsumugi.Game.HasSection].contains n then some "choice"
  else if #[`Tsumugi.UniqueChoice, `Tsumugi.UniqueDescription, `Tsumugi.Selector, `Tsumugi.Run].contains n then some "data"
  else if #[`Tsumugi.Order.Preorder, `Tsumugi.Order.Preorder.Mono,
      `Tsumugi.Order.Preorder.Antisymmetric, `Tsumugi.Order.Preorder.Complete,
      `Tsumugi.Order.Preorder.Infima, `Tsumugi.Order.Preorder.ChooseInfima,
      `Tsumugi.Order.Preorder.IsInf, `Tsumugi.Order.Preorder.IsSup,
      `Tsumugi.Order.Pred.Mono, `Tsumugi.Order.Pred.Finitary, `Tsumugi.Order.Pred.OmegaContinuous,
      `Tsumugi.Order.Paths.Live, `Tsumugi.Order.Paths.Stops, `Tsumugi.Order.Paths.HasPath,
      `Tsumugi.Order.Paths.Deterministic, `Tsumugi.Order.Paths.DeterministicExtract,
      `Tsumugi.Order.Paths.Extract].contains n then some "order"
  else if #[`Tsumugi.Compat.IsRCLike, `Tsumugi.RCLike.IsReal, `Tsumugi.RCLike.IsComplex, `Tsumugi.RCLike.IsRCLike,
      `Tsumugi.RCLike.ScalarMap.HasBasis, `Tsumugi.RCLike.Frame,
      `Tsumugi.RCLike.CancelDouble, `Tsumugi.RCLike.RealPartRigid, `Tsumugi.RCLike.NonnegSqInjective,
      `Tsumugi.Conjugation.TraceSeparates, `Tsumugi.AnisotropicSumSquares].contains n then
    some "scalars"
  else if #[`Tsumugi.Filter.NeBot, `Tsumugi.Separated, `Tsumugi.RegularApproach,
      `Tsumugi.RealCut.LocatedCut.LocatedAbove, `Tsumugi.RealCut.LocatedCut.Apart,
      `Tsumugi.Complex.Apart, `Tsumugi.ContinuousOn, `Tsumugi.Real.StrictMonoOn,
      `Tsumugi.UniformContinuousOn, `Tsumugi.UniformDerivativeOn,
      `Tsumugi.HasRiemannPrimitiveOn].contains n then some "analysis"
  else if #[`Tsumugi.Prime, `Tsumugi.HasOrder, `Tsumugi.HasSize, `Tsumugi.Cover,
      `Tsumugi.Listing, `Tsumugi.Subgroup.Normal, `Tsumugi.Subgroup.Normalizes,
      `Tsumugi.Subgroup.IsPGroup, `Tsumugi.Subgroup.IsSylow, `Tsumugi.Group.HasPeriod,
      `Tsumugi.Action.Invariant].contains n then some "groups"
  else if #[`Tsumugi.Game.AD, `Tsumugi.Game.DetOn, `Tsumugi.Game.Determined].contains n then
    some "games"
  else if #[`Tsumugi.SetTheory.Worlds, `Tsumugi.SetTheory.InnerModel, `Tsumugi.SetTheory.ZF,
      `Tsumugi.Compat.ZF, `Tsumugi.SetTheory.ZFC, `Tsumugi.SetTheory.InternalAC, `Tsumugi.SetTheory.InternalAD,
      `Tsumugi.SetTheory.InternalADIn, `Tsumugi.SetTheory.BaireCode,
      `Tsumugi.SetTheory.ConstructiveBase, `Tsumugi.SetTheory.IZF, `Tsumugi.SetTheory.CZF,
      `Tsumugi.SetTheory.Foundation, `Tsumugi.SetTheory.SetInduction, `Tsumugi.SetTheory.Separation,
      `Tsumugi.SetTheory.BoundedSeparation, `Tsumugi.SetTheory.Replacement,
      `Tsumugi.SetTheory.Collection, `Tsumugi.SetTheory.StrongCollection,
      `Tsumugi.SetTheory.SubsetCollection, `Tsumugi.SetTheory.ExternalSeparation,
      `Tsumugi.SetTheory.TruthRepresentation, `Tsumugi.SetTheory.BoundedFormulaEM,
      `Tsumugi.SetTheory.EmptySetExists, `Tsumugi.SetTheory.Pairing,
      `Tsumugi.SetTheory.FormulaEM, `Tsumugi.SetTheory.Constructible.Represented,
      `Tsumugi.SetTheory.Constructible.LevelDefinition, `Tsumugi.SetTheory.Constructible.GraphReflection,
      `Tsumugi.SetTheory.Constructible.Reflection, `Tsumugi.SetTheory.Constructible.Remainder].contains n
    then some "model"
  else none

/-- Telescope without reducing the result: a conclusion such as AC is not
itself an input. Keep repeated inputs and their original order. -/
private def inputs (decl : Name) (report : Bool) : Command.CommandElabM (Array Name) := do
  let d ← getConstInfo decl
  Command.liftTermElabM <| Meta.forallTelescope d.type fun xs _ => do
    let mut found := #[]
    for x in xs do
      let localDecl ← x.fvarId!.getDecl
      let t := localDecl.type
      let head := t.consumeMData.getAppFn.constName?.getD .anonymous
      let kind := category head
      if kind.isSome then found := found.push head
      if report then
        let tag := kind.getD (if localDecl.binderInfo.isInstImplicit then "instance" else "input")
        logInfo m!"[{tag}] {localDecl.userName} : {t}"
        if #[`Tsumugi.SetTheory.Worlds, `Tsumugi.SetTheory.InnerModel,
            `Tsumugi.SetTheory.Constructible.Reflection,
            `Tsumugi.SetTheory.Constructible.Remainder].contains head then
          for field in getStructureFields (← getEnv) head do
            let proj ← Meta.mkProjection x field
            logInfo m!"  {localDecl.userName}.{field} : {← Meta.inferType proj}"
    return found

/-- Check the ordered, named principle heads in the outer binder types.
This supplements a typed signature test. It cannot prove minimality. -/
elab "#tsumugi_inputs " n:ident " [" names:ident,* "]" : command => do
  let decl ← resolveDecl n
  let expected ← names.getElems.mapM fun input => resolveDecl input
  for head in expected do
    if (category head).isNone then throwErrorAt n "Unregistered principle head: {head}"
  let actual ← inputs decl false
  unless actual == expected do
    throwErrorAt n "{decl}: expected named inputs {expected}, found {actual}"

/-- Compare against the registered consequences of the inputs in canonical
order. Empty output is a regression assertion about this search only. -/
elab "#tsumugi_consequences " n:ident " [" names:ident,* "]" : command => do
  let decl ← resolveDecl n
  let expected ← names.getElems.mapM fun input => resolveDecl input
  let actual ← Consequences.inspect decl false
  unless actual == expected do
    throwErrorAt n "{decl}: expected input consequences {expected}, found {actual}"

/-- Report kernel axioms, inputs and one shortest path per axiom. -/
private def audit (n : Syntax) (strict : Bool) : Command.CommandElabM Unit := do
  let root ← resolveDecl n
  let env := (← getEnv).setExporting false
  let some d := env.checked.get.find? root | throwErrorAt n "unknown declaration {root}"
  let idx ← ofExcept (Dependencies.index env #[root])
  let actual ← ofExcept (idx.get root)
  logInfo m!"{root} : {d.type}\naxioms: {actual}"
  let heads ← inputs root true
  logInfo m!"named inputs (syntactic): {heads}\nnecessity: not inferred"
  discard <| Consequences.inspect root true
  let reported ← collectAxioms root
  if reported != actual then
    logInfo m!"Disagreement: Lean reports {reported}. The independent graph gives {actual}."
  for ax in actual do
    let viaType ← d.type.getUsedConstants.filterM fun c => do
      return (← ofExcept (idx.get c)).contains ax
    let viaBody ← (Dependencies.bodyRefs d).filterM fun c => do
      return (← ofExcept (idx.get c)).contains ax
    let some path := pathTo env root ax | throwErrorAt n "No dependency path for {ax}"
    let witness := String.intercalate " → " (path.map toString)
    let tag := if sharedAxioms.contains ax then "within shared policy" else "outside shared policy"
    logInfo m!"{ax} {tag}\ntype via: {viaType}\nbody/constructors via: {viaBody}\n{witness}"

  let rows ← Command.liftTermElabM <| Semantics.inspectDecl root true
  let problems := rows.filter (·.finding.blocks)
  logInfo m!"Numeric policy (Nat/Int): {problems.size} blocking findings. Source notation and specification are separate checks."
  for row in rows do logInfo row.render
  if !problems.isEmpty then
    let explicitType ← Command.liftTermElabM <|
      withOptions (fun o => o.setBool `pp.explicit true) (Meta.ppExpr d.type)
    logInfo m!"Explicit statement: {explicitType}"
  if strict then
    let bad := actual.filter fun ax => !sharedAxioms.contains ax
    unless bad.isEmpty && problems.isEmpty do
      throwErrorAt n "{root}: outside shared axiom bound: {bad}, numeric findings: {problems.size}"

/-- Inspect dependencies and numeric conventions. Report findings without enforcing them. -/
elab "#tsumugi_audit " n:ident : command => audit n false

/-- Show the full report, then enforce shared axioms and numeric conventions. -/
elab "#tsumugi_audit_full " n:ident : command => audit n true

/-- Combine the full report and enforcement with a separately declared specification.
Check numeric conventions in the specification itself as well. -/
elab "#tsumugi_audit_full " n:ident " : " spec:ident : command => do
  audit n true
  let reference ← resolveDecl spec
  checkMeaning reference
  Specification.check (← resolveDecl n) reference none
  logInfo m!"Specification matched by kernel conversion: {reference}"

end TsumugiTactic
