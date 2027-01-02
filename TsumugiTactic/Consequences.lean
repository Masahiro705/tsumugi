import TsumugiTactic.Policy
import Lean.Elab.Command
import Lean.Meta.AppBuilder

/-!
# Inspect the strength of a telescope

Close the inputs under available lemmas, independently of rule order. The tags only shortlist
candidates. The kernel checks each resulting term in the original local
context, including the indices of the relation, domain and universe.
There is no search for arbitrary proofs or for proofs of the conclusion.
-/

namespace TsumugiTactic.Consequences
open Lean Meta Elab

private structure Rule where
  lemmaName : Name
  keys : Array Name
  viaIff : Bool

-- Optional subjects stay optional. The last input of a viaIff rule
-- supplies the left side of the equivalence.
private def rules : Array Rule := #[
  ⟨`Tsumugi.AC.toEMAt, #[`Tsumugi.AC], false⟩,
  ⟨`Tsumugi.Selector.toEM, #[`Tsumugi.Selector], false⟩,
  ⟨`Tsumugi.Run.toEM, #[`Tsumugi.Run], false⟩,
  ⟨`Tsumugi.SplitSurjections.toEM, #[`Tsumugi.SplitSurjections], false⟩,
  ⟨`Tsumugi.BoolChoice.toEM, #[`Tsumugi.BoolChoice], false⟩,
  ⟨`Tsumugi.em_of_selector, #[`fn], false⟩,
  ⟨`Tsumugi.em_of_nonempty_selector, #[`Nonempty], false⟩,
  ⟨`Tsumugi.em_of_nonempty_run, #[`Nonempty], false⟩,
  ⟨`Tsumugi.em_of_double_negation, #[`fn], false⟩,
  ⟨`Tsumugi.em_of_decidable, #[`fn], false⟩,
  ⟨`Tsumugi.em_of_decidableEqProp, #[`DecidableEq], false⟩,
  ⟨`Tsumugi.leastNat_iff_em, #[`fn], true⟩,
  ⟨`Tsumugi.Order.Paths.negative_cases_iff_wem, #[`fn], true⟩,
  ⟨`Tsumugi.Order.Paths.all_live_of_not_stops_iff_em, #[`fn], true⟩,
  ⟨`Tsumugi.Order.Paths.stops_or_live_iff_em, #[`fn], true⟩,
  ⟨`Tsumugi.Order.Paths.stops_or_hasPath_iff, #[`fn], true⟩,
  ⟨`Tsumugi.Order.Paths.graph_cases_iff_lpo, #[`fn], true⟩,
  ⟨`Tsumugi.Order.Paths.Extract.toRun, #[`Tsumugi.Order.Paths.Extract], false⟩,
  ⟨`Tsumugi.Order.Paths.nonempty_extract_iff_ac, #[`Nonempty], true⟩,
  ⟨`Tsumugi.Game.adToEM, #[`Tsumugi.Game.AD], false⟩,
  ⟨`Tsumugi.Game.detOnFinite_to_em, #[`Tsumugi.Game.DetOn], false⟩,
  ⟨`Tsumugi.Game.detOnRequests_to_wem, #[`Tsumugi.Game.DetOn], false⟩,
  ⟨`Tsumugi.Game.detOnRequests_to_lpo, #[`Tsumugi.Game.DetOn], false⟩,
  ⟨`Tsumugi.RealCut.stableZero_iff_em, #[`Tsumugi.StableZero], true⟩,
  ⟨`Tsumugi.RealCut.zeroCases_iff_em, #[`Tsumugi.ZeroCases], true⟩,
  ⟨`Tsumugi.RealCut.locatedSup_iff_em, #[`Tsumugi.RealCut.LocatedSup], true⟩,
  ⟨`Tsumugi.RealCut.all_located_iff_em, #[`fn], true⟩,
  ⟨`Tsumugi.RealCut.all_invertible_iff_em, #[`fn], true⟩,
  ⟨`Tsumugi.RealCut.LocatedCut.all_suprema_iff_em, #[`fn], true⟩,
  ⟨`Tsumugi.RealCut.LocatedCut.MonotoneConvergence.lpo, #[`Tsumugi.RealCut.LocatedCut.MonotoneConvergence], false⟩,
  ⟨`Tsumugi.RealCut.LocatedCut.rationalMonotoneConvergence_iff_lpo, #[`Tsumugi.RealCut.LocatedCut.RationalMonotoneConvergence], true⟩,
  ⟨`Tsumugi.Subgroup.all_normal_sizes_iff_em, #[`Tsumugi.HasOrder, `Ne, `fn], true⟩,
  ⟨`Tsumugi.Subgroup.all_sizes_iff_em, #[`Tsumugi.HasOrder, `Ne, `fn], true⟩,
  ⟨`Tsumugi.Subspace.line_dimensions_iff_em, #[`ty, `fn], true⟩,
  ⟨`Tsumugi.Subspace.rank_nullity_line_iff_em, #[`ty, `fn], true⟩,
  ⟨`Tsumugi.SetTheory.Worlds.lpo, #[`Tsumugi.SetTheory.Worlds], false⟩,
  ⟨`Tsumugi.SetTheory.Worlds.outer, #[`Tsumugi.SetTheory.Worlds], false⟩,
  ⟨`Tsumugi.SetTheory.Worlds.inner, #[`Tsumugi.SetTheory.Worlds], false⟩,
  ⟨`Tsumugi.SetTheory.InnerModel.zf, #[`Tsumugi.SetTheory.InnerModel], false⟩,
  ⟨`Tsumugi.SetTheory.ZFC.toZF, #[`Tsumugi.SetTheory.ZFC], false⟩,
  ⟨`Tsumugi.SetTheory.ZF.logic, #[`Tsumugi.SetTheory.ZF], false⟩,
  ⟨`Tsumugi.SetTheory.ZF.empty, #[`Tsumugi.SetTheory.ZF], false⟩,
  ⟨`Tsumugi.SetTheory.ZF.pair, #[`Tsumugi.SetTheory.ZF], false⟩,
  ⟨`Tsumugi.SetTheory.ZF.foundation, #[`Tsumugi.SetTheory.ZF], false⟩,
  ⟨`Tsumugi.SetTheory.IZF.toConstructiveBase, #[`Tsumugi.SetTheory.IZF], false⟩,
  ⟨`Tsumugi.SetTheory.CZF.toConstructiveBase, #[`Tsumugi.SetTheory.CZF], false⟩,
  ⟨`Tsumugi.SetTheory.ConstructiveBase.empty, #[`Tsumugi.SetTheory.ConstructiveBase], false⟩,
  ⟨`Tsumugi.SetTheory.ConstructiveBase.pair, #[`Tsumugi.SetTheory.ConstructiveBase], false⟩,
  ⟨`Tsumugi.SetTheory.IZF.separation, #[`Tsumugi.SetTheory.IZF], false⟩,
  ⟨`Tsumugi.SetTheory.CZF.separation, #[`Tsumugi.SetTheory.CZF], false⟩,
  ⟨`Tsumugi.SetTheory.formulaEM_of_foundation, #[`Tsumugi.SetTheory.EmptySetExists, `Tsumugi.SetTheory.Pairing, `Tsumugi.SetTheory.Separation, `Tsumugi.SetTheory.Foundation], false⟩,
  ⟨`Tsumugi.SetTheory.boundedFormulaEM_of_foundation, #[`Tsumugi.SetTheory.EmptySetExists, `Tsumugi.SetTheory.Pairing, `Tsumugi.SetTheory.BoundedSeparation, `Tsumugi.SetTheory.Foundation], false⟩,
  ⟨`Tsumugi.SetTheory.IZF.formulaEM_of_bounded, #[`Tsumugi.SetTheory.IZF, `Tsumugi.SetTheory.BoundedFormulaEM], false⟩,
  ⟨`Tsumugi.SetTheory.FormulaEM.bounded, #[`Tsumugi.SetTheory.FormulaEM], false⟩,
  ⟨`Tsumugi.SetTheory.truthRepresentation_of_external_separation,
    #[`Tsumugi.SetTheory.EmptySetExists, `Tsumugi.SetTheory.Pairing, `Tsumugi.SetTheory.ExternalSeparation], false⟩,
  ⟨`Tsumugi.SetTheory.em_of_truth_representation, #[`Tsumugi.SetTheory.BoundedFormulaEM, `Tsumugi.SetTheory.TruthRepresentation], false⟩,
  ⟨`Tsumugi.SetTheory.em_of_external_separation, #[`Tsumugi.SetTheory.EmptySetExists, `Tsumugi.SetTheory.Pairing, `Tsumugi.SetTheory.ExternalSeparation, `Tsumugi.SetTheory.Foundation], false⟩,
  ⟨`Tsumugi.SetTheory.BaireCode.lpo, #[`Tsumugi.SetTheory.BaireCode, `Tsumugi.SetTheory.FormulaEM], false⟩,
  ⟨`Tsumugi.SetTheory.BaireCode.lpo_universe,
    #[`Tsumugi.SetTheory.BaireCode, `Tsumugi.SetTheory.BoundedFormulaEM], false⟩,
  ⟨`Tsumugi.SetTheory.LReal.lpo,
    #[`WellFounded, `Tsumugi.SetTheory.BaireCode, `Tsumugi.SetTheory.BoundedFormulaEM], false⟩,
  ⟨`Tsumugi.SetTheory.BaireCode.lpo_of_bounded, #[`Tsumugi.SetTheory.BaireCode, `Tsumugi.SetTheory.Transitive, `Tsumugi.SetTheory.AllReals, `Tsumugi.SetTheory.BoundedFormulaEM], false⟩,
  -- DecidableEq is reducible. Explicit binders and abbreviations can
  -- present the same decision procedure with a function type.
  ⟨`Tsumugi.em_of_decidableEqProp, #[`fn], false⟩,
  ⟨`Tsumugi.RealCut.em_of_decidableEq, #[`fn], false⟩,
  ⟨`Tsumugi.RealCut.em_of_decidableEq, #[`DecidableEq], false⟩,
  ⟨`Tsumugi.SetTheory.ExternalSeparation.separation, #[`Tsumugi.SetTheory.ExternalSeparation], false⟩,
  ⟨`Tsumugi.SetTheory.truthRepresentation_of_mem, #[`Exists, `Tsumugi.SetTheory.ExternalSeparation], false⟩,
  ⟨`Tsumugi.SetTheory.TruthRepresentation.mem, #[`Tsumugi.SetTheory.TruthRepresentation], false⟩,
  ⟨`Tsumugi.SetTheory.formulaEM_of_mem,
    #[`Exists, `Tsumugi.SetTheory.Separation, `Tsumugi.SetTheory.BoundedFormulaEM], false⟩,
  ⟨`Tsumugi.SetTheory.mem_of_empty_pair,
    #[`Tsumugi.SetTheory.EmptySetExists, `Tsumugi.SetTheory.Pairing], false⟩,
  ⟨`Tsumugi.SetTheory.foundation_of_boundedFormulaEM,
    #[`Tsumugi.SetTheory.SetInduction, `Tsumugi.SetTheory.BoundedFormulaEM], false⟩,
  ⟨`Tsumugi.SetTheory.ConstructiveBase.induction, #[`Tsumugi.SetTheory.ConstructiveBase], false⟩,
  ⟨`Tsumugi.SetTheory.Separation.bounded, #[`Tsumugi.SetTheory.Separation], false⟩,
  ⟨`Tsumugi.SetTheory.ZF.separation, #[`Tsumugi.SetTheory.ZF], false⟩,
  ⟨`Tsumugi.SetTheory.InnerModel.transitive, #[`Tsumugi.SetTheory.InnerModel], false⟩,
  ⟨`Tsumugi.Compat.ZF.toCurrent, #[`Tsumugi.Compat.ZF], false⟩,
  ⟨`And.left, #[`And], false⟩,
  ⟨`And.right, #[`And], false⟩,
  ⟨`Tsumugi.EM.toWEM, #[`Tsumugi.EM], false⟩,
  ⟨`Tsumugi.EM.toLPO, #[`Tsumugi.EM], false⟩]

private def targets : Array Name :=
  #[`Tsumugi.EM, `Tsumugi.WEM, `Tsumugi.LPO,
    `Tsumugi.SetTheory.FormulaEM, `Tsumugi.SetTheory.BoundedFormulaEM]

private structure Fact where
  key : Name
  type : Expr
  term : Expr

private def keyOf (t : Expr) : Name :=
  if t.isForall then `fn else if t.isSort then `ty else
    t.getAppFn.constName?.getD .anonymous

/-- Preserve syntactic heads, but also recognize explicit quantifiers
and aliases for the three closed external principles by conversion. -/
private def inputKey (t : Expr) : MetaM Name := do
  let key := keyOf t
  if targets.contains key then return key
  let env ← getEnv
  for n in targets.extract 0 3 do
    if env.contains n && Kernel.isDefEqGuarded env (← getLCtx) t (mkConst n) then return n
  -- Keep registered heads such as DecidableEq intact. Look through
  -- abbreviations of other inputs, without unfolding arbitrary definitions.
  if rules.any (fun r => r.keys.contains key) then return key
  return keyOf (← withReducible <| whnf t).consumeMData

private def applyRule (r : Rule) (args : Array Expr) : MetaM (Option Fact) := do
  let some term ← observing? (do
    let e ← if r.viaIff then do
      -- mkAppM stops after the last explicit argument. Some equivalences
      -- take the scalar type first, followed by the algebraic instances.
      -- With no earlier arguments, the premise of Iff.mp can be the only
      -- place that determines the universe. Delay that level assignment.
      let mut bridge ← if args.size == 1 then mkConstWithFreshMVarLevels r.lemmaName
        else mkAppM r.lemmaName args.pop
      let mut t ← inferType bridge
      while t.isForall && t.binderInfo.isInstImplicit do
        let inst ← synthInstance t.bindingDomain!
        bridge := mkApp bridge inst
        t := t.bindingBody!.instantiate1 inst
      if bridge.hasLevelMVar then
        let_expr Iff lhs _ := t | failure
        unless ← isDefEq lhs (← inferType args.back!) do failure
        bridge ← instantiateMVars bridge
      mkAppM ``Iff.mp #[bridge, args.back!]
    else mkAppM r.lemmaName args
    instantiateMVars e) | return none
  if term.hasMVar then return none
  let t ← ofExceptKernelException (Kernel.check (← getEnv) (← getLCtx) term)
  let t := t.consumeMData
  return some ⟨← inputKey t, t, term⟩

/-- Stream tuples whose last-discovered premise is `fresh`. A rule with
a repeated key can use this fact more than once. Never materialize a
Cartesian product or retry a tuple on every pass through the registry. -/
private def extend (env : Environment) (r : Rule) (prior : NameMap (Array Expr))
    (fresh : Fact) (keys : List Name) (used : Bool) (args : Array Expr)
    (facts : Array Fact) : MetaM (Array Fact) := do
  match keys with
  | [] =>
    unless used do return facts
    let some f ← withoutModifyingState (applyRule r args) | return facts
    if facts.any (fun old => old.type == f.type) then return facts
    let deps ← ofExcept (Dependencies.reachable env f.term.getUsedConstants)
    let bad := deps.filter fun ax => !sharedAxioms.contains ax
    unless bad.isEmpty do throwError "Unapproved consequence rule {r.lemmaName}: {bad}"
    return facts.push f
  | k :: rest =>
    let mut out := facts
    if k == fresh.key then
      out ← extend env r prior fresh rest true (args.push fresh.term) out
    if !used && !rest.contains fresh.key then return out
    for a in prior.getD k #[] do
      out ← extend env r prior fresh rest used (args.push a) out
    return out

/-- The registry only projects subformulas or combines existing indices
into a finite collection of principles. Keep this invariant when adding
rules: in particular never generate progressively larger domains. -/
private def close (env : Environment) (available : Array Rule)
    (inputs : Array Fact) : MetaM (Array Fact) := do
  let mut prior : NameMap (Array Expr) := {}
  let mut facts := inputs
  let mut i := 0
  while let some fresh := facts[i]? do
    i := i + 1
    for r in available do
      unless r.keys.contains fresh.key do continue
      unless r.keys.all (fun k => k == fresh.key || prior.contains k) do continue
      facts ← extend env r prior fresh r.keys.toList false #[] facts
    prior := prior.insert fresh.key ((prior.getD fresh.key #[]).push fresh.term)
  return facts

/-- Fail the regression suite if the aggregate import loses a rule. -/
def requireAllRules (env : Environment) : Except String Unit := do
  for r in rules do
    unless env.contains r.lemmaName do throw s!"Missing consequence rule {r.lemmaName}"

def inspect (decl : Name) (report : Bool) : Command.CommandElabM (Array Name) := do
  let d ← getConstInfo decl
  Command.liftTermElabM <| forallTelescope d.type fun xs _ => do
    let env ← getEnv
    let mut facts := #[]
    for x in xs do
      let t := (← inferType x).consumeMData
      facts := facts.push (Fact.mk (← inputKey t) t x)
    let available := rules.filter fun r => env.contains r.lemmaName
    facts ← close env available facts
    let found := targets.filter fun n => facts.any (·.key == n)
    if report then
      logInfo m!"Input consequences ({available.size}/{rules.size} rules available): {found}"
      if available.size < rules.size then logInfo "Import Tsumugi.Audit to load all rules."
      for f in facts do
        if targets.contains f.key then logInfo m!"  {f.key} from {f.term} : {f.type}"
    return found

end TsumugiTactic.Consequences
