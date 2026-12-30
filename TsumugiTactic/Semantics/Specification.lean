import TsumugiTactic.Policy
import Lean.Elab.Command

/-!
# Compare a theorem with a separately elaborated proposition

Use a reviewed `def spec : Prop := ∀ ...` as the contract. The checks below never
elaborate the spec again under the instances active at the call site. They compare
propositions, not their proofs. Universe parameters are rigid and paired by
position. Binder names and explicitness are immaterial to kernel conversion.

The dependency check rules out specs constructed from the submitted theorem or
bridge. It cannot establish the human intent of a spec or the independence of
shared background definitions. Prefer a separately maintained spec module.
-/

namespace TsumugiTactic.Specification
open Lean Elab Command

private def resolve (id : Syntax) : CommandElabM Name :=
  liftCoreM <| realizeGlobalConstNoOverloadWithInfo id

private def checked (env : Environment) (name : Name) : CommandElabM ConstantInfo := do
  let some d := env.checked.get.find? name | throwError "Unknown declaration {name}"
  return d

private def statement (env : Environment) (name : Name) (levels : List Level) :
    CommandElabM Expr := do
  let d ← checked env name
  unless d.isTheorem do
    throwError "{name}: expected a theorem"
  unless d.levelParams.length == levels.length do
    throwError "{name}: expected {levels.length} universe parameters, found {d.levelParams.length}"
  return d.instantiateTypeLevelParams levels

def check (thm spec : Name) (bridge : Option Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let s ← checked env spec
  unless s matches .defnInfo { safety := .safe, .. } do
    throwError "{spec}: expected a safe definition of a proposition"
  unless ← ofExceptKernelException (Kernel.isDefEq env {} s.type (mkSort .zero)) do
    throwError "{spec}: expected a closed Prop. Put all quantifiers inside the definition."
  let levels := s.levelParams.map mkLevelParam
  let actual ← statement env thm levels
  let expected := s.instantiateValueLevelParams! levels
  let proofs := #[thm] ++ bridge.toArray
  let deps ← ofExcept (Dependencies.index env #[spec])
  for name in proofs do
    if deps.visited.contains name then
      throwError "{spec}: specification depends on {name}"
  let bad := (← ofExcept (deps.get spec)).filter fun ax => !sharedAxioms.contains ax
  unless bad.isEmpty do
    throwError "{spec}: specification exceeds the shared axiom limit: {bad}"
  for name in proofs do
    let bad ← violations name
    unless bad.isEmpty do
      throwError "{name}: proof exceeds the shared axiom limit: {bad}"
  match bridge with
  | none =>
    unless ← ofExceptKernelException (Kernel.isDefEq env {} actual expected) do
      throwError "{thm}: full statement does not definitionally match {spec}"
  | some name =>
    let cert ← statement env name levels
    let target := mkApp2 (mkConst ``Iff) actual expected
    unless ← ofExceptKernelException (Kernel.isDefEq env {} cert target) do
      throwError "{name}: expected an equivalence from the full statement of {thm} to {spec}"

/-- Require the full theorem type to match a reviewed proposition definition
by kernel conversion. Both declarations must respect the shared axiom limit. -/
elab "#tsumugi_matches " thm:ident spec:ident : command => do
  check (← resolve thm) (← resolve spec) none

/-- Accept a separate proof of `actual ↔ expected` under the shared axiom limit.
An equivalence certificate does not assert definitional equality. -/
elab "#tsumugi_equiv " thm:ident spec:ident " using " bridge:ident : command => do
  check (← resolve thm) (← resolve spec) (some (← resolve bridge))

end TsumugiTactic.Specification
