import Lean.Meta.Basic
import Lean.Meta.WHNF

/-!
# Numeric meaning

Compare the whole expression, including the instance, with a raw Nat or an
Int constructor. Never use instance search in the scope under examination
to build the expected interpretation.
-/
namespace TsumugiTactic.Semantics
open Lean Meta

inductive Severity where
  | mismatch
  | unresolved
  | info
  deriving BEq, Inhabited

structure Finding where
  severity : Severity
  code : String
  detail : String
  deriving Inhabited

def Finding.blocks (f : Finding) : Bool := f.severity != .info

def Finding.render (f : Finding) : String :=
  let label := match f.severity with
    | .mismatch => "mismatch"
    | .unresolved => "unresolved"
    | .info => "info"
  s!"[{f.code} {label}] {f.detail}"

def sameValue (a b : Expr) : MetaM Bool := do
  if a.hasMVar || b.hasMVar || a.hasLooseBVars || b.hasLooseBVars then
    throwError "semantic comparison requires instantiated expressions"
  match Kernel.isDefEq (← getEnv) (← getLCtx) a b with
  | .ok r => return r
  | .error _ => throwError "kernel comparison failed during semantic audit"

private def headValue (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok r => return r.consumeMData
  | .error _ => throwError "kernel reduction failed during semantic audit"

private def magnitude? (v : Expr) : MetaM (Option Nat) := do
  let mut e := v
  for i in [:1024] do
    let x ← headValue e
    if let .lit (.natVal n) := x then return some (n + i)
    if x.isConstOf ``Nat.zero then return some i
    unless x.isAppOfArity ``Nat.succ 1 do return none
    e := x.appArg!
  return none

def numericType? (ty : Expr) : MetaM (Option Name) := do
  if ty.hasMVar || ty.hasLooseBVars then return none
  let ty := ty.consumeMData
  let t ← if ty.isConstOf ``Nat || ty.isConstOf ``Int then pure ty else headValue ty
  if t.isConstOf ``Nat then return some ``Nat
  if t.isConstOf ``Int then return some ``Int
  return none

/-- Read a reducible Nat or Int, rechecking the result against the original
expression. No evaluation of compiled user code or untrusted numeral projections. -/
def readInteger? (e : Expr) : MetaM (Option Int) := do
  if e.hasMVar || e.hasLooseBVars then return none
  let some ty ← numericType? (← inferType e) | return none
  if ty == ``Nat then
    let some n ← magnitude? e | return none
    if ← sameValue e (mkRawNatLit n) then return some (.ofNat n)
    return none
  let v ← headValue e
  let neg := v.isAppOfArity ``Int.negSucc 1
  unless neg || v.isAppOfArity ``Int.ofNat 1 do return none
  let some n ← magnitude? v.appArg! | return none
  let ctor := if neg then ``Int.negSucc else ``Int.ofNat
  unless ← sameValue e (mkApp (mkConst ctor) (mkRawNatLit n)) do return none
  return some (if neg then .negSucc n else .ofNat n)

/-- Inspect a single numeral before any reduction erases the literal index. -/
def numeralIssue? (e : Expr) (report := false) : MetaM (Option Finding) := do
  unless e.isAppOfArity ``OfNat.ofNat 3 do return none
  let args := e.getAppArgs
  let some ty ← numericType? args[0]! | return none
  let idx := args[1]!.consumeMData
  let expected := if ty == ``Nat then idx else mkApp (mkConst ``Int.ofNat) idx
  let index := match idx with
    | .lit (.natVal n) => toString n
    | _ => "(computed index)"
  if ← sameValue e expected then
    if report then
      let base := if ty == ``Nat then ``instOfNatNat else ``instOfNat
      if !args[2]!.consumeMData.getAppFn.isConstOf base then
        return some ⟨.info, "TS-INSTANCE", s!"{ty} literal {index} uses another instance with the standard value"⟩
    return none
  if let some actual ← readInteger? e then
    if let .lit (.natVal n) := idx then
      if actual != Int.ofNat n then
        return some ⟨.mismatch, "TS-NUM", s!"{ty} literal {n} denotes {actual}"⟩
  return some ⟨.unresolved, "TS-NUM",
    s!"cannot certify the standard value of {ty} literal {index}"⟩

end TsumugiTactic.Semantics
