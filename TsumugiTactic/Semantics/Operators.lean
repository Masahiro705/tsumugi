import Lean.Meta.Basic

/-!
# Checking the selected arithmetic operation

Compare functions before applying the operands. Testing only the value at the
written inputs misses e.g. multiplication in place of addition at (0, 0).
Use fixed constants from Init, never instance search in the audited context.
-/

namespace TsumugiTactic.Semantics
open Lean Meta

private def binary? (op : Name) : Option (Name × Name) :=
  match op with
  | ``HAdd.hAdd | ``Add.add => some (``Nat.add, ``Int.add)
  | ``HSub.hSub | ``Sub.sub => some (``Nat.sub, ``Int.sub)
  | ``HMul.hMul | ``Mul.mul => some (``Nat.mul, ``Int.mul)
  | ``HDiv.hDiv | ``Div.div => some (``Nat.div, ``Int.ediv)
  | ``HMod.hMod | ``Mod.mod => some (``Nat.mod, ``Int.emod)
  | ``HPow.hPow | ``Pow.pow | ``NatPow.pow => some (``Nat.pow, ``Int.pow)
  | ``LT.lt | ``GT.gt => some (``Nat.lt, ``Int.lt)
  | ``LE.le | ``GE.ge => some (``Nat.le, ``Int.le)
  | _ => none

private def unary (op : Name) : Bool :=
  match op with
  | ``Neg.neg | ``Nat.cast | ``NatCast.natCast | ``Int.cast | ``IntCast.intCast => true
  | _ => false

private def unaryRef? (op ty : Name) : Option Expr :=
  if op == ``Neg.neg then
    if ty == ``Int then some (mkConst ``Int.neg) else none
  else if op == ``Nat.cast || op == ``NatCast.natCast then
    if ty == ``Int then some (mkConst ``Int.ofNat) else some (mkLambda `x .default (mkConst ty) (.bvar 0))
  else if ty == ``Int then some (mkLambda `x .default (mkConst ty) (.bvar 0))
  else none

private def reference? (e : Expr) (op ty : Name) : MetaM (Option Expr) := do
  if unary op then return unaryRef? op ty
  let some (natOp, intOp) := binary? op | return none
  let ref := if ty == ``Nat then natOp else intOp
  -- H-op: α, β, γ, instance, x, y. Pow: α, β, instance, x, y.
  -- Only check standard signatures. In particular, Int powers take a Nat.
  if e.getAppNumArgs >= 5 then
    let rhs := if natOp == ``Nat.pow then ``Nat else ty
    unless (← whnf (e.getArg! 1)).isConstOf rhs do return none
  if e.getAppNumArgs == 6 then
    unless (← whnf (e.getArg! 2)).isConstOf ty do return none
  if op == ``GT.gt || op == ``GE.ge then
    return some (mkLambda `x .default (mkConst ty) (mkLambda `y .default (mkConst ty)
      (mkApp2 (mkConst ref) (.bvar 0) (.bvar 1))))
  return some (mkConst ref)

/-- Inspect a single fully applied operator with its binders opened in the
current context. A result means the standard function was not confirmed by
kernel conversion. This does not prove the two functions differ extensionally.
Unsupported signatures and partial applications are skipped. -/
def operatorIssue? (e : Expr) : MetaM (Option String) := do
  let e := e.consumeMData
  let some op := e.getAppFn.constName? | return none
  let arity := match op with
    | ``HAdd.hAdd | ``HSub.hSub | ``HMul.hMul | ``HDiv.hDiv | ``HMod.hMod | ``HPow.hPow => 6
    | ``Pow.pow => 5
    | _ => if unary op then 3 else if (binary? op).isSome then 4 else 0
  unless arity != 0 && e.getAppNumArgs == arity do return none
  let fn := if arity == 3 then e.appFn! else e.appFn!.appFn!
  if fn.hasLooseBVars || fn.hasMVar then return some s!"{op}: unresolved operator"
  withTransparency .all do
    let ty := (← whnf (e.getArg! 0)).consumeMData
    unless ty.isConstOf ``Nat || ty.isConstOf ``Int do return none
    let some ref ← reference? e op ty.constName! | return none
    match Kernel.isDefEq (← getEnv) (← getLCtx) fn ref with
    | .ok true => return none
    | .ok false => return some s!"{op} on {ty.constName!}: not definitionally equal to the standard operator"
    | .error _ => return some s!"{op} on {ty.constName!}: kernel comparison inconclusive"

end TsumugiTactic.Semantics
