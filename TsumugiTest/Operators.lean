import TsumugiTactic.Semantics.Operators
import Lean.Elab.Command

/-! Test operator selection independently of the whole-statement traversal. -/

namespace TsumugiTest.Operators
open Lean Elab Command Meta TsumugiTactic.Semantics

private def expectReview (stx : Syntax) (expected : Bool) : CommandElabM Unit :=
  liftTermElabM do
    let term ← Term.elabTermAndSynthesize stx none
    let term ← instantiateMVars term
    if term.hasMVar then throwError "unfinished operator fixture"
    lambdaTelescope term fun _ e => do
      let issue ← operatorIssue? e
      unless issue.isSome == expected do
        throwErrorAt stx "unexpected operator check for {e}: {issue}"

local elab "#op_ok " t:term : command => expectReview t false
local elab "#op_review " t:term : command => expectReview t true

#op_ok fun (a b : Nat) => a + b
#op_ok fun (a b : Int) => a - b
#op_ok fun (a b : Int) => a * b
#op_ok fun (a b : Nat) => a / b
#op_ok fun (a b : Int) => a / b
#op_ok fun (a b : Nat) => a % b
#op_ok fun (a b : Int) => a % b
#op_ok fun (a : Int) => -a
#op_ok fun (a b : Nat) => a ^ b
#op_ok fun (a : Int) (b : Nat) => a ^ b
#op_ok fun (a : Int) (b : Nat) => Pow.pow a b
#op_ok fun (a : Int) (b : Nat) => NatPow.pow a b
#op_ok fun (a b : Nat) => a < b
#op_ok fun (a b : Int) => a ≤ b
#op_ok fun (a b : Nat) => a ≥ b
#op_ok fun (a b : Int) => a > b
#op_ok fun (a : Nat) => (a : Int)
#op_ok fun (a : Nat) => (Nat.cast a : Nat)
#op_ok fun (a : Int) => (Int.cast a : Int)
#op_ok fun (a b : Fin 3) => a + b
#op_ok fun (α : Type) [Add α] (a b : α) => a + b

section
  local instance : Add Nat := ⟨fun a b => Nat.add a b⟩
  #op_ok fun (a b : Nat) => a + b
end

section
  local instance : Add Nat := ⟨Nat.mul⟩
  #op_review fun (a b : Nat) => a + b
  #op_review Add.add (0 : Nat) 0
  #op_review (0 : Nat) + 0
end

def Alias := Nat

section
  local instance : HAdd Alias Alias Alias := ⟨Nat.sub⟩
  #op_review fun (a b : Alias) => a + b
end

section
  local instance : Sub Int := ⟨Int.add⟩
  local instance : HMul Nat Nat Nat := ⟨Nat.add⟩
  local instance : Div Int := ⟨Int.emod⟩
  local instance : Mod Nat := ⟨Nat.div⟩
  #op_review fun (a b : Int) => a - b
  #op_review fun (a b : Nat) => a * b
  #op_review fun (a b : Int) => a / b
  #op_review fun (a b : Nat) => a % b
end

section
  local instance : LE Int := ⟨Int.lt⟩
  local instance : LT Nat := ⟨Nat.le⟩
  #op_review fun (a b : Int) => a ≤ b
  #op_review fun (a b : Int) => a ≥ b
  #op_review fun (a b : Nat) => a < b
  #op_review fun (a b : Nat) => a > b
end

section
  local instance : Neg Int := ⟨fun x => x⟩
  local instance : Pow Int Nat := ⟨fun a _ => a⟩
  local instance : NatCast Int := ⟨fun _ => 0⟩
  #op_review fun (a : Int) => -a
  #op_review fun (a : Int) (b : Nat) => a ^ b
  #op_review fun (a : Int) (b : Nat) => Pow.pow a b
  #op_review fun (a : Nat) => (a : Int)
end

section
  local instance : NatCast Nat := ⟨Nat.succ⟩
  local instance : IntCast Int := ⟨Int.neg⟩
  #op_review fun (a : Nat) => (NatCast.natCast a : Nat)
  #op_review fun (a : Int) => (Int.cast a : Int)
end

#op_review fun [Add Nat] (a b : Nat) => a + b
#op_ok fun (a b : Nat) => a + b

end TsumugiTest.Operators
