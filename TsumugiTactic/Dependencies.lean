import Lean.Util.CollectAxioms

/-!
# Declaration dependencies, independent of imported axiom summaries

Read the checked environment in a file with private imports. For one query we
only need reachability. For a batch, propagate each actual axiom backwards
through the reference graph. In particular an unfinished visit to a constructor
is never cached as an empty result for its parent type.
-/

namespace TsumugiTactic.Dependencies
open Lean

def bodyRefs : ConstantInfo → Array Name
  | .defnInfo d => d.value.getUsedConstants
  | .thmInfo d => d.value.getUsedConstants
  | .opaqueInfo d => d.value.getUsedConstants
  | .inductInfo d => d.ctors.toArray
  | _ => #[]

def refs (d : ConstantInfo) : Array Name :=
  d.type.getUsedConstants ++ bodyRefs d

private def checkedEnv (env : Environment) : Except String Kernel.Environment := do
  if env.header.isModule then
    throw "Independent axiom audit needs private imports. Use a separate audit file without a module header."
  return (env.setExporting false).checked.get

private def lookup (env : Kernel.Environment) (c : Name) : Except String ConstantInfo := do
  let some d := env.find? c | throw s!"Missing declaration in axiom audit: {c}"
  return d

/-- Union of axiom dependencies, with one visited set per query. -/
def reachable (env : Environment) (roots : Array Name) : Except String (Array Name) := do
  let kernel ← checkedEnv env
  let mut pending := roots
  let mut seen : NameSet := {}
  let mut result := #[]
  while let some c := pending.back? do
    pending := pending.pop
    if seen.contains c then continue
    seen := seen.insert c
    let d ← lookup kernel c
    if let .axiomInfo _ := d then result := result.push c
    for dep in refs d do
      if !seen.contains dep then pending := pending.push dep
  return result.qsort Name.lt

/-- A table for the roots and their complete transitive closure. -/
structure Index where
  visited : NameSet
  uses : NameMap NameSet

/-- Unknown declarations must not be classified as axiom-free. -/
def Index.get (idx : Index) (name : Name) : Except String (Array Name) := do
  unless idx.visited.contains name do throw s!"Unindexed declaration: {name}"
  return (idx.uses.getD name {}).toArray.qsort Name.lt

/-- Compute the least fixed point, with each pair (declaration, axiom)
propagating at most once. This handles arbitrary cycles without recursion. -/
def index (env : Environment) (roots : Array Name) : Except String Index := do
  let kernel ← checkedEnv env
  let mut pending := roots
  let mut seen : NameSet := {}
  let mut parents : NameMap (Array Name) := {}
  let mut queue : Array (Name × Name) := #[]
  while let some c := pending.back? do
    pending := pending.pop
    if seen.contains c then continue
    seen := seen.insert c
    let d ← lookup kernel c
    if let .axiomInfo _ := d then queue := queue.push (c,c)
    for dep in refs d do
      parents := parents.insert dep ((parents.getD dep #[]).push c)
      if !seen.contains dep then pending := pending.push dep
  let mut uses : NameMap NameSet := {}
  while let some (c,ax) := queue.back? do
    queue := queue.pop
    let old := uses.getD c {}
    if old.contains ax then continue
    uses := uses.insert c (old.insert ax)
    for p in parents.getD c #[] do
      queue := queue.push (p,ax)
  return ⟨seen, uses⟩

end TsumugiTactic.Dependencies
