import Lean.Util.CollectAxioms

/-! The shared declaration policy lives here so the interactive checker and CI agree. -/

namespace TsumugiTactic
open Lean

/-- Maximum transitive dependencies of a shared mathematical declaration. -/
def sharedAxioms : Array Name := #[``propext, ``Quot.sound]

/-- Reachable axioms outside an upper bound, in Lean's canonical order. -/
def violations {m : Type → Type} [Monad m] [MonadEnv m] (decl : Name)
    (allowed : Array Name := sharedAxioms) : m (Array Name) := do
  return (← collectAxioms decl).filter fun ax => !allowed.contains ax

end TsumugiTactic
