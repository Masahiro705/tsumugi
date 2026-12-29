import TsumugiTactic.Dependencies

/-! The interactive limit is independently checked against the CI policy. -/

namespace TsumugiTactic
open Lean

/-- Maximum transitive dependencies of a shared mathematical declaration. -/
def sharedAxioms : Array Name := #[``propext, ``Quot.sound]

/-- Read dependencies from declaration bodies even across module boundaries. -/
def directAxioms {m : Type → Type} [Monad m] [MonadEnv m] [MonadError m]
    (decl : Name) : m (Array Name) := do
  ofExcept (Dependencies.reachable (← getEnv) #[decl])

/-- Reachable axioms outside an upper bound, in Lean's canonical order. -/
def violations {m : Type → Type} [Monad m] [MonadEnv m] [MonadError m] (decl : Name)
    (allowed : Array Name := sharedAxioms) : m (Array Name) := do
  return (← directAxioms decl).filter fun ax => !allowed.contains ax

end TsumugiTactic
