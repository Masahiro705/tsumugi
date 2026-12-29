import Tsumugi.Logic.UniqueChoice

/-! An optional implementation. Importing `Tsumugi` does not import this module. -/

namespace Tsumugi

universe u

/-- General choice can supply the narrower interface. -/
noncomputable def UniqueChoice.ofClassical : UniqueChoice.{u} where
  select := fun _ h => Classical.choice h

end Tsumugi
