import Tsumugi.Algebra.Quadratic
import Tsumugi.RCLike.ResidueRigid

/-!
Compare the exhaustive root/coordinate-unit reference (using the existing
quadratic APIs) with `automorphismRoots`. Both return the entire sorted set
of generator images, not just its cardinality. All inputs have unit
discriminant. The old library did not expose a dedicated enumerator;
this is a reference workload, not an old-vs-new whole-build timing.
Run: lake env lean --run scripts/BenchQuadratic.lean
-/

open Tsumugi Tsumugi.Quadratic Tsumugi.RCLike
open scoped Tsumugi.RCLike.RealPartRigid

@[noinline] private def reference {m : Nat} [NeZero m] (t n : Fin m)
    (xs : List (Fin m)) : List (Quadratic t n) := Id.run do
  let mut out := []
  for a in xs do
    for b in xs do
      let x : Quadratic t n := ⟨a,b⟩
      if x*x = scalar t n t*x + -scalar t n n then
        if xs.any (fun d => b*d == 1) then
          out := x :: out
  return out

@[noinline] private def direct {m : Nat} [NeZero m] (t n : Fin m)
    (xs : List (Fin m)) : List (Quadratic t n) :=
  automorphismRoots t n xs

@[noinline] private def timed {m : Nat} [NeZero m] {t n : Fin m}
    (f : List (Fin m) → List (Quadratic t n)) (xs : List (Fin m)) :
    IO (Nat × Array Nat) := do
  let start ← IO.monoNanosNow
  let result := (f xs).toArray.map fun x => m*x.const.val+x.coeff.val
  let sorted := result.qsort (· < ·)
  let stop ← IO.monoNanosNow
  return (stop-start,sorted)

private def run {m : Nat} [NeZero m] (t n : Fin m) : IO Unit := do
  let xs := List.finRange m
  let mut a := #[]
  let mut b := #[]
  let mut result := #[]
  for i in [:7] do
    let (old,new) ← if i % 2 == 0 then do
      let old ← timed (reference t n) xs
      let new ← timed (direct t n) xs
      pure (old,new)
    else do
      let new ← timed (direct t n) xs
      let old ← timed (reference t n) xs
      pure (old,new)
    unless old.2 == new.2 do
      throw (IO.userError s!"Mismatch at modulus {m}")
    a := a.push old.1
    b := b.push new.1
    result := new.2
  IO.println s!"m={m} t={t.val} n={n.val} results={result} reference_ns={a} direct_ns={b}"

def main : IO Unit := do
  run (0 : Fin 101) 1
  run (0 : Fin 315) 1
  run (1 : Fin 1001) 0
  run (0 : Fin 1001) 1
