import TsumugiTest.GroupSearch

/-!
Run with `lake env lean --run scripts/BenchSylow.lean`.
The three functions answer the same query. The specification enumerates
everything before taking the head. Timings are diagnostic only.
-/

open Tsumugi TsumugiTest.GroupSearch

@[noinline]
private def timeOne (query : Listing C18 → Nat → Bool) (c : Listing C18)
    (k : Nat) : IO Nat := do
  let sink ← IO.mkRef false
  let start ← IO.monoNanosNow
  sink.set (query c k)
  let stop ← IO.monoNanosNow
  unless ← sink.get do throw (IO.userError "missing subgroup of order 9")
  return stop - start

private def measureSearch (name : String) (query : Listing C18 → Nat → Bool) : IO Unit := do
  let mut samples := #[]
  for _ in [:5] do
    samples := samples.push (← timeOne query cyclic18 9)
  let sorted := samples.qsort (· < ·)
  IO.println s!"C18, k=9, {name}, median of five (ns) {sorted[2]!}, samples {samples}"

def main : IO Unit := do
  measureSearch "original list" (fun c k => (c.subgroupSpec k).head?.isSome)
  measureSearch "pruned list" (fun c k => (c.subgroups k).head?.isSome)
  measureSearch "first only" (fun c k => (c.firstSubgroup? k).isSome)
