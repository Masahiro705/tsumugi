import Tsumugi.Linear.Basic

/-!
# Finite coordinates without function extensionality

Keep equalities pointwise when no equality of functions is needed.
The first coordinate is peeled off in exactly the order used by fsum.
-/
namespace Tsumugi
universe u v
namespace Coordinates
variable {m : Nat}

def first {k : Nat} : Fin (k+1) := ⟨0, Nat.zero_lt_succ k⟩

def splitFin {k : Nat} {P : Fin (k+1) → Sort u}
    (a : P first) (b : ∀ i : Fin k, P i.succ) (i : Fin (k+1)) : P i :=
  Nat.casesOn (motive := fun j => ∀ h : j < k+1, P ⟨j,h⟩) i.val (fun _ => a)
    (fun j h => b ⟨j, Nat.lt_of_succ_lt_succ h⟩) i.isLt

def cons {U : Type u} (a : U) (x : Fin m → U) : Fin (m+1) → U :=
  splitFin (P := fun _ => U) a x

end Coordinates

/-- A linear combination indexed by occurrences in a list. The pointwise
interface keeps comparison of lengths independent of function extensionality. -/
def listCombination {K : Type u} {V : Type v} [Semiring K] [AddCommMonoid V] [Module K V] :
    (xs : List V) → (Fin xs.length → K) → V
  | [], _ => 0
  | x :: xs, p => p Coordinates.first • x + listCombination xs (fun i => p i.succ)

end Tsumugi
