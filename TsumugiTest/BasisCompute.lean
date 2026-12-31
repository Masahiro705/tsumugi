import Tsumugi.Linear.Basis.Compute
import Tsumugi.Linear.Basis.Standard
import Tsumugi.Algebra.Numbers

/-! Exact, inconsistent, dependent and empty coordinate cases. -/
namespace TsumugiTest.BasisCompute
open Tsumugi
def b : Fin 2 → Fin 3 → Rational := fun j i =>
  if i.val = 0 ∨ i.val = j.val + 1 then 1 else 0
-- columns (1,1,0), (1,0,1)
def S := (linearCombination Rational b).range
theorem basis : S.IsBasis (List.ofFn b) := by
  apply Subspace.isBasis_ofFn_iff.mpr
  refine ⟨?_,rfl⟩
  intro c d e
  funext j
  have h₁ := congrFun e (1 : Fin 3)
  have h₂ := congrFun e (2 : Fin 3)
  change c 0 * 1 + (c 1 * 0 + 0) = d 0 * 1 + (d 1 * 0 + 0) at h₁
  change c 0 * 0 + (c 1 * 1 + 0) = d 0 * 0 + (d 1 * 1 + 0) at h₂
  simp only [mul_one, mul_zero, add_zero, zero_add] at h₁ h₂
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl
  · exact h₁
  · exact h₂

def v (a c d : Rational) : Fin 3 → Rational :=
  fun i => if i.val = 0 then a else if i.val = 1 then c else d
def sample := v (Rational.ofInt 5) (Rational.ofInt 3) (Rational.ofInt 2)
example : (basis.coordinates? sample).map (fun c => (c 0,c 1)) =
    some (Rational.ofInt 3,Rational.ofInt 2) := by decide
theorem sample_mem : sample ∈ S :=
  (basis.coordinates?_isSome_iff sample).mp (by decide)
example : (let c := basis.computedCoordinates.eval sample sample_mem; (c 0,c 1)) =
    (Rational.ofInt 3,Rational.ofInt 2) := by decide
example : (basis.coordinates? (v (Rational.ofInt 5) (Rational.ofInt 3) (Rational.ofInt 4))) = none := by
  apply Option.isNone_iff_eq_none.mp
  decide

-- A general solver may supply a particular solution to a dependent family.
-- It cannot supply a unique basis-coordinate operation without a basis proof.
def repeated : Fin 2 → Fin 3 → Rational := fun _ => b 0
example : ¬ LinearIndependent Rational (List.ofFn repeated) := by
  intro h
  have hinj := (linearIndependent_ofFn_iff Rational repeated).mp h
  let c : Fin 2 → Rational := fun j => if j = 0 then 1 else 0
  let d : Fin 2 → Rational := fun j => if j = 0 then 0 else 1
  have he : linearCombination Rational repeated c = linearCombination Rational repeated d := by
    funext i
    change 1 * repeated 0 i + (0 * repeated 1 i + 0) =
      0 * repeated 0 i + (1 * repeated 1 i + 0)
    simp only [one_mul,zero_mul,add_zero,zero_add]
    rfl
  have e := congrFun (hinj he) 0
  exact one_ne_zero e

example : ((Matrix.ofLinearMap (linearCombination Rational repeated)).solve?
    (v (Rational.ofInt 5) (Rational.ofInt 5) 0)).isSome = true := by decide

example : (basis.coordinates? (v 0 0 0)).map (fun c => (c 0,c 1)) = some (0,0) := by decide
example : (Subspace.IsBasis.coordinates? (b := Matrix.unitVector Rational)
    (Subspace.standard_basis Rational 0) (0 : Fin 0 → Rational)).isSome = true := by decide
end TsumugiTest.BasisCompute
