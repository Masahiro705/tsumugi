import Tsumugi.Analysis.CalculusRules

/-!
# Evaluating a polynomial and its derivative together

Coefficients are in ascending order. A single pass returns the polynomial
value and the formal derivative value. The second component satisfies the
analytic derivative relation over every commutative topological ring here.
-/

namespace Tsumugi.Horner
universe u

section Evaluation
variable {R : Type u} [Zero R] [Add R] [Mul R]

/-- The list [a,b,c] represents a + x * (b + x * (c + x * 0)). -/
def eval : List R → R → R
  | [], _ => 0
  | c :: cs, x => c + x * eval cs x

/-- No choice of a derivative from its graph is involved. -/
def evalDeriv : List R → R → R × R
  | [], _ => (0, 0)
  | c :: cs, x =>
    let z := evalDeriv cs x
    (c + x * z.1, z.1 + x * z.2)

theorem evalDeriv_fst (cs : List R) (x : R) : (evalDeriv cs x).1 = eval cs x := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change c + x * (evalDeriv cs x).1 = c + x * eval cs x
    rw [ih]

end Evaluation

variable {R : Type u} [CommRing R] [Neighborhood R] [ContinuousAdd R] [ContinuousMul R]

theorem hasDerivWithinAt (cs : List R) (s : R → Prop) (x : R) :
    HasDerivWithinAt (eval cs) (evalDeriv cs x).2 s x := by
  induction cs with
  | nil => exact hasDerivWithinAt_const 0 s x
  | cons c cs ih =>
    have h := (hasDerivWithinAt_const c s x).add ((hasDerivWithinAt_id s x).mul ih)
    rw [one_mul, zero_add, ← evalDeriv_fst cs x] at h
    exact h

theorem hasDerivAt (cs : List R) (x : R) :
    HasDerivAt (eval cs) (evalDeriv cs x).2 x := hasDerivWithinAt cs _ x

/-- The certified result agrees with every implementation of unique description
when enough increments can be cancelled. -/
theorem graph [Separated R] (cs : List R) (uc : UniqueDescription R)
    {s : R → Prop} {x : R} (h : RegularApproach s x) :
    (derivWithin (eval cs) s uc).Graph x (evalDeriv cs x).2 :=
  (derivWithin_graph_iff uc h).mpr (hasDerivWithinAt cs s x)

end Tsumugi.Horner
