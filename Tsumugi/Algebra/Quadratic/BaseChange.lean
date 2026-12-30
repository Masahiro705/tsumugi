import Tsumugi.Algebra.Quadratic.Universal

/-! The square formed by the two scalar inclusions and the map on
coefficients is a pushout of commutative rings, with pointwise uniqueness.
No tensor-product construction or injective base change is required. -/

namespace Tsumugi.Quadratic
open RCLike
universe u v w
variable {R : Type u} {S : Type v} {A : Type w} [CommRing R] [CommRing S] [CommRing A]
  {t n : R}

theorem map_scalar (s : ScalarMap R S) (a : R) :
    map s (scalar t n a) = scalar (s t) (s n) (s a) := ext rfl s.map_zero

theorem map_gen (s : ScalarMap R S) :
    map s (gen : Quadratic t n) = gen := ext s.map_zero s.map_one

variable (s : ScalarMap R S) (g : ScalarMap S A) (f : ScalarMap (Quadratic t n) A)

/-- The induced morphism out of the changed presentation. -/
def descend (h : ∀ a, f (scalar t n a) = g (s a)) :
    ScalarMap (Quadratic (s t) (s n)) A :=
  lift g (f gen) (by
    rw [← f.map_mul, gen_sq, f.map_add, f.map_mul, f.map_neg, h, h])

theorem descend_scalar (h : ∀ a, f (scalar t n a) = g (s a)) (b : S) :
    descend s g f h (scalar (s t) (s n) b) = g b := eval_scalar _ _ _

theorem descend_map (h : ∀ a, f (scalar t n a) = g (s a)) (x : Quadratic t n) :
    descend s g f h (map s x) = f x := by
  change g (s x.const) + g (s x.coeff)*f gen = f x
  rw [← h, ← h, ← f.map_mul, ← f.map_add, decompose]

theorem descend_unique (h : ∀ a, f (scalar t n a) = g (s a))
    (k : ScalarMap (Quadratic (s t) (s n)) A)
    (hg : ∀ b, k (scalar (s t) (s n) b) = g b)
    (hf : ∀ x, k (map s x) = f x) (y : Quadratic (s t) (s n)) :
    k y = descend s g f h y :=
  lift_unique k hg (((congrArg k (map_gen s (t := t) (n := n))).symm).trans (hf gen)) y

end Tsumugi.Quadratic
