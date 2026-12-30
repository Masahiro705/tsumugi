import Tsumugi.RCLike.Length
import Tsumugi.RCLike.Coordinates

/-!
# A triangle estimate with partial lengths

Only the lengths of the summands must exist. Separate the algebraic
identity, the bound on one mixed term and the final order comparison.
-/

namespace Tsumugi.RCLike.Frame

universe u v
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] {s : ScalarMap R K}
    (F : Frame s)

theorem normSq_add (x y : K) :
    F.normSq (x+y) = F.normSq x + F.normSq y +
      (F.re (x * F.conj y) + F.re (x * F.conj y)) := by
  apply F.model.injective
  have h : s (F.re (x * F.star y) + F.re (x * F.star y)) =
      x * F.star y + F.star (x * F.star y) := F.isRe _
  change s (F.normSq (x+y)) =
    s (F.normSq x + F.normSq y + (F.re (x * F.star y) + F.re (x * F.star y)))
  rw [s.map_add, s.map_add, h, F.star.map_mul, F.star.involutive]
  rw [F.isNormSq, F.isNormSq, F.isNormSq, F.star.map_add, add_mul, mul_add,
    mul_add, mul_comm (F.star x) y, add_comm (y * F.star x), add_add_add_comm]

variable [LE R] {x y : K} {a b : R}

theorem cross_le (ha : IsLength F.normSq x a) (hb : IsLength F.normSq y b)
    (hp : 0 ≤ a*b)
    (lower : ∀ c d : R, c*c ≤ c*c + d*d)
    (compare : ∀ {c d : R}, 0 ≤ d → c*c ≤ d*d → c ≤ d) :
    F.re (x * F.conj y) ≤ a*b := by
  apply compare hp
  rw [mul_mul_mul_comm, ha.2, hb.2, ← F.normSq_conj y, ← F.normSq_mul, F.normSq_eq]
  exact lower _ _

theorem triangle_sq (ha : IsLength F.normSq x a) (hb : IsLength F.normSq y b)
    (hp : 0 ≤ a*b)
    (lower : ∀ c d : R, c*c ≤ c*c + d*d)
    (compare : ∀ {c d : R}, 0 ≤ d → c*c ≤ d*d → c ≤ d)
    (translate : ∀ c {d e : R}, d ≤ e → c+d ≤ c+e)
    (double : ∀ {c d : R}, c ≤ d → c+c ≤ d+d) :
    F.normSq (x+y) ≤ (a+b)*(a+b) := by
  rw [F.normSq_add, add_mul, mul_add, mul_add, ha.2, hb.2, mul_comm b a,
    add_comm (a*b) (F.normSq y), add_add_add_comm (F.normSq x) (a*b)]
  exact translate _ (double (F.cross_le ha hb hp lower compare))

end Tsumugi.RCLike.Frame
