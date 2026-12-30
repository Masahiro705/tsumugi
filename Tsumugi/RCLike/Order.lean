import Tsumugi.RCLike.Cone
import Tsumugi.RCLike.Coordinates

/-!
# Ordering a scalar extension by its real increments

The image cone is defined without coordinates. Only its coordinate description
uses a frame. Pointedness and injectivity suffice for antisymmetry.
-/

namespace Tsumugi.RCLike

universe u v

namespace Cone

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K]

def image (C : Cone R) (s : ScalarMap R K) : Cone K where
  nonneg x := ∃ a, C.nonneg a ∧ s a = x
  zero := ⟨0, C.zero, s.map_zero⟩
  add := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a+b, C.add ha hb, s.map_add a b⟩

theorem image_pointed {C : Cone R} (p : C.Pointed) {s : ScalarMap R K}
    (inj : Function.Injective s) : (C.image s).Pointed := by
  rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ e
  have hz := inj ((s.map_add a b).trans (e.trans s.map_zero.symm))
  exact (congrArg s (p ha hb hz)).trans s.map_zero

theorem scalar_le_iff (C : Cone R) {s : ScalarMap R K} (inj : Function.Injective s)
    (a b : R) : (C.image s).le (s a) (s b) ↔ C.le a b := by
  constructor
  · rintro ⟨_, ⟨d, hd, rfl⟩, e⟩
    exact ⟨d, hd, inj ((s.map_add a d).trans e)⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨s d, ⟨d, hd, rfl⟩, (s.map_add a d).symm⟩

end Cone

variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] {s : ScalarMap R K}

theorem Frame.le_iff (F : Frame s) (C : Cone R) (x y : K) :
    (C.image s).le x y ↔ C.le (F.re x) (F.re y) ∧ F.im x = F.im y := by
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨⟨a, ha, by rw [F.re_add, F.re_scalar]⟩,
      by rw [F.im_add, F.im_scalar, add_zero]⟩
  · rintro ⟨⟨a, ha, e⟩, d⟩
    exact ⟨s a, ⟨a, ha, rfl⟩, F.ext (by rw [F.re_add, F.re_scalar, e])
      (by rw [F.im_add, F.im_scalar, add_zero, d])⟩

theorem Frame.mul_conj_nonneg (F : Frame s) (C : Cone R)
    (sq : ∀ a, C.nonneg (a*a)) (x : K) : (C.image s).nonneg (x * F.conj x) :=
  ⟨F.normSq x, C.add (sq (F.re x)) (sq (F.im x)), (F.mul_conj x).symm⟩

/-- Even a total base order gives incomparable elements in a proper extension. -/
theorem incomparable_i [NontrivialSemiring R] (C : Cone R) :
    ¬ (C.image (extension R)).le 0 AdjoinI.i ∧
    ¬ (C.image (extension R)).le AdjoinI.i 0 :=
  ⟨fun h => zero_ne_one (((extensionFrame R).le_iff C _ _).mp h).2,
   fun h => one_ne_zero (((extensionFrame R).le_iff C _ _).mp h).2⟩

def rationalCone : Cone Rational where
  nonneg a := 0 ≤ a
  zero := Rational.le_refl _
  add := by
    intro a b ha hb
    have e := (Rational.add_le_add_left a).mpr hb
    rw [add_zero] at e
    exact Rational.le_trans ha e

theorem rationalCone_le_iff (a b : Rational) : rationalCone.le a b ↔ a ≤ b := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    have e := (Rational.add_le_add_left a).mpr hd
    rwa [add_zero] at e
  · intro h
    have e := (Rational.add_le_add_left (-a)).mpr h
    rw [neg_add_cancel] at e
    exact ⟨-a+b, e, by rw [← add_assoc, add_neg_cancel, zero_add]⟩

theorem rationalCone_pointed : rationalCone.Pointed :=
  fun {a _} ha hb e => Rational.le_antisymm ((rationalCone_le_iff a 0).mp ⟨_, hb, e⟩) ha

theorem gaussian_le_iff (x y : GaussianRational) :
    (rationalCone.image (extension Rational)).le x y ↔ x.re ≤ y.re ∧ x.im = y.im :=
  ((extensionFrame Rational).le_iff rationalCone x y).trans
    (and_congr (rationalCone_le_iff _ _) Iff.rfl)

end Tsumugi.RCLike
