import TsumugiTest.DirectionExamples
import Tsumugi.RCLike
import TsumugiTest.Orthogonal

/-!
# Scalar regression tests

The same theorem is checked on a ring, a field and a nonreduced
characteristic-two example. All finite computations use kernel reduction.
-/

namespace TsumugiTest.Scalars
open Tsumugi Tsumugi.RCLike

universe u v w
variable {R : Type u} {K : Type v} {V : Type w}

-- Freeze the new representation independently of the old classification.
-- The former is definitional. The latter has to be proved.
example [CommRing R] [CommRing K] (s : ScalarMap R K) :
    IsRCLike s = (letI := s.module
      ∃ ds : List K, (LinearIndependent R (1 :: ds) ∧
        ∀ x : K, x ∈ Subspace.span R (1 :: ds)) ∧
        (∀ e ∈ ds, e*e = -1) ∧ ds.Pairwise (fun e v => ∃ a, s a = v*e)) := rfl

example : ∀ {A : Type u} {B : Type v} [CommRing A] [CommRing B] {s : ScalarMap A B},
    IsRCLike s ↔ IsReal s ∨ ∃ i, IsComplex s i :=
  @IsRCLike.classification

section
variable [Semiring K] [AddCommMonoid V] [Module K V]

example (B : SymmetricForm K V) : HermitianForm (Conjugation.identity K) V :=
  ⟨B.pair, B.symm⟩

example (c : Conjugation K) (B : HermitianForm c V) (x y : V)
    (h : B.pair x y = 0) : B.pair (x+y) (x+y) = B.pair x x + B.pair y y :=
  B.pythagoras h

end

section
variable [CommRing R] [CommRing K] {s : ScalarMap R K} (F G : Frame s)

example (h : IsRCLike s) (x : K) : HasUnique (ConjAt s x) := h.conj_unique x
example (h : IsRCLike s) (x : K) : HasUnique (NormSqAt s x) := h.normSq_unique x
example (x : K) : F.normSq x = G.normSq x := F.normSq_independent G x
example (two : CancelDouble R) (x : K) : F.re x = G.re x := F.re_independent G two x
example (x : K) : F.im x = -F.re (x * F.I) := F.im_eq_neg_re_mul_I x
example (x : K) : F.flip.flip.coords x = F.coords x := by
  rw [Frame.flip_coords, Frame.flip_coords, AdjoinI.conj_conj]

example [IsField R] (h : IsRCLike s) :
    IsField K ↔ ∀ j, IsComplex s j → ∀ a : R, a*a ≠ -1 := h.isField_iff

example [AddCommMonoid V] [Module K V] (g : BaseDual s V) (x : V) :
    F.flip.lift g x = F.lift g x := F.lift_flip g x
example [AddCommMonoid V] [Module K V] (f : LinearMap K V K) (x : V) :
    F.lift (F.realPart f) x = f x := F.lift_realPart f x

end

example : (baseFrame Int).I = 0 := rfl
example : (baseFrame Int).normSq (-3) = 9 := by decide
example : (extensionFrame Int).im ((⟨1,2⟩ : AdjoinI Int) * ⟨3,4⟩) = 10 := by decide

abbrev Fq := extensionFrame Rational
def z : GaussianRational := ⟨Rational.ofInt 3, Rational.ofInt 4⟩

example : Fq.I = AdjoinI.i := rfl
example : Fq.flip.im z = Rational.ofInt (-4) := by decide
example : Fq.flip.normSq z = Rational.ofInt 25 := by decide
example : IsLength Fq.normSq z (Rational.ofInt 5) := by constructor <;> decide
example : ¬ ∃ a, IsLength Fq.normSq (1 + Fq.I) a := gaussian_one_add_i_no_length
example : IsField GaussianRational := (extension_model Rational).isField
example : ¬ IsField (AdjoinI GaussianRational) :=
  fun hf => (extension_model GaussianRational).isField_iff.mp hf _ AdjoinI.i_mul_i

example : @Field.inv GaussianRational
    (Fq.toField (fun _ _ => no_root_of_anisotropic)) Fq.I (by decide) = -Fq.I := by decide

example : (rationalCone.image (extension Rational)).le z (z + 1) :=
  (gaussian_le_iff _ _).mpr (by constructor <;> decide)
example : ¬ (rationalCone.image (extension Rational)).le 0 Fq.I :=
  (incomparable_i rationalCone).1

-- The existing bilinear dot product vanishes on (1,i). The Hermitian
-- self-pairing is two. The empty family is checked separately.
example : (SymmetricForm.dot GaussianRational 2).pair Orthogonal.isotropic Orthogonal.isotropic = 0 :=
  by decide
example : (HermitianForm.dot Fq.star 2).pair Orthogonal.isotropic Orthogonal.isotropic =
    AdjoinI.ofScalar (Rational.ofInt 2) := by decide
example : (HermitianForm.dot Fq.star 0).pair 0 0 = 0 := rfl

-- One Pythagorean equality alone misses an imaginary cross term.
abbrev B := HermitianForm.scalar Fq.star
example : B.pair (1+Fq.I) (1+Fq.I) = B.pair 1 1 + B.pair Fq.I Fq.I := by decide
example : B.pair 1 Fq.I ≠ 0 := by decide
example : Fq.star.TraceSeparates := Fq.traceSeparates (cancelDouble_of_isField (by decide))

section CharacteristicTwo

attribute [local instance] TsumugiTest.DirectionExamples.boolRing

-- The nilpotent ε = 1 + i in F₂[i] gives a second generator j = ε + I
-- of F₂[i][I]. This is an invertible change of coordinates, distinct
-- from changing the sign of I.
private abbrev A := AdjoinI Bool
private abbrev D := AdjoinI A
private def j : D := ⟨1 + AdjoinI.i, 1⟩

private theorem change_twice (x : D) :
    (extension A).eval j ((extension A).eval j x) = x := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private def shifted : Frame (extension A) :=
  .complex j (by decide) ((extension A).eval j) change_twice change_twice

example : ¬ CancelDouble A := fun h => (by decide : (0 : A) ≠ 1) (h (by decide))
example : shifted.I ≠ (extensionFrame A).I ∧ shifted.I ≠ -(extensionFrame A).I :=
  by constructor <;> decide
example : shifted.re AdjoinI.i ≠ (extensionFrame A).re AdjoinI.i := by decide
example (x : D) : shifted.conj x = (extensionFrame A).conj x :=
  shifted.conj_independent _ x
example (x : D) : shifted.normSq x = (extensionFrame A).normSq x :=
  shifted.normSq_independent _ x

end CharacteristicTwo
end TsumugiTest.Scalars
