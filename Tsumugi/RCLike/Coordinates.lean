import Tsumugi.RCLike.Frame
import Tsumugi.RCLike.Intrinsic

/-!
# Coordinate computations and independence

Conjugation, its involution law and the quadratic norm are consequences
of the coordinate data. Intrinsic graphs compare even unrelated frames
with the same scalar map.
-/

namespace Tsumugi.RCLike

universe u v
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] {s : ScalarMap R K}

def baseFrame (R : Type u) [CommRing R] : Frame (ScalarMap.identity R) :=
  .real id (fun _ => rfl) (fun _ => rfl)

def extensionFrame (R : Type u) [CommRing R] : Frame (extension R) :=
  .complex AdjoinI.i AdjoinI.i_mul_i id extension_eval extension_eval

namespace Frame

variable (F : Frame s)

def conj (x : K) : K := s.eval F.I (F.coords x).conj

theorem coords_conj (x : K) : F.coords (F.conj x) = (F.coords x).conj := by
  unfold conj
  rcases F.alternatives with ⟨_,h⟩ | ⟨_,h⟩
  · have e : (F.coords x).conj = F.coords x := by
      refine AdjoinI.ext rfl ?_
      change -F.im x = F.im x
      rw [h, neg_zero]
    rw [e, F.build]
  · exact h _

theorem re_conj (x : K) : F.re (F.conj x) = F.re x :=
  by unfold re; rw [F.coords_conj]; rfl

theorem im_conj (x : K) : F.im (F.conj x) = -F.im x :=
  congrArg AdjoinI.im (F.coords_conj x)

def star : Conjugation K where
  toFun := F.conj
  map_add x y := F.ext (by rw [F.re_conj, F.re_add, F.re_add, F.re_conj, F.re_conj])
    (by rw [F.im_conj, F.im_add, F.im_add, F.im_conj, F.im_conj, neg_add])
  map_mul x y := F.coords_injective (by
    rw [F.coords_conj, F.coords_mul, AdjoinI.conj_mul, F.coords_mul, F.coords_conj, F.coords_conj])
  involutive x := F.coords_injective (by rw [F.coords_conj, F.coords_conj, AdjoinI.conj_conj])

theorem conj_scalar (a : R) : F.conj (s a) = s a :=
  F.ext (F.re_conj _) (by rw [F.im_conj, F.im_scalar, neg_zero])

theorem conj_I : F.conj F.I = -F.I := by
  rcases F.alternatives with ⟨e,_⟩ | ⟨_,h⟩
  · rw [e, neg_zero]
    exact F.star.map_zero
  · have hi : F.coords F.I = AdjoinI.i :=
      (congrArg F.coords (s.eval_i _).symm).trans (h _)
    apply F.coords_injective
    rw [F.coords_conj, F.coords_neg, hi]
    exact AdjoinI.ext neg_zero.symm rfl

theorem conj_fixed_iff (two : CancelDouble R) (x : K) :
    F.conj x = x ↔ ∃ a, s a = x := by
  constructor
  · intro h
    apply (F.im_eq_zero_iff x).mp
    have e := F.im_conj x
    rw [h] at e
    apply two
    exact (congrArg (F.im x + ·) e).trans ((add_neg_cancel _).trans (add_zero _).symm)
  · rintro ⟨a,rfl⟩
    exact F.conj_scalar a

theorem conj_spec (x : K) : ConjAt s x (F.conj x) := by
  cases F with
  | real read b r =>
    let G := real (s := s) read b r
    exact .inl ⟨real_model read b r, (b x).symm.trans
      ((G.conj_scalar _).symm.trans (congrArg G.conj (b x)))⟩
  | complex i sq read b r =>
    exact .inr ⟨i, complex_model sq read b r, read x, b x, rfl⟩

theorem isRe (x : K) : IsRe s F.star x (F.re x) := by
  change s (F.re x + F.re x) = x + F.conj x
  apply F.ext
  · rw [F.re_scalar, F.re_add, F.re_conj]
  · rw [F.im_scalar, F.im_add, F.im_conj, add_neg_cancel]

def normSq (x : K) : R := (F.coords x).normSq

theorem normSq_eq (x : K) :
    F.normSq x = F.re x * F.re x + F.im x * F.im x := rfl

theorem mul_conj (x : K) : x * F.conj x = s (F.normSq x) := by
  apply F.coords_injective
  rw [F.coords_mul, F.coords_conj, AdjoinI.mul_conj, F.coords_scalar]
  rfl

theorem isNormSq (x : K) : IsNormSq s F.star x (F.normSq x) := (F.mul_conj x).symm

theorem normSq_mul (x y : K) : F.normSq (x*y) = F.normSq x * F.normSq y :=
  (F.isNormSq _).unique F.model.injective ((F.isNormSq x).mul (F.isNormSq y))

theorem normSq_conj (x : K) : F.normSq (F.conj x) = F.normSq x :=
  (F.isNormSq _).unique F.model.injective (F.isNormSq x).conj

theorem normSq_scalar (a : R) : F.normSq (s a) = a*a := by
  rw [F.normSq_eq, F.re_scalar, F.im_scalar, zero_mul, add_zero]

theorem normSq_eq_zero_iff [AnisotropicSumSquares R] (x : K) :
    F.normSq x = 0 ↔ x = 0 :=
  (AdjoinI.normSq_eq_zero_iff (F.coords x)).trans
    ⟨fun h => F.coords_injective (h.trans F.coords_zero.symm), fun h => h ▸ F.coords_zero⟩

theorem conj_independent (G : Frame s) (x : K) : F.conj x = G.conj x :=
  (F.conj_spec x).unique (G.conj_spec x)

theorem normSq_independent (G : Frame s) (x : K) : F.normSq x = G.normSq x :=
  (F.model.normSq_unique x).unique ⟨_, F.conj_spec x, (F.mul_conj x).symm⟩
    ⟨_, G.conj_spec x, (G.mul_conj x).symm⟩

theorem re_independent (G : Frame s) (two : CancelDouble R) (x : K) :
    F.re x = G.re x :=
  (F.model.re_unique two x).unique ⟨_, F.conj_spec x, F.isRe x⟩
    ⟨_, G.conj_spec x, G.isRe x⟩

end Frame
end Tsumugi.RCLike
