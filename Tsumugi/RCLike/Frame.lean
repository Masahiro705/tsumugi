import Tsumugi.RCLike.Model

/-!
# Explicit scalar coordinates

Each constructor supplies just an inverse to a fixed evaluation map.
For a complex frame the generator also satisfies i² = −1. No inverse
operation on scalars, order, equality test or choice is required.
-/

namespace Tsumugi.RCLike

universe u v
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K]

inductive Frame (s : ScalarMap R K) where
  | real (read : K → R) (build : ∀ x, s (read x) = x) (recover : ∀ a, read (s a) = a)
  | complex (i : K) (sq : i*i = -1) (read : K → AdjoinI R)
      (build : ∀ x, s.eval i (read x) = x) (recover : ∀ p, read (s.eval i p) = p)

variable {s : ScalarMap R K} {i : K}

/-- Unique choice can recover coordinates in a specified model. It does
not pick an orientation or convert a disjunction into a data tag. -/
def IsReal.frame (h : IsReal s) (uc : UniqueChoice.{u}) : Frame s :=
  .real (uc.chooseFn h) (uc.chooseFn_spec h) (fun a => uc.choose_eq (h (s a)) rfl)

def IsComplex.frame (h : IsComplex s i) (uc : UniqueChoice.{u}) : Frame s :=
  .complex i h.1 (uc.chooseFn h.2) (uc.chooseFn_spec h.2)
    (fun p => uc.choose_eq (h.2 (s.eval i p)) rfl)

namespace Frame

variable (F : Frame s)

def I : K := match F with
  | .real .. => 0
  | .complex j .. => j

def coords (x : K) : AdjoinI R := match F with
  | .real read .. => AdjoinI.ofScalar (read x)
  | .complex _ _ read .. => read x

def re (x : K) : R := (F.coords x).re
def im (x : K) : R := (F.coords x).im

theorem build (x : K) : s.eval F.I (F.coords x) = x := by
  cases F with
  | real read b _ => exact (s.eval_ofScalar 0 _).trans (b x)
  | complex _ _ _ b _ => exact b x

theorem decompose (x : K) : s (F.re x) + s (F.im x) * F.I = x := F.build x

theorem coords_injective : Function.Injective F.coords :=
  fun {x y} e => (F.build x).symm.trans ((congrArg (s.eval F.I) e).trans (F.build y))

theorem ext {x y : K} (hr : F.re x = F.re y) (hi : F.im x = F.im y) : x = y :=
  F.coords_injective (AdjoinI.ext hr hi)

theorem coords_scalar (a : R) : F.coords (s a) = AdjoinI.ofScalar a := by
  cases F with
  | real _ _ r => exact congrArg AdjoinI.ofScalar (r a)
  | complex j _ read _ r =>
    exact (congrArg read (s.eval_ofScalar j a).symm).trans (r _)

theorem re_scalar (a : R) : F.re (s a) = a := congrArg AdjoinI.re (F.coords_scalar a)
theorem im_scalar (a : R) : F.im (s a) = 0 := congrArg AdjoinI.im (F.coords_scalar a)

theorem coords_zero : F.coords 0 = 0 := s.map_zero ▸ F.coords_scalar 0
theorem coords_one : F.coords 1 = 1 := s.map_one ▸ F.coords_scalar 1

theorem real_model (read : K → R) (b : ∀ x, s (read x) = x)
    (r : ∀ a, read (s a) = a) : IsReal s :=
  fun x => ⟨⟨read x,b x⟩, fun {a d} ha hd =>
    (r a).symm.trans ((congrArg read (ha.trans hd.symm)).trans (r d))⟩

theorem complex_model (sq : i*i = -1) (read : K → AdjoinI R)
    (b : ∀ x, s.eval i (read x) = x) (r : ∀ p, read (s.eval i p) = p) : IsComplex s i :=
  ⟨sq, fun x => ⟨⟨read x, b x⟩, fun {p q} hp hq =>
    (r p).symm.trans ((congrArg read (hp.trans hq.symm)).trans (r q))⟩⟩

include F in
theorem model : IsRCLike s := by
  cases F with
  | real read b r => exact (real_model read b r).isRCLike
  | complex j sq read b r => exact (complex_model sq read b r).isRCLike

theorem alternatives :
    (F.I = 0 ∧ ∀ x, F.im x = 0) ∨
    (F.I * F.I = -1 ∧ ∀ p, F.coords (s.eval F.I p) = p) := by
  cases F with
  | real _ _ _ => exact .inl ⟨rfl, fun _ => rfl⟩
  | complex _ sq _ _ r => exact .inr ⟨sq, r⟩

theorem coords_add (x y : K) : F.coords (x+y) = F.coords x + F.coords y := by
  cases F with
  | real read b r =>
    have e : read (x+y) = read x + read y := by
      rw [← r (read x + read y), s.map_add, b, b]
    exact (congrArg AdjoinI.ofScalar e).trans (AdjoinI.ofScalar_add _ _)
  | complex j _ read b r =>
    change read (x+y) = read x + read y
    rw [← r (read x + read y), s.eval_add, b, b]

theorem coords_mul (x y : K) : F.coords (x*y) = F.coords x * F.coords y := by
  cases F with
  | real read b r =>
    have e : read (x*y) = read x * read y := by
      rw [← r (read x * read y), s.map_mul, b, b]
    exact (congrArg AdjoinI.ofScalar e).trans (AdjoinI.ofScalar_mul _ _)
  | complex j sq read b r =>
    change read (x*y) = read x * read y
    rw [← r (read x * read y), s.eval_mul sq, b, b]

theorem coords_neg (x : K) : F.coords (-x) = -F.coords x := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← F.coords_add, add_neg_cancel, F.coords_zero]

theorem re_add (x y : K) : F.re (x+y) = F.re x + F.re y := congrArg AdjoinI.re (F.coords_add x y)
theorem im_add (x y : K) : F.im (x+y) = F.im x + F.im y := congrArg AdjoinI.im (F.coords_add x y)
theorem re_neg (x : K) : F.re (-x) = -F.re x := congrArg AdjoinI.re (F.coords_neg x)
theorem im_neg (x : K) : F.im (-x) = -F.im x := congrArg AdjoinI.im (F.coords_neg x)
theorem re_mul (x y : K) : F.re (x*y) = F.re x * F.re y + -(F.im x * F.im y) :=
  congrArg AdjoinI.re (F.coords_mul x y)
theorem im_mul (x y : K) : F.im (x*y) = F.re x * F.im y + F.im x * F.re y :=
  congrArg AdjoinI.im (F.coords_mul x y)

theorem re_smul (a : R) (x : K) : F.re (s a * x) = a * F.re x := by
  rw [F.re_mul, F.re_scalar, F.im_scalar, zero_mul, neg_zero, add_zero]

theorem im_smul (a : R) (x : K) : F.im (s a * x) = a * F.im x := by
  rw [F.im_mul, F.re_scalar, F.im_scalar, zero_mul, add_zero]

theorem re_mul_I (x : K) : F.re (x * F.I) = -F.im x := by
  cases F.alternatives with
  | inl h =>
    rw [h.1, mul_zero, h.2, neg_zero]
    exact congrArg AdjoinI.re F.coords_zero
  | inr h =>
    have hi : F.coords F.I = AdjoinI.i :=
      (congrArg F.coords (s.eval_i _).symm).trans (h.2 _)
    rw [F.re_mul, show F.re F.I = 0 from congrArg AdjoinI.re hi,
      show F.im F.I = 1 from congrArg AdjoinI.im hi, mul_zero, mul_one, zero_add]

theorem im_eq_neg_re_mul_I (x : K) : F.im x = -F.re (x * F.I) := by
  rw [F.re_mul_I, neg_neg]

theorem im_eq_zero_iff (x : K) : F.im x = 0 ↔ ∃ a, s a = x := by
  constructor
  · intro e
    have h := F.decompose x
    rw [e, s.map_zero, zero_mul, add_zero] at h
    exact ⟨_, h⟩
  · rintro ⟨a,rfl⟩
    exact F.im_scalar a

end Frame

theorem isRCLike_iff_nonempty_frame (uc : UniqueChoice.{u}) :
    IsRCLike s ↔ Nonempty (Frame s) := by
  constructor
  · intro model
    rcases IsRCLike.classification.mp model with h | ⟨_,h⟩
    · exact ⟨h.frame uc⟩
    · exact ⟨h.frame uc⟩
  · exact fun ⟨F⟩ => F.model

end Tsumugi.RCLike
