import Tsumugi.RCLike.Coordinates

/-!
# Reversing a frame

Changing orientation never requires cancelling two. Classifying *all*
possible generators as a pair of signs uses an extra zero-product test.
-/

namespace Tsumugi.RCLike

universe u v
variable {R : Type u} {K : Type v} [CommRing R] [CommRing K] {s : ScalarMap R K}

theorem ScalarMap.eval_neg (s : ScalarMap R K) (i : K) (p : AdjoinI R) :
    s.eval (-i) p = s.eval i p.conj := by
  change s p.re + s p.im * -i = s p.re + s (-p.im) * i
  rw [s.map_neg, neg_mul, mul_neg]

theorem square_neg_one_sign {i j : K} (hi : i*i = -1) (hj : j*j = -1)
    (split : (i + -j)*(i + j) = 0 → i + -j = 0 ∨ i + j = 0) :
    i = j ∨ i = -j := by
  have h : (i + -j)*(i + j) = 0 := by
    rw [add_mul, mul_add, neg_mul, mul_add, hi, hj, mul_comm j i, add_comm (i*j), add_neg_cancel]
  rcases split h with e | e
  · exact .inl ((add_neg_eq_zero_iff i j).mp e)
  · exact .inr (neg_eq_of_add_eq_zero ((add_comm j i).trans e)).symm

theorem square_neg_one_sign_of_field [IsField K] {i j : K} (hi : i*i = -1) (hj : j*j = -1)
    (test : i = j ∨ i ≠ j) : i = j ∨ i = -j := by
  apply square_neg_one_sign hi hj
  intro e
  rcases test with h | h
  · exact .inl ((add_neg_eq_zero_iff i j).mpr h)
  · exact .inr (mul_left_cancel₀ (fun he => h ((add_neg_eq_zero_iff i j).mp he))
      (e.trans (mul_zero _).symm))

namespace Frame

variable (F : Frame s)

def flip : Frame s := match F with
  | .real read b r => .real read b r
  | .complex i sq read b r =>
    .complex (-i) (by rw [neg_mul, mul_neg, neg_neg, sq]) (fun x => (read x).conj)
      (fun x => by rw [s.eval_neg, AdjoinI.conj_conj, b])
      (fun p => by rw [s.eval_neg, r, AdjoinI.conj_conj])

theorem flip_I : F.flip.I = -F.I := by
  cases F
  · exact neg_zero.symm
  · rfl

theorem flip_coords (x : K) : F.flip.coords x = (F.coords x).conj := by
  cases F
  · exact AdjoinI.ext rfl neg_zero.symm
  · rfl

theorem flip_re (x : K) : F.flip.re x = F.re x := by
  unfold re
  rw [F.flip_coords]
  rfl

theorem flip_im (x : K) : F.flip.im x = -F.im x :=
  congrArg AdjoinI.im (F.flip_coords x)

theorem re_I : F.re F.I = 0 := by
  have h := F.re_mul_I 1
  rw [one_mul, show F.im 1 = 0 from congrArg AdjoinI.im F.coords_one, neg_zero] at h
  exact h

theorem re_of_axis (G : Frame s) (h : F.re G.I = 0) (x : K) : F.re x = G.re x := by
  have e := congrArg F.re (G.decompose x)
  rw [F.re_add, F.re_scalar, F.re_smul, h, mul_zero, add_zero] at e
  exact e.symm

theorem im_of_opposite (G : Frame s) (h : G.I = -F.I) (x : K) : G.im x = -F.im x := by
  have e := F.re_of_axis G (by rw [h, F.re_neg, F.re_I, neg_zero])
  rw [G.im_eq_neg_re_mul_I, ← e, h, mul_neg, F.re_neg, F.re_mul_I, neg_neg]

end Frame
end Tsumugi.RCLike
