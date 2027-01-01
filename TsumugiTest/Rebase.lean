import Tsumugi.RCLike

/-!
# Real-part rigidity is neither trace separation nor uniqueness up to sign

Use actual residue rings, with all operation laws and finite checks proved
by kernel reduction. Keep these finite models local to the regression test.
-/

namespace TsumugiTest.Rebase
open Tsumugi Tsumugi.RCLike

section Z4
local instance : CommRing (Fin 4) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  neg_add_cancel := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_add := by decide
  add_mul := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide

private abbrev F4 := extensionFrame (Fin 4)
private def shifted : Frame (extension (Fin 4)) :=
  F4.rebase (extension_model _) ⟨2,1⟩ 1 (by decide) (by decide) (by decide)

theorem z4_real_part_changes : F4.re AdjoinI.i = 0 ∧ shifted.re AdjoinI.i = 2 :=
  ⟨by decide, by decide⟩

theorem z4_not_rigid : ¬ RealPartRigid (Fin 4) :=
  fun h => (by decide : (2 : Fin 4) ≠ 0) (h 2 (by decide) ⟨3,by decide⟩)

theorem z4_other_axis : shifted.I ≠ F4.I ∧ shifted.I ≠ -F4.I :=
  ⟨by decide, by decide⟩

theorem z4_trace_ambiguous : ¬ HasUnique (ReAt (extension (Fin 4)) 0) := by
  intro h
  have two := ((extension_model (Fin 4)).isRCLike.re_unique_zero_iff).mp h
  exact (by decide : (2 : Fin 4) ≠ 0) ((cancelDouble_iff.mp two) 2 (by decide))

end Z4

section Z6
local instance : CommRing (Fin 6) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  neg_add_cancel := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_add := by decide
  add_mul := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide

theorem z6_rigid : RealPartRigid (Fin 6) := by
  intro a ha hu
  obtain ⟨c,hc⟩ := hu
  exact (by decide : ∀ a c : Fin 6, a+a = 0 → (1+a)*c = 1 → a = 0) a c ha hc

theorem z6_re_independent (G : Frame (extension (Fin 6))) (x : AdjoinI (Fin 6)) :
    (extensionFrame (Fin 6)).re x = G.re x :=
  (extensionFrame (Fin 6)).re_independent_of_rigid G z6_rigid x

theorem z6_not_cancelDouble : ¬ CancelDouble (Fin 6) :=
  fun h => (by decide : (3 : Fin 6) ≠ 0) ((cancelDouble_iff.mp h) 3 (by decide))

theorem z6_trace_ambiguous : ¬ HasUnique (ReAt (extension (Fin 6)) 0) :=
  fun h => z6_not_cancelDouble
    (((extension_model (Fin 6)).isRCLike.re_unique_zero_iff).mp h)

end Z6

section Z15
local instance : CommRing (Fin 15) where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  neg_add_cancel := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_add := by decide
  add_mul := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide

private abbrev F15 := extensionFrame (Fin 15)
private def fourth : Frame (extension (Fin 15)) :=
  F15.rebase (extension_model _) ⟨0,4⟩ 4 (by decide) (by decide) (by decide)

theorem z15_rigid : RealPartRigid (Fin 15) :=
  realPartRigid_of_cancelDouble ((cancelDouble_iff).mpr (by decide))

theorem z15_other_sign : fourth.I ≠ F15.I ∧ fourth.I ≠ -F15.I :=
  ⟨by decide, by decide⟩

theorem z15_real_part_agrees (x : AdjoinI (Fin 15)) :
    F15.re x = fourth.re x :=
  (F15.re_independent_iff (extension_model _)).mpr z15_rigid fourth x

theorem z15_trace_unique (x : AdjoinI (Fin 15)) :
    HasUnique (ReAt (extension (Fin 15)) x) :=
  (extension_model (Fin 15)).isRCLike.re_unique ((cancelDouble_iff).mpr (by decide)) x

end Z15

end TsumugiTest.Rebase
