import Tsumugi.RCLike

/-! Independent boundary tests and a concrete CRT inverse. -/
namespace TsumugiTest.FiniteRigid
open Tsumugi Tsumugi.RCLike Tsumugi.RCLike.RealPartRigid

example {R : Type} [CommRing R] {n : Nat} (fin : HasOrder R n) :
    RealPartRigid R ↔ ∃ (A B : Type) (_ : CommRing A) (_ : CommRing B) (m l : Nat),
      HasOrder A m ∧ (¬ 2 ∣ m) ∧ HasOrder B l ∧ (∀ x : B, x*x = x) ∧
      Nonempty (ProductIso R A B) := classification fin

example : RealPartRigid (Fin 1) := (residue_iff 1).mpr (by decide)
example : RealPartRigid (Fin 2) := (residue_iff 2).mpr (by decide)
example : ¬ RealPartRigid (Fin 4) := fun h => (residue_iff 4).mp h (by decide)
example : ¬ RealPartRigid (Fin 12) := fun h => (residue_iff 12).mp h (by decide)
example : RealPartRigid (Fin 18) := (residue_iff 18).mpr (by decide)
example : RealPartRigid (Fin 45) := (residue_iff 45).mpr (by decide)

private def mod3 : ScalarMap (Fin 6) (Fin 3) where
  toFun x := Fin.ofNat 3 x.val
  map_add := by decide
  map_mul := by decide
  map_one := rfl

private def mod2 : ScalarMap (Fin 6) (Fin 2) where
  toFun x := Fin.ofNat 2 x.val
  map_add := by decide
  map_mul := by decide
  map_one := rfl

def six : ProductIso (Fin 6) (Fin 3) (Fin 2) where
  fst := mod3
  snd := mod2
  join a b := Fin.ofNat 6 (4*a.val+3*b.val)
  left := by decide
  right := by decide
  recover := by decide

theorem six_rigid : RealPartRigid (Fin 6) :=
  of_oddBoolean ⟨Fin 3,Fin 2,_,_,3,2,HasOrder.fin _,by decide,HasOrder.fin _,
    by unfold BooleanRing; decide,⟨six⟩⟩

example : ¬ CancelDouble (Fin 6) :=
  fun h => (odd_iff_cancel (HasOrder.fin 6)).mpr h (by decide)

example : OddBoolean (Fin 6) :=
  (frame_iff (extensionFrame _) (extension_model _) (HasOrder.fin 6)).mp
    (fun G x => (extensionFrame _).re_independent_of_rigid G six_rigid x)

/-- Each of the following three quadratic rings has the same four elements. -/
theorem four (t n : Fin 2) : HasOrder (Quadratic t n) 4 := by
  change HasSize (fun _ : Quadratic t n => True) (2*2)
  apply (HasOrder.fin 2).all.fibers Quadratic.const (fun _ _ => trivial)
  intro a _
  have f := (HasOrder.fin 2).all.map (fun b => (⟨a,b⟩ : Quadratic t n))
    (fun _ _ _ _ eq => congrArg Quadratic.coeff eq)
  apply f.congr
  rintro ⟨c,d⟩
  exact ⟨fun ⟨_,_,e⟩ => ⟨trivial,(congrArg Quadratic.const e).symm⟩,
    fun e => ⟨d,trivial,Quadratic.ext e.2.symm rfl⟩⟩

abbrev Q (t n : Fin 2) := Quadratic t n

-- T² = T gives F₂ × F₂, so the order can be divisible by four.
theorem split_four : RealPartRigid (Q 1 0) := by
  apply of_idempotent
  rintro ⟨a,b⟩ _
  exact (by decide : ∀ x y : Fin 2, (⟨x,y⟩ : Q 1 0)*⟨x,y⟩ = ⟨x,y⟩) a b

-- T² = 0 and T² = T+1 fail for different reasons.
theorem dual_not_rigid : ¬ RealPartRigid (Q 0 0) :=
  fun h => (by decide : (⟨0,1⟩ : Q 0 0) ≠ 0) (h ⟨0,1⟩ (by decide) ⟨⟨1,1⟩,by decide⟩)

theorem field_four_not_rigid : ¬ RealPartRigid (Q 1 1) :=
  fun h => (by decide : (⟨0,1⟩ : Q 1 1) ≠ 0) (h ⟨0,1⟩ (by decide) ⟨⟨0,1⟩,by decide⟩)

example : ¬ LocalProduct GoodLocal (Q 1 1) :=
  fun h => field_four_not_rigid ((localClassification (four 1 1)).mpr h)

example : RealPartRigid Shift.Ring ∧ ¬ OddBoolean Shift.Ring := by
  refine ⟨Shift.rigid,?_⟩
  rintro ⟨A,B,_,_,_,_,h,d,_,b,p⟩
  exact Shift.no_product ((odd_iff_cancel h).mp d) b p

end TsumugiTest.FiniteRigid
