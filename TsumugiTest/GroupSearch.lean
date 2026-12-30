import TsumugiTest.Group
import TsumugiTactic.Audit

/-! Compare order, short circuiting, and boundary cases with the original search. -/
namespace TsumugiTest.GroupSearch
open Tsumugi
open TsumugiTest.Triangle
open TsumugiTest.Triangle.Sym

#tsumugi_check Listing.squarePow_eq
#tsumugi_check Listing.selections_eq_spec [propext, Quot.sound]
#tsumugi_check Listing.subgroups_eq_spec [propext, Quot.sound]
#tsumugi_check Listing.firstSubgroup?_eq [propext, Quot.sound]
#tsumugi_check Listing.sylow_eq_head? [propext, Quot.sound]

-- These sizes made the unpruned take-or-skip recursion impractical.
example : Listing.selections (List.range 32) 32 = [List.range 32] := by decide
example : Listing.selections (List.range 64) 65 = [] := by decide
example : (Listing.selections (List.range 30) 29).length = 30 := by decide
example : Listing.selections [3,1,3] 2 = [[3,1],[3,3],[1,3]] := by decide
example : Listing.selections ([] : List Nat) 0 = [[]] := rfl

-- Half the list has to be selected. Stopping after the first match avoids
-- building the more than 600 million 16-element sublists.
example : Listing.Search.visit (fun _ => false) (fun l _ => some l)
    (List.range 32) 16 none = some (List.range 16) := by decide

-- The power filter halves its exponent at every step.
example : Listing.squarePow r 0 = e := rfl
example : Listing.squarePow r 1000000 = r := by decide
example : Listing.squarePow s 999999 = s := by decide

def permuted : Listing Sym where
  values := [rrs,r,s,e,rs,rr]
  complete x := by cases x <;> decide
  nodup := by decide

example : permuted.firstSubgroup? 0 = none := rfl
example : permuted.firstSubgroup? 4 = none := rfl
example : permuted.subgroups 6 = [Subgroup.top Sym] := rfl
example : permuted.firstSubgroup? 6 = some (Subgroup.top Sym) := rfl
example : (permuted.subgroups 2).length = 3 := by decide

-- The identity is not first. The first 2-Sylow differs from the one in
-- the original listing, and membership follows the original input order.
example (x : Sym) :
    x ∈ (permuted.sylow (a := 1) (m := 3) two rfl (by decide)).val ↔ x ∈ [rrs,e] := Iff.rfl
example (x : Sym) :
    x ∈ (permuted.sylow (a := 1) (m := 2) three rfl (by decide)).val ↔ x ∈ [r,e,rr] := Iff.rfl

-- In C18, only the even residues can belong to a subgroup of order 9.
-- The power test leaves one candidate out of the original 48,620.
structure C18 where
  val : Fin 18
  deriving DecidableEq

instance : Group C18 where
  mul x y := ⟨x.val + y.val⟩
  one := ⟨0⟩
  inv x := ⟨-x.val⟩
  one_mul x := congrArg C18.mk (Fin.zero_add _)
  mul_assoc x y z := by
    apply congrArg C18.mk
    change x.val + y.val + z.val = x.val + (y.val + z.val)
    apply Fin.ext
    simp only [Fin.val_add,Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]
  inv_mul x := congrArg C18.mk ((by decide : ∀ x : Fin 18, -x + x = 0) x.val)

def cyclic18 : Listing C18 where
  values := (List.finRange 18).map C18.mk
  complete x := List.mem_map.mpr ⟨x.val,List.mem_finRange _, rfl⟩
  nodup := by decide

example : (cyclic18.subgroups 9).length = 1 := by decide
example (x : C18) :
    x ∈ (cyclic18.sylow (a := 2) (m := 2) three rfl (by decide)).val ↔
      x ∈ ([0,2,4,6,8,10,12,14,16] : List (Fin 18)).map C18.mk := Iff.rfl

end TsumugiTest.GroupSearch
