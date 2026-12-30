import Tsumugi.Group

/-! A concrete noncommutative regression test. The action on three points
certifies the multiplication table. Every count below is kernel checked. -/
namespace TsumugiTest.Triangle
open Tsumugi

inductive Sym where
  | e | r | rr | s | rs | rrs
  deriving DecidableEq

open Sym

/-- The six functions i ↦ ±i + b on the vertices 0,1,2. -/
def act (x : Sym) (i : Fin 3) : Fin 3 :=
  match x with
  | e => i
  | r => (i + 1)
  | rr => (i + 2)
  | s => -i
  | rs => 1 - i
  | rrs => 2 - i

theorem faithful {x y : Sym} (h : ∀ i, act x i = act y i) : x = y := by
  have u : act x 0 = act y 0 → act x 1 = act y 1 → x = y := by
    cases x <;> cases y <;> decide
  exact u (h 0) (h 1)

def product : Sym → Sym → Sym
  | e, y => y
  | r, e => r | r, r => rr | r, rr => e | r, s => rs | r, rs => rrs | r, rrs => s
  | rr, e => rr | rr, r => e | rr, rr => r | rr, s => rrs | rr, rs => s | rr, rrs => rs
  | s, e => s | s, r => rrs | s, rr => rs | s, s => e | s, rs => rr | s, rrs => r
  | rs, e => rs | rs, r => s | rs, rr => rrs | rs, s => r | rs, rs => e | rs, rrs => rr
  | rrs, e => rrs | rrs, r => rs | rrs, rr => s | rrs, s => rr | rrs, rs => r | rrs, rrs => e

theorem act_product (x y : Sym) : ∀ i, act (product x y) i = act x (act y i) := by
  cases x <;> cases y <;> decide

def inverse : Sym → Sym
  | r => rr
  | rr => r
  | x => x

instance : Group Sym where
  one := e
  mul := product
  inv := inverse
  one_mul _ := rfl
  inv_mul x := by cases x <;> rfl
  mul_assoc x y z := by
    apply faithful
    intro i
    change act (product (product x y) z) i = act (product x (product y z)) i
    rw [act_product,act_product,act_product,act_product]

def vertices : Action Sym (Fin 3) := ⟨act,fun _ => rfl,act_product⟩
def listing : Listing Sym where
  values := [e,r,rr,s,rs,rrs]
  complete x := by cases x <;> decide
  nodup := by decide

theorem six : HasOrder Sym 6 := listing.order

example : r*s ≠ s*r := by decide
example : Group.order six e = 1 := by decide
example : Group.order six s = 2 := by decide
example : Group.order six r = 3 := by decide

example : vertices.Faithful := fun _ _ h => faithful h
example : vertices.representation.ker = Subgroup.bot Sym :=
  vertices.faithful_iff_ker.mp (fun _ _ h => faithful h)

/-- The stabilizer is a subgroup, but its cosets cannot inherit the product. -/
def H := vertices.stabilizer 0

theorem not_normal : ¬ H.Normal := by
  intro h
  have k : Group.conj r s ∈ H := h r (y := s) rfl
  exact (by decide : ¬ act (Group.conj r s) 0 = 0) k

example : ¬ ∀ x y z w, H.coset x = H.coset y → H.coset z = H.coset w →
    H.coset (x*z) = H.coset (y*w) :=
  fun h => not_normal (Subgroup.normal_iff_mul_congr.mpr h)

def parity : GroupHom Sym Sym where
  toFun x := match x with
    | e | r | rr => e
    | _ => s
  map_mul x y := by cases x <;> cases y <;> rfl

example : parity.ker.Normal := parity.ker_normal
example : parity.firstInverse listing.toCover (parity.ontoRange rrs) =
    Subgroup.classOf parity.ker_normal s := by
  apply parity.firstIso.injective
  rw [parity.first_inverse_spec]
  rfl

theorem two : Prime 2 := by decide
theorem three : Prime 3 := by decide
example : ¬ Prime 0 ∧ ¬ Prime 1 ∧ ¬ Prime 4 := by decide
example : (listing.sylow (a := 1) (m := 2) three rfl (by decide)).val.IsSylow 3 :=
  (listing.sylow (a := 1) (m := 2) three rfl (by decide)).property

-- A prime away from the order gives the trivial subgroup.
example : HasSize (fun P : Subgroup Sym => P.IsSylow 5) 1 := by
  have h := listing.sylow_spec (a := 0) (m := 6) (by decide : Prime 5) rfl (by decide)
  rwa [show (listing.subgroups (5^0)).length = 1 by decide] at h

example : (listing.subgroups 0).length = 0 := by decide
example : (listing.subgroups 1).length = 1 := by decide
example : (listing.subgroups 4).length = 0 := by decide

theorem sylow_two : HasSize (fun P : Subgroup Sym => P.IsSylow 2) 3 := by
  have h := listing.sylow_spec (a := 1) (m := 3) two rfl (by decide)
  rwa [show (listing.subgroups (2^1)).length = 3 by decide] at h

theorem sylow_three : HasSize (fun P : Subgroup Sym => P.IsSylow 3) 1 := by
  have h := listing.sylow_spec (a := 1) (m := 2) three rfl (by decide)
  rwa [show (listing.subgroups (3^1)).length = 1 by decide] at h

-- Check the actual outputs, not just their cardinalities.
example : (listing.sylow (a := 1) (m := 2) three rfl (by decide)).val = parity.ker := by
  apply Subgroup.ext
  intro x
  change x ∈ [e,r,rr] ↔ parity x = 1
  cases x <;> decide

example : (listing.sylow (a := 1) (m := 3) two rfl (by decide)).val = H := by
  apply Subgroup.ext
  intro x
  change x ∈ [e,s] ↔ act x 0 = 0
  cases x <;> decide

end TsumugiTest.Triangle
