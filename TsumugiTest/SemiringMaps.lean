import Tsumugi.Algebra.Numbers.Instances
import Tsumugi.Linear.Quotient
import TsumugiTactic.Audit

/-!
# Semiring maps, quotients and direct sums

The generic contracts work without commutativity or additive inverses.
Examples over ℕ witness the failure of kernel and intersection tests.
-/
open Tsumugi Tsumugi.Subspace

#tsumugi_check LinearMap.ker_subtractive []
#tsumugi_check LinearMap.firstIso_injective_iff [propext, Quot.sound]
#tsumugi_check Subspace.projection_ker_iff_subtractive [propext, Quot.sound]
#tsumugi_check Subspace.dimension_prod [propext, Quot.sound]
#tsumugi_check Subspace.basis_sum_iff [propext, Quot.sound]
#tsumugi_check Subspace.dimension_sum_inter_le [propext, Quot.sound]
#tsumugi_check Subspace.dimension_sum_inter_eq_of_congruence [propext, Quot.sound]
#tsumugi_check Subspace.dimension_quotient_add_of_cancel [propext, Quot.sound]
#tsumugi_check LinearMap.dimension_range_of_injective [propext, Quot.sound]
#tsumugi_inputs LinearMap.dimension_range_of_injective []
#tsumugi_inputs Subspace.dimension_prod []
#tsumugi_inputs Subspace.IsBasis.append_iff []
#tsumugi_inputs Subspace.dimension_sum_inter_eq_of_congruence []
#tsumugi_inputs Subspace.dimension_quotient_add_of_cancel []

namespace TsumugiTest.SemiringMaps
section
universe u v w
variable {K : Type u} {V : Type v} {W : Type w} [Semiring K] [AddCommMonoid V]
  [AddCommMonoid W] [Module K V] [Module K W] (f : LinearMap K V W)
  (S T : Subspace K V)

example (hi : Function.Injective f) (xs : List V) :
    f.range.IsBasis (xs.map f) ↔ (top K V).IsBasis xs :=
  f.basis_range_iff_of_injective hi xs

example (xs : List V) :
    S.IndependentMod xs ↔ LinearIndependent K (xs.map S.projection) :=
  S.independentMod_iff_projection xs

example {m n : Nat} (hs : S.HasDimension m) (ht : T.HasDimension n)
    (hi : Function.Injective (S.addition T)) : (S.sum T).HasDimension (m+n) :=
  dimension_sum_of_addition_injective hs ht hi

example {n : Nat} (hn : f.IsKNormal) :
    (top K f.ker.Cosets).HasDimension n ↔ f.range.HasDimension n :=
  f.dimension_quotient_ker_of_kNormal hn

end

section
universe u v
variable {K : Type u} {V : Type v} [CommSemiring K] [NontrivialSemiring K]
  [AddCommMonoid V] [Module K V] {S T : Subspace K V}
  (cancel : ∀ x y z : V, x + z = y + z → x = y)

include cancel in
example {n k q : Nat} (hv : (top K V).HasDimension n)
    (hs : S.HasDimension k) (hq : (top K S.Cosets).HasDimension q) : n = k + q :=
  S.dimension_quotient_add_of_cancel cancel hv hs hq

include cancel in
example {s t d i : Nat} (hs : S.HasDimension s) (ht : T.HasDimension t)
    (hd : (S.sum T).HasDimension d) (hi : (S.inter T).HasDimension i) :
    d + i ≤ s + t :=
  dimension_sum_inter_le cancel hs ht hd hi

end

private theorem plane : (top Nat (Nat × Nat)).HasDimension 2 :=
  dimension_prod (hasDimension_self Nat) (hasDimension_self Nat)

private def total : LinearMap Nat (Nat × Nat) Nat where
  toFun p := p.1 + p.2
  map_add p q := add_add_add_comm p.1 q.1 p.2 q.2
  map_smul a p := (Nat.mul_add a p.1 p.2).symm

private theorem trivialKernel : total.ker = bot Nat (Nat × Nat) := by
  apply Subspace.ext
  intro x
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := Nat.add_eq_zero_iff.mp (show x.1 + x.2 = 0 from h)
    exact Prod.ext h₁ h₂
  · intro h
    rw [show x = 0 from h]
    exact total.ker.zero_mem

-- Equality of images can be strictly larger than the kernel congruence.
example : total.ker = bot Nat (Nat × Nat) ∧ ¬ Function.Injective total.firstIso := by
  refine ⟨trivialKernel, fun hi => ?_⟩
  have hf := (total.injective_iff_ker_eq_bot_of_kNormal
    (total.firstIso_injective_iff.mp hi)).mpr trivialKernel
  have h : ((0, 1) : Nat × Nat) = (1, 0) := hf rfl
  exact Nat.zero_ne_one (congrArg Prod.fst h)

-- Even though all three semimodules are finite free, 2 ≠ 0 + 1.
example : (top Nat (Nat × Nat)).HasDimension 2 ∧
    total.ker.HasDimension 0 ∧ total.range.HasDimension 1 ∧ 2 ≠ 0 + 1 := by
  refine ⟨plane, hasDimension_zero_iff.mpr trivialKernel, ?_, by decide⟩
  rw [total.surjective_iff_range_eq_top.mp (fun y => ⟨(y, 0), rfl⟩)]
  exact hasDimension_self Nat

-- The cone {(a,b) | a ≤ b} is the image of a shear, hence free of rank two.
private def shear : LinearMap Nat (Nat × Nat) (Nat × Nat) where
  toFun p := (p.1, p.1 + p.2)
  map_add p q := Prod.ext rfl (total.map_add p q)
  map_smul a p := Prod.ext rfl (total.map_smul a p)

private def cone := shear.range
private def axis := (LinearMap.inl Nat Nat Nat).range

private theorem vertical (b : Nat) : (0, b) ∈ cone :=
  ⟨(0, b), Prod.ext rfl (Nat.zero_add b)⟩

private theorem meet : cone.inter axis = bot Nat (Nat × Nat) := by
  apply Subspace.ext
  intro x
  constructor
  · rintro ⟨hc, a, rfl⟩
    obtain ⟨p, e⟩ := hc
    have h : p.1 + p.2 = 0 := congrArg Prod.snd e
    have h₁ : p.1 = a := congrArg Prod.fst e
    exact Prod.ext (h₁.symm.trans (Nat.add_eq_zero_iff.mp h).1) rfl
  · intro h
    rw [show x = 0 from h]
    exact (cone.inter axis).zero_mem

private theorem joinEq : cone.sum axis = top Nat (Nat × Nat) := by
  apply Subspace.ext
  intro p
  exact ⟨fun _ => trivial, fun _ =>
    ⟨(0, p.2), (p.1, 0), vertical p.2, ⟨p.1, rfl⟩, Prod.ext (Nat.zero_add p.1) rfl⟩⟩

-- (0,1) and (0,1)+(1,0) lie in the cone, but (1,0) does not.
example : cone.projection.ker ≠ cone := by
  intro he
  have h : (1, 0) ∈ cone :=
    (cone.projection_ker_iff_subtractive.mp he) (vertical 1) ⟨(1, 0), rfl⟩
  have hm : (1, 0) ∈ cone.inter axis := ⟨h, ⟨1, rfl⟩⟩
  rw [meet] at hm
  exact Nat.one_ne_zero (congrArg Prod.fst (show ((1, 0) : Nat × Nat) = 0 from hm))

-- The sum is all of the plane and the intersection is zero, yet
-- (1,1) = (0,1) + (1,0) = (1,1) + (0,0) has two decompositions.
example : cone.inter axis = bot Nat (Nat × Nat) ∧
    cone.sum axis = top Nat (Nat × Nat) ∧ ¬ Function.Injective (cone.addition axis) := by
  refine ⟨meet, joinEq, fun hi => ?_⟩
  let p : cone.Space × axis.Space := (⟨(0, 1), vertical 1⟩, ⟨(1, 0), ⟨1, rfl⟩⟩)
  let q : cone.Space × axis.Space := (⟨(1, 1), ⟨(1, 0), rfl⟩⟩, 0)
  have h : p = q := hi rfl
  exact Nat.zero_ne_one (congrArg (fun z : cone.Space × axis.Space => z.1.val.1) h)

-- Grassmann's identity would force 2 + 0 = 2 + 1.
example : cone.HasDimension 2 ∧ axis.HasDimension 1 ∧
    (cone.sum axis).HasDimension 2 ∧ (cone.inter axis).HasDimension 0 ∧ 2 + 0 ≠ 2 + 1 := by
  have hi : Function.Injective shear := by
    intro p q e
    have h₁ := congrArg Prod.fst e
    change p.1 = q.1 at h₁
    have h₂ : p.1 + p.2 = q.1 + q.2 := congrArg Prod.snd e
    rw [h₁] at h₂
    exact Prod.ext h₁ (Nat.add_left_cancel h₂)
  refine ⟨(shear.dimension_range_of_injective hi).mpr plane, ?_,
    by rw [joinEq]; exact plane, hasDimension_zero_iff.mpr meet, by decide⟩
  exact ((LinearMap.inl Nat Nat Nat).dimension_range_of_injective
    (fun _ _ e => congrArg Prod.fst e)).mpr (hasDimension_self Nat)

end TsumugiTest.SemiringMaps
