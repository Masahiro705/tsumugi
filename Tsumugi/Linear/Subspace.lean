import Tsumugi.Linear.Basic

/-!
# Subspaces, kernels, images and inverse images

Membership in an image retains existence in Prop. Taking an inverse image
requires neither injectivity nor any choice of preimages.
-/

namespace Tsumugi
universe u v w

structure Subspace (K : Type u) (V : Type v) [Semiring K] [AddCommMonoid V] [Module K V] where
  carrier : V → Prop
  zero_mem : carrier 0
  add_mem {x y : V} : carrier x → carrier y → carrier (x+y)
  smul_mem (a : K) {x : V} : carrier x → carrier (a • x)

namespace Subspace

section
variable {K : Type u} {V : Type v} {W : Type w}
  [Semiring K] [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]

instance : Membership V (Subspace K V) := ⟨carrier⟩

instance : LE (Subspace K V) := ⟨fun S T => ∀ ⦃x⦄, x ∈ S → x ∈ T⟩

theorem ext {S T : Subspace K V} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T := by
  cases S with
  | mk s _ _ _ =>
    cases T with
    | mk t _ _ _ =>
      have e : s = t := funext fun x => propext (h x)
      cases e
      rfl

def bot (K : Type u) (V : Type v) [Semiring K] [AddCommMonoid V] [Module K V] :
    Subspace K V where
  carrier x := x = 0
  zero_mem := rfl
  add_mem := by rintro _ _ rfl rfl; exact zero_add 0
  smul_mem := by rintro a _ rfl; exact smul_zero a

def top (K : Type u) (V : Type v) [Semiring K] [AddCommMonoid V] [Module K V] :
    Subspace K V where
  carrier _ := True
  zero_mem := trivial
  add_mem _ _ := trivial
  smul_mem := fun _ {_} _ => trivial

def comap (f : LinearMap K V W) (T : Subspace K W) : Subspace K V where
  carrier x := f x ∈ T
  zero_mem := f.map_zero.symm ▸ T.zero_mem
  add_mem := by
    intro x y hx hy
    rw [f.map_add]
    exact T.add_mem hx hy
  smul_mem := by
    intro a x hx
    rw [f.map_smul]
    exact T.smul_mem a hx

def map (f : LinearMap K V W) (S : Subspace K V) : Subspace K W where
  carrier y := ∃ x, x ∈ S ∧ f x = y
  zero_mem := ⟨0, S.zero_mem, f.map_zero⟩
  add_mem := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_, S.add_mem hx hy, f.map_add x y⟩
  smul_mem := by
    rintro a _ ⟨x,hx,rfl⟩
    exact ⟨_, S.smul_mem a hx, f.map_smul a x⟩

theorem map_le_iff_le_comap (f : LinearMap K V W) (S : Subspace K V) (T : Subspace K W) :
    map f S ≤ T ↔ S ≤ comap f T :=
  ⟨fun h _ hx => h ⟨_, hx, rfl⟩, fun h _ ⟨_, hx, e⟩ => e ▸ h hx⟩

/-- A subsemimodule is subtractive if it contains the other summand
whenever it contains a sum and one of its summands. -/
def Subtractive (S : Subspace K V) : Prop :=
  ∀ ⦃x y : V⦄, x ∈ S → x + y ∈ S → y ∈ S

end

/-- Inside an additive group, subtractivity means that a subsemimodule
is closed under the ambient negation. -/
theorem subtractive_iff_neg_mem {K : Type u} {V : Type v} [Semiring K] [AddCommGroup V]
    [Module K V] (S : Subspace K V) : S.Subtractive ↔ ∀ ⦃x⦄, x ∈ S → -x ∈ S := by
  constructor
  · intro h x hx
    exact h hx (by rw [add_neg_cancel]; exact S.zero_mem)
  · intro h x y hx hxy
    have hm := S.add_mem (h hx) hxy
    rwa [neg_add_cancel_left] at hm

theorem neg_mem {K : Type u} {V : Type v} [CommRing K] [AddCommGroup V] [Module K V]
    (S : Subspace K V) {x : V} (hx : x ∈ S) : -x ∈ S := by
  rw [← neg_one_smul K x]
  exact S.smul_mem _ hx

theorem subtractive {K : Type u} {V : Type v} [CommRing K] [AddCommMonoid V] [Module K V]
    (S : Subspace K V) : S.Subtractive := by
  letI := Module.addCommGroupOfRing K V
  exact S.subtractive_iff_neg_mem.mpr fun {_} hx => S.neg_mem hx

end Subspace

namespace LinearMap
variable {K : Type u} {V : Type v} {W : Type w} [Semiring K]

section
variable [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]

def ker (f : LinearMap K V W) : Subspace K V := Subspace.comap f (Subspace.bot K W)

def range (f : LinearMap K V W) : Subspace K W where
  carrier y := ∃ x, f x = y
  zero_mem := ⟨0, f.map_zero⟩
  add_mem := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨_, f.map_add x y⟩
  smul_mem := by
    rintro a _ ⟨x,rfl⟩
    exact ⟨_, f.map_smul a x⟩

theorem mem_ker (f : LinearMap K V W) (x : V) : x ∈ f.ker ↔ f x = 0 := Iff.rfl

theorem mem_range (f : LinearMap K V W) (y : W) :
    y ∈ f.range ↔ ∃ x, f x = y := Iff.rfl

theorem surjective_iff_range_eq_top (f : LinearMap K V W) :
    Function.Surjective f ↔ f.range = Subspace.top K W :=
  ⟨fun h => Subspace.ext fun y => ⟨fun _ => trivial, fun _ => h y⟩,
    fun h y => (f.mem_range y).mp (by rw [h]; trivial)⟩

theorem ker_subtractive (f : LinearMap K V W) : f.ker.Subtractive := by
  intro x y hx hxy
  change f (x + y) = 0 at hxy
  rwa [f.map_add, show f x = 0 from hx, zero_add] at hxy

/-- This implication works over arbitrary semirings even though the converse
can fail when the domain lacks additive inverses. -/
theorem ker_eq_bot_of_injective (f : LinearMap K V W) (h : Function.Injective f) :
    f.ker = Subspace.bot K V := by
  apply Subspace.ext
  intro x
  change f x = 0 ↔ x = 0
  rw [← f.map_zero]
  exact ⟨fun e => h e, congrArg f⟩

end

theorem injective_iff_ker_eq_bot [AddCommGroup V] [AddCommMonoid W] [Module K V] [Module K W]
    (f : LinearMap K V W) : Function.Injective f ↔ f.ker = Subspace.bot K V := by
  constructor
  · exact f.ker_eq_bot_of_injective
  · intro h x y e
    have hm : x + -y ∈ f.ker := (f.map_eq_iff x y).mp e
    rw [h] at hm
    exact (add_neg_eq_zero_iff _ _).mp hm

end LinearMap
end Tsumugi

namespace Tsumugi.LinearMap
universe u v
variable {K : Type u} {V : Type v} [CommSemiring K] [AddCommMonoid V] [Module K V]
  (f : LinearMap K V V)

/-- Use the equation directly, so the eigenspace is defined without subtraction. -/
def eigenspace (a : K) : Subspace K V where
  carrier x := f x = a • x
  zero_mem := f.map_zero.trans (smul_zero a).symm
  add_mem := by
    intro x y hx hy
    rw [f.map_add, hx, hy, smul_add]
  smul_mem := by
    intro c x hx
    rw [f.map_smul, hx, ← mul_smul, mul_comm, mul_smul]

theorem mem_eigenspace (a : K) (x : V) : x ∈ f.eigenspace a ↔ f x = a • x := Iff.rfl

end Tsumugi.LinearMap
