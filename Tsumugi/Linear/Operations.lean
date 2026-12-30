import Tsumugi.Linear.Basic

/-!
# Operations on linear maps

The action on maps requires commutative scalars. Coordinate projections
and additivity already work over a semiring.
-/
namespace Tsumugi.LinearMap
universe u v w t
variable {K : Type u} {V : Type v} {W : Type w} {X : Type t}

section
variable [Semiring K] [AddCommMonoid V] [AddCommMonoid W] [AddCommMonoid X]
  [Module K V] [Module K W] [Module K X]

theorem map_fsum (f : LinearMap K V W) {n : Nat} (x : Fin n → V) :
    f (fsum x) = fsum (fun i => f (x i)) :=
  fsum_hom f f.map_zero f.map_add x

def proj (K : Type u) {ι : Type t} [Semiring K] [Module K V] (i : ι) :
    LinearMap K (ι → V) V where
  toFun x := x i
  map_add _ _ := rfl
  map_smul _ _ := rfl

instance : AddCommMonoid (LinearMap K V W) where
  zero := ⟨fun _ => 0, fun _ _ => (zero_add 0).symm, fun a _ => (smul_zero a).symm⟩
  add f g :=
    { toFun := fun x => f x + g x
      map_add := fun x y => by rw [f.map_add, g.map_add, add_add_add_comm]
      map_smul := fun a x => by rw [f.map_smul, g.map_smul, smul_add] }
  add_assoc f g h := ext fun x => add_assoc (f x) (g x) (h x)
  add_comm f g := ext fun x => add_comm (f x) (g x)
  zero_add f := ext fun x => zero_add (f x)

theorem add_apply (f g : LinearMap K V W) (x : V) : (f+g) x = f x + g x := rfl

theorem zero_apply (x : V) : (0 : LinearMap K V W) x = 0 := rfl

theorem comp_add (h : LinearMap K W X) (f g : LinearMap K V W) :
    h.comp (f + g) = h.comp f + h.comp g :=
  ext fun x => h.map_add (f x) (g x)

theorem add_comp (f g : LinearMap K W X) (h : LinearMap K V W) :
    (f + g).comp h = f.comp h + g.comp h := rfl

def line (K : Type u) [Semiring K] [Module K V] (v : V) : LinearMap K K V where
  toFun a := a • v
  map_add a b := add_smul a b v
  map_smul a b := mul_smul a b v

end

section
variable [CommSemiring K] [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]

instance : Module K (LinearMap K V W) where
  smul a f :=
    { toFun := fun x => a • f x
      map_add := fun x y => by rw [f.map_add, smul_add]
      map_smul := fun b x => by rw [f.map_smul, ← mul_smul, mul_comm, mul_smul] }
  one_smul f := ext fun x => one_smul (R := K) (f x)
  mul_smul a b f := ext fun x => mul_smul a b (f x)
  smul_add a f g := ext fun x => smul_add a (f x) (g x)
  add_smul a b f := ext fun x => add_smul a b (f x)
  zero_smul f := ext fun x => zero_smul (R := K) (f x)
  smul_zero a := ext fun _ => smul_zero (V := W) a

theorem smul_apply (a : K) (f : LinearMap K V W) (x : V) : (a • f) x = a • f x := rfl

end

section
variable [Semiring K] [AddCommMonoid V] [AddCommGroup W] [Module K V] [Module K W]

instance : AddCommGroup (LinearMap K V W) where
  neg f :=
    { toFun := fun x => -f x
      map_add := fun x y => by rw [f.map_add, neg_add]
      map_smul := fun a x => by rw [f.map_smul, smul_neg] }
  neg_add_cancel f := ext fun x => neg_add_cancel (f x)

theorem neg_apply (f : LinearMap K V W) (x : V) : (-f) x = -f x := rfl

end
end Tsumugi.LinearMap
