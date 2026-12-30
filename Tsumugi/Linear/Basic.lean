import Tsumugi.Algebra.FiniteSum

/-!
# Linear maps

The scalar type is explicit. Preservation of zero follows by acting by
the zero scalar.
-/

namespace Tsumugi

universe u v w t s

structure LinearMap (K : Type u) (V : Type v) (W : Type w)
    [Semiring K] [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W] where
  toFun : V → W
  map_add (x y : V) : toFun (x+y) = toFun x + toFun y
  map_smul (a : K) (x : V) : toFun (a • x) = a • toFun x

namespace LinearMap

section
variable {K : Type u} {V : Type v} {W : Type w} {X : Type t} {Y : Type s}
  [Semiring K] [AddCommMonoid V] [AddCommMonoid W] [AddCommMonoid X] [AddCommMonoid Y]
  [Module K V] [Module K W] [Module K X] [Module K Y]

instance : CoeFun (LinearMap K V W) (fun _ => V → W) := ⟨toFun⟩

theorem ext {f g : LinearMap K V W} (h : ∀ x, f x = g x) : f = g := by
  cases f with
  | mk f a b =>
    cases g with
    | mk g c d =>
      have e : f = g := funext h
      cases e
      rfl

theorem map_zero (f : LinearMap K V W) : f 0 = 0 := by
  have e := f.map_smul 0 0
  rwa [zero_smul, zero_smul] at e

def id (K : Type u) (V : Type v) [Semiring K] [AddCommMonoid V] [Module K V] :
    LinearMap K V V where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl

def comp (g : LinearMap K W X) (f : LinearMap K V W) : LinearMap K V X where
  toFun x := g (f x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_smul a x := by rw [f.map_smul, g.map_smul]

theorem comp_apply (g : LinearMap K W X) (f : LinearMap K V W) (x : V) :
    g.comp f x = g (f x) := rfl

theorem comp_id (f : LinearMap K V W) : f.comp (id K V) = f := rfl

theorem id_comp (f : LinearMap K V W) : (id K W).comp f = f := rfl

theorem comp_assoc (h : LinearMap K X Y) (g : LinearMap K W X) (f : LinearMap K V W) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end

section
variable {K : Type u} {V : Type v} {W : Type w}
  [Semiring K] [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]

theorem map_neg (f : LinearMap K V W) (x : V) : f (-x) = -f x := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← f.map_add, add_neg_cancel, f.map_zero]

end

/-- Subtraction is needed only in the domain. On the image the two
terms cancel because they already cancel before applying f. -/
theorem map_eq_iff {K : Type u} {V : Type v} {W : Type w}
    [Semiring K] [AddCommGroup V] [AddCommMonoid W] [Module K V] [Module K W]
    (f : LinearMap K V W) (x y : V) :
    f x = f y ↔ f (x + -y) = 0 := by
  constructor
  · intro h
    rw [f.map_add, h, ← f.map_add, add_neg_cancel, f.map_zero]
  · intro h
    calc
      f x = f ((x + -y) + y) := by rw [add_assoc, neg_add_cancel, add_zero]
      _ = f y := by rw [f.map_add, h, zero_add]

end LinearMap
end Tsumugi
