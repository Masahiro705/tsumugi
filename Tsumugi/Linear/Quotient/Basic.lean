import Tsumugi.Linear.Subspace

/-!
# Subspaces as types and quotient modules

Equality in a quotient is exactly membership of the difference in
the given subspace. All operations descend from representatives.
There is no operation choosing a representative.
-/

namespace Tsumugi.Subspace

universe u v w

variable {K : Type u} {V : Type v} {W : Type w}

section Inclusion

variable [Semiring K] [AddCommMonoid V] [Module K V] (S : Subspace K V)

/-- The elements of S as a type with its own linear structure. -/
def Space := {x : V // x ∈ S}

instance : AddCommMonoid S.Space where
  zero := ⟨0, S.zero_mem⟩
  add x y := ⟨x.val + y.val, S.add_mem x.property y.property⟩
  add_assoc x y z := Subtype.ext (add_assoc x.val y.val z.val)
  add_comm x y := Subtype.ext (add_comm x.val y.val)
  zero_add x := Subtype.ext (zero_add x.val)

instance : Module K S.Space where
  smul a x := ⟨a • x.val, S.smul_mem a x.property⟩
  one_smul x := Subtype.ext (one_smul (R := K) x.val)
  mul_smul a b x := Subtype.ext (mul_smul a b x.val)
  smul_add a x y := Subtype.ext (smul_add a x.val y.val)
  add_smul a b x := Subtype.ext (add_smul a b x.val)
  zero_smul x := Subtype.ext (zero_smul (R := K) x.val)
  smul_zero a := Subtype.ext (smul_zero (V := V) a)

def inclusion : LinearMap K S.Space V where
  toFun x := x.val
  map_add _ _ := rfl
  map_smul _ _ := rfl

theorem inclusion_injective : Function.Injective S.inclusion := fun _ _ h => Subtype.ext h

theorem inclusion_range : S.inclusion.range = S :=
  ext fun x => ⟨fun ⟨y, h⟩ => h ▸ y.property, fun h => ⟨⟨x, h⟩, rfl⟩⟩

end Inclusion

variable [CommRing K] [AddCommGroup V] [Module K V] (S : Subspace K V)

instance : AddCommGroup S.Space where
  neg x := ⟨-x.val, S.neg_mem x.property⟩
  neg_add_cancel x := Subtype.ext (neg_add_cancel x.val)

/-- Congruence modulo S, with no global Setoid instance on V. -/
def congruence : Setoid V where
  r x y := x + -y ∈ S
  iseqv := by
    constructor
    · intro x
      rw [add_neg_cancel]
      exact S.zero_mem
    · intro x y h
      have h' := S.neg_mem h
      rwa [neg_add, neg_neg, add_comm] at h'
    · intro x y z h g
      have he := S.add_mem h g
      rwa [add_assoc, neg_add_cancel_left] at he

/-- Cosets V/S. -/
def Cosets := Quotient S.congruence

/-- Projection of a single representative. -/
def coset (x : V) : S.Cosets := Quotient.mk S.congruence x

theorem coset_eq_iff (x y : V) : S.coset x = S.coset y ↔ x + -y ∈ S :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

private def cosetAdd : S.Cosets → S.Cosets → S.Cosets :=
  Quotient.lift₂ (s₁ := S.congruence) (s₂ := S.congruence)
    (fun x y => S.coset (x+y)) (by
      intro x y x' y' hx hy
      apply (S.coset_eq_iff _ _).mpr
      rw [neg_add, add_add_add_comm]
      exact S.add_mem hx hy)

private def cosetNeg : S.Cosets → S.Cosets :=
  Quotient.lift (s := S.congruence) (fun x => S.coset (-x)) (by
    intro x y h
    apply (S.coset_eq_iff _ _).mpr
    rw [← neg_add]
    exact S.neg_mem h)

private def cosetSmul (a : K) : S.Cosets → S.Cosets :=
  Quotient.lift (s := S.congruence) (fun x => S.coset (a • x)) (by
    intro x y h
    apply (S.coset_eq_iff _ _).mpr
    rw [← smul_neg, ← smul_add]
    exact S.smul_mem a h)

instance : AddCommGroup S.Cosets where
  zero := S.coset 0
  add := S.cosetAdd
  neg := S.cosetNeg
  add_assoc x y z := Quotient.inductionOn₃ x y z fun a b c => congrArg S.coset (add_assoc a b c)
  add_comm x y := Quotient.inductionOn₂ x y fun a b => congrArg S.coset (add_comm a b)
  zero_add x := Quotient.inductionOn x fun a => congrArg S.coset (zero_add a)
  neg_add_cancel x := Quotient.inductionOn x fun a => congrArg S.coset (neg_add_cancel a)

instance : Module K S.Cosets where
  smul := S.cosetSmul
  one_smul x := Quotient.inductionOn x fun y => congrArg S.coset (one_smul (R := K) y)
  mul_smul a b x := Quotient.inductionOn x fun y => congrArg S.coset (mul_smul a b y)
  smul_add a x y := Quotient.inductionOn₂ x y fun v w => congrArg S.coset (smul_add a v w)
  add_smul a b x := Quotient.inductionOn x fun y => congrArg S.coset (add_smul a b y)
  zero_smul x := Quotient.inductionOn x fun y => congrArg S.coset (zero_smul (R := K) y)
  smul_zero a := congrArg S.coset (smul_zero a)

def projection : LinearMap K V S.Cosets where
  toFun := S.coset
  map_add _ _ := rfl
  map_smul _ _ := rfl

theorem projection_surjective : Function.Surjective S.projection :=
  fun q => Quotient.exists_rep q

theorem projection_ker : S.projection.ker = S := by
  apply ext
  intro x
  change S.coset x = S.coset 0 ↔ x ∈ S
  rw [coset_eq_iff, neg_zero, add_zero]

variable [AddCommGroup W] [Module K W]

/-- Descend a linear map that vanishes on S. -/
def descend (f : LinearMap K V W) (h : S ≤ f.ker) : LinearMap K S.Cosets W where
  toFun := Quotient.lift (s := S.congruence) f fun x y e => (f.map_eq_iff x y).mpr (h e)
  map_add x y := Quotient.inductionOn₂ x y f.map_add
  map_smul a x := Quotient.inductionOn x (f.map_smul a)

theorem descend_projection (f : LinearMap K V W) (h : S ≤ f.ker) :
    (S.descend f h).comp S.projection = f := rfl

theorem descend_unique (f : LinearMap K V W) (h : S ≤ f.ker)
    (g : LinearMap K S.Cosets W) (he : g.comp S.projection = f) : g = S.descend f h := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := S.projection_surjective q
  exact congrArg (fun k : LinearMap K V W => k x) he

/-- Universal property in Prop, with a separate data-valued construction. -/
theorem factors_iff (f : LinearMap K V W) :
    HasUnique (fun g : LinearMap K S.Cosets W => g.comp S.projection = f) ↔ S ≤ f.ker := by
  constructor
  · intro he x hx
    obtain ⟨g, rfl⟩ := he.exists_witness
    have h : S.projection x = 0 := by
      rw [← S.projection.mem_ker, S.projection_ker]
      exact hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, h, g.map_zero]
  · intro h
    exact ⟨⟨S.descend f h, rfl⟩, fun {a b} ha hb =>
      (S.descend_unique f h a ha).trans (S.descend_unique f h b hb).symm⟩

end Tsumugi.Subspace
