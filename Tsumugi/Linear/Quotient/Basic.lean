import Tsumugi.Linear.Subspace

/-!
# Subspaces as types and quotient modules

Equality in the Bourne quotient identifies x and y when x+s = y+t
for some s,t in the subsemimodule. This reduces to membership of the
difference over rings. All operations descend from representatives.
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

section Negation
variable [CommRing K] [AddCommGroup V] [Module K V] (S : Subspace K V)

instance : AddCommGroup S.Space where
  neg x := ⟨-x.val, S.neg_mem x.property⟩
  neg_add_cancel x := Subtype.ext (neg_add_cancel x.val)

end Negation

section Bourne
variable [Semiring K] [AddCommMonoid V] [Module K V] (S : Subspace K V)

/-- The Bourne congruence, with no global Setoid instance on V. -/
def congruence : Setoid V where
  r x y := ∃ s t, s ∈ S ∧ t ∈ S ∧ x+s = y+t
  iseqv := by
    constructor
    · exact fun _ => ⟨0,0,S.zero_mem,S.zero_mem,rfl⟩
    · rintro _ _ ⟨s,t,hs,ht,e⟩
      exact ⟨t,s,ht,hs,e.symm⟩
    · rintro x y z ⟨a,b,ha,hb,e⟩ ⟨c,d,hc,hd,g⟩
      refine ⟨a+c,d+b,S.add_mem ha hc,S.add_mem hd hb,?_⟩
      rw [← add_assoc, e, add_assoc, add_comm b, ← add_assoc, g, add_assoc]

/-- Cosets V/S. -/
def Cosets := Quotient S.congruence

/-- Projection of a single representative. -/
def coset (x : V) : S.Cosets := Quotient.mk S.congruence x

theorem coset_eq_iff_add (x y : V) :
    S.coset x = S.coset y ↔ ∃ s t, s ∈ S ∧ t ∈ S ∧ x+s = y+t :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

private def cosetAdd : S.Cosets → S.Cosets → S.Cosets :=
  Quotient.lift₂ (s₁ := S.congruence) (s₂ := S.congruence)
    (fun x y => S.coset (x+y)) (by
      rintro x y x' y' ⟨a,b,ha,hb,e⟩ ⟨c,d,hc,hd,g⟩
      apply (S.coset_eq_iff_add _ _).mpr
      refine ⟨a+c,b+d,S.add_mem ha hc,S.add_mem hb hd,?_⟩
      rw [add_add_add_comm x, add_add_add_comm x', e, g])

private def cosetSmul (a : K) : S.Cosets → S.Cosets :=
  Quotient.lift (s := S.congruence) (fun x => S.coset (a • x)) (by
    rintro x y ⟨b,c,hb,hc,e⟩
    apply (S.coset_eq_iff_add _ _).mpr
    refine ⟨_,_,S.smul_mem a hb,S.smul_mem a hc,?_⟩
    rw [← smul_add, ← smul_add, e])

instance : AddCommMonoid S.Cosets where
  zero := S.coset 0
  add := S.cosetAdd
  add_assoc x y z := Quotient.inductionOn₃ x y z fun a b c => congrArg S.coset (add_assoc a b c)
  add_comm x y := Quotient.inductionOn₂ x y fun a b => congrArg S.coset (add_comm a b)
  zero_add x := Quotient.inductionOn x fun a => congrArg S.coset (zero_add a)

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

theorem le_projection_ker : S ≤ S.projection.ker := by
  intro x hx
  exact (S.coset_eq_iff_add x 0).mpr ⟨0,x,S.zero_mem,hx,add_comm _ _⟩

/-- The quotient has exactly the prescribed zero class precisely for
subtractive subsemimodules. -/
theorem projection_ker_iff_subtractive : S.projection.ker = S ↔ S.Subtractive := by
  constructor
  · intro e
    exact e ▸ S.projection.ker_subtractive
  · intro hs
    apply ext
    intro x
    constructor
    · intro h
      obtain ⟨s,t,hm,ht,e⟩ := (S.coset_eq_iff_add x 0).mp h
      apply hs hm
      rwa [add_comm s, e, zero_add]
    · exact fun h => S.le_projection_ker h

variable [AddCommMonoid W] [Module K W]

/-- Descend a linear map that vanishes on S. -/
def descend (f : LinearMap K V W) (h : S ≤ f.ker) : LinearMap K S.Cosets W where
  toFun := Quotient.lift (s := S.congruence) f (by
    rintro x y ⟨s,t,hs,ht,e⟩
    have he := congrArg f e
    rwa [f.map_add, f.map_add, show f s = 0 from h hs, show f t = 0 from h ht,
      add_zero, add_zero] at he)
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
    have h : S.projection x = 0 := S.le_projection_ker hx
    rw [LinearMap.mem_ker, LinearMap.comp_apply, h, g.map_zero]
  · intro h
    exact ⟨⟨S.descend f h, rfl⟩, fun {a b} ha hb =>
      (S.descend_unique f h a ha).trans (S.descend_unique f h b hb).symm⟩

end Bourne

section Group
variable [Semiring K] [AddCommGroup V] [Module K V] (S : Subspace K V)

private def cosetNeg : S.Cosets → S.Cosets :=
  Quotient.lift (s := S.congruence) (fun x => S.coset (-x)) (by
    rintro x y ⟨s,t,hs,ht,e⟩
    apply (S.coset_eq_iff_add _ _).mpr
    refine ⟨t,s,ht,hs,?_⟩
    have he := congrArg (fun z => -x + (-y + z)) e.symm
    change -x + (-y + (y+t)) = -x + (-y + (x+s)) at he
    rwa [neg_add_cancel_left, add_left_comm (-x) (-y) (x+s), neg_add_cancel_left] at he)

instance : AddCommGroup S.Cosets where
  neg := S.cosetNeg
  neg_add_cancel x := Quotient.inductionOn x fun a => congrArg S.coset (neg_add_cancel a)

theorem coset_eq_iff_of_subtractive (hs : S.Subtractive) (x y : V) :
    S.coset x = S.coset y ↔ x + -y ∈ S := by
  change S.projection x = S.projection y ↔ _
  rw [S.projection.map_eq_iff, ← S.projection.mem_ker,
    S.projection_ker_iff_subtractive.mpr hs]

end Group

theorem projection_ker [CommRing K] [AddCommMonoid V] [Module K V] (S : Subspace K V) :
    S.projection.ker = S :=
  S.projection_ker_iff_subtractive.mpr S.subtractive

theorem coset_eq_iff [CommRing K] [AddCommGroup V] [Module K V] (S : Subspace K V) (x y : V) :
    S.coset x = S.coset y ↔ x + -y ∈ S :=
  S.coset_eq_iff_of_subtractive S.subtractive x y

end Tsumugi.Subspace
