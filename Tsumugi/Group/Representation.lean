import Tsumugi.Group.Action

/-!
# Actions as permutation representations

The inverse of the permutation attached to g is supplied by the action
of its inverse. Cayley's inverse evaluates at the identity.
-/

namespace Tsumugi
universe u v
variable {G : Type u} [Group G] {X : Type v}

namespace GroupHom
variable {K : Type v} [Group K] (f : GroupHom G K)
theorem ext {f g : GroupHom G K} (h : ∀ x, f x = g x) : f = g := by
  have e : f.toFun = g.toFun := funext h
  cases f; cases g; cases e; rfl

theorem injective_iff : Function.Injective f ↔ f.ker = Subgroup.bot G := by
  constructor
  · intro h
    exact Subgroup.ext fun x => ⟨fun k => h ((show f x = 1 from k).trans f.map_one.symm),
      fun h => (congrArg f (show x = 1 from h)).trans f.map_one⟩
  · intro h x y e
    have t := f.ker_iff.mpr e
    rw [h] at t
    exact Group.inv_mul_eq_one.mp t

theorem surjective_iff : Function.Surjective f ↔ f.range = Subgroup.top K :=
  ⟨fun h => Subgroup.ext fun y => ⟨fun _ => trivial,fun _ => h y⟩,
    fun h y => show y ∈ f.range from h.symm ▸ (show y ∈ Subgroup.top K from trivial)⟩

def isoRange (inj : Function.Injective f) : GroupIso G f.range.Elem :=
  ⟨f.ontoRange,fun _ _ h => inj (congrArg Subtype.val h),f.surj_range⟩
end GroupHom

structure Permutation (X : Type v) where
  apply : X → X
  undo : X → X
  left (x : X) : undo (apply x) = x
  right (x : X) : apply (undo x) = x

namespace Permutation
instance : CoeFun (Permutation X) (fun _ => X → X) := ⟨apply⟩

theorem ext {f g : Permutation X} (h : ∀ x, f x = g x) : f = g := by
  have a : f.apply = g.apply := funext h
  have b : f.undo = g.undo := funext fun y =>
    (congrArg f.undo (g.right y)).symm.trans (by rw [← a,f.left])
  cases f; cases g; cases a; cases b; rfl

instance : Group (Permutation X) where
  mul f g := ⟨fun x => f (g x),fun x => g.undo (f.undo x),
    fun x => by rw [f.left,g.left],fun x => by rw [g.right,f.right]⟩
  one := ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  inv f := ⟨f.undo,f.apply,f.right,f.left⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  inv_mul f := ext f.left

theorem mul_apply (f g : Permutation X) (x : X) : (f*g) x = f (g x) := rfl
end Permutation

namespace Action
open Group Subgroup
variable (A : Action G X)

def representation : GroupHom G (Permutation X) where
  toFun g := ⟨A.act g,A.act g⁻¹,A.cancelAct g,A.actCancel g⟩
  map_mul g h := Permutation.ext (A.mul g h)

def ofRepresentation (f : GroupHom G (Permutation X)) : Action G X where
  act g x := f g x
  one x := by rw [f.map_one]; rfl
  mul g h x := by rw [f.map_mul]; rfl

theorem of_representation : ofRepresentation A.representation = A := by cases A; rfl
theorem representation_of (f : GroupHom G (Permutation X)) :
    (ofRepresentation f).representation = f :=
  GroupHom.ext fun _ => Permutation.ext fun _ => rfl

def Faithful : Prop := ∀ ⦃g h⦄, (∀ x, A.act g x = A.act h x) → g = h

theorem faithful_iff : A.Faithful ↔ Function.Injective A.representation :=
  ⟨fun t _ _ e => t (fun x => congrArg (fun f : Permutation X => f x) e),
    fun t _ _ e => t (Permutation.ext e)⟩
theorem faithful_iff_ker : A.Faithful ↔ A.representation.ker = bot G :=
  A.faithful_iff.trans A.representation.injective_iff

theorem mem_ker {g : G} : g ∈ A.representation.ker ↔ ∀ x, g ∈ A.stabilizer x :=
  ⟨fun e x => congrArg (fun f : Permutation X => f x)
    (show A.representation g = 1 from e),fun e => Permutation.ext e⟩

theorem stabilizer_act (g : G) (x : X) :
    A.stabilizer (A.act g x) = conjugate g (A.stabilizer x) := by
  apply Subgroup.ext
  intro h
  rw [mem_conjugate]
  change A.act h (A.act g x) = A.act g x ↔ A.act (conj g⁻¹ h) x = x
  rw [conj,inv_inv,A.mul,A.mul]
  exact ⟨fun e => by rw [e,A.cancelAct],fun e => A.inj g⁻¹ (e.trans (A.cancelAct g x).symm)⟩

theorem orbitMap_act (g : G) (x : X) (q : (A.stabilizer x).Cosets) :
    (A.orbitMap x ((onCosets (A.stabilizer x)).act g q)).val = A.act g (A.orbitMap x q).val := by
  obtain ⟨h,rfl⟩ := (A.stabilizer x).coset_surj q
  exact A.orbitMap_equivariant x g h

theorem regular_faithful (G : Type u) [Group G] : (regular G).Faithful := by
  intro g h k
  exact (mul_one g).symm.trans ((k 1).trans (mul_one h))

/-- Cayley's isomorphism onto the subgroup of left translations. -/
def cayley (G : Type u) [Group G] : GroupIso G (regular G).representation.range.Elem :=
  (regular G).representation.isoRange ((regular G).faithful_iff.mp (regular_faithful G))

def cayleyInverse (G : Type u) [Group G] :
    GroupIso (regular G).representation.range.Elem G :=
  (cayley G).reverse (fun f => f.val 1) (by
    rintro ⟨_,g,rfl⟩
    exact congrArg (cayley G) (mul_one g))

theorem cayley_left (g : G) : cayleyInverse G (cayley G g) = g := mul_one _
theorem cayley_right (f : (regular G).representation.range.Elem) :
    cayley G (cayleyInverse G f) = f := by
  obtain ⟨g,rfl⟩ := (cayley G).surjective f
  rw [cayley_left]
end Action

namespace Subgroup
/-- The largest normal subgroup contained in H. -/
def core (H : Subgroup G) := (Action.onCosets H).representation.ker
theorem core_normal (H : Subgroup G) : H.core.Normal := GroupHom.ker_normal _
theorem mem_core {H : Subgroup G} {x : G} :
    x ∈ H.core ↔ ∀ g, Group.conj g⁻¹ x ∈ H := by
  rw [core,Action.mem_ker]
  have e (g : G) : x ∈ (Action.onCosets H).stabilizer (H.coset g) ↔ Group.conj g⁻¹ x ∈ H := by
    change H.coset (x*g) = H.coset g ↔ _
    rw [eq_comm,H.coset_eq,Group.conj,Group.inv_inv,Group.mul_assoc]
  constructor
  · exact fun h g => (e g).mp (h _)
  · intro h q
    obtain ⟨g,rfl⟩ := H.coset_surj q
    exact (e g).mpr (h g)

theorem core_le (H : Subgroup G) : H.core ≤ H := by
  intro x h
  have k := mem_core.mp h 1
  rwa [Group.inv_one,Group.one_conj] at k

theorem Normal.le_core_iff {H N : Subgroup G} (h : N.Normal) : N ≤ H.core ↔ N ≤ H :=
  ⟨fun t _ u => H.core_le (t u),fun t _ u => mem_core.mpr fun _ => t (h _ u)⟩
theorem core_eq_iff (H : Subgroup G) : H.core = H ↔ H.Normal :=
  ⟨fun h => h ▸ H.core_normal,
    fun h => antisymm H.core_le (h.le_core_iff.mpr fun _ u => u)⟩
end Subgroup
end Tsumugi
