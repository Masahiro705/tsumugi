import Tsumugi.Group.Quotient

/-! Explicit left actions. Several actions on the same type can be used
simultaneously without changing the interpretation of a scalar operation. -/
namespace Tsumugi
universe u v w
open Group
structure Action (G : Type u) (X : Type v) [Group G] where
  act : G → X → X
  one (x : X) : act 1 x = x
  mul (g h : G) (x : X) : act (g*h) x = act g (act h x)

namespace Action
variable {G : Type u} [Group G] {X : Type v} (A : Action G X)
  {g h : G} {x y z : X}
theorem cancelAct (g : G) (x : X) : A.act g⁻¹ (A.act g x) = x := by
  rw [← A.mul,inv_mul,A.one]
theorem actCancel (g : G) (x : X) : A.act g (A.act g⁻¹ x) = x := by
  rw [← A.mul,mul_inv,A.one]
theorem inj (g : G) : Function.Injective (A.act g) :=
  fun {x y} e => (A.cancelAct g x).symm.trans ((congrArg _ e).trans (A.cancelAct g y))

def orbitOn (H : Subgroup G) (x y : X) := ∃ g, g ∈ H ∧ A.act g x = y
def orbit (x y : X) := ∃ g, A.act g x = y
def Fixed (H : Subgroup G) (x : X) := ∀ g, g ∈ H → A.act g x = x
def Invariant (H : Subgroup G) (s : X → Prop) :=
  ∀ ⦃g⦄, g ∈ H → ∀ ⦃x⦄, s x → s (A.act g x)

theorem orbit_top (x y : X) : A.orbitOn (.top G) x y ↔ A.orbit x y :=
  ⟨fun ⟨g,_,e⟩ => ⟨g,e⟩,fun ⟨g,e⟩ => ⟨g,trivial,e⟩⟩
variable {H : Subgroup G}
theorem refl (H : Subgroup G) (x : X) : A.orbitOn H x x := ⟨1,H.one_mem,A.one _⟩
theorem symm (t : A.orbitOn H x y) : A.orbitOn H y x := by
  obtain ⟨g,k,rfl⟩ := t
  exact ⟨_,H.inv_mem k,A.cancelAct _ _⟩
theorem trans (a : A.orbitOn H x y) (b : A.orbitOn H y z) : A.orbitOn H x z := by
  obtain ⟨g,u,rfl⟩ := a
  obtain ⟨h,v,rfl⟩ := b
  exact ⟨_,H.mul_mem v u,A.mul _ _ _⟩

def stabilizer (x : X) : Subgroup G where
  carrier g := A.act g x = x
  one_mem := A.one _
  mul_mem := by intro g h hg hh; rw [A.mul,hh,hg]
  inv_mem := by
    intro g hg
    exact (congrArg (A.act g⁻¹) hg).symm.trans (A.cancelAct _ _)

theorem eq_act_iff : A.act g x = A.act h x ↔ g⁻¹*h ∈ A.stabilizer x := by
  change _ ↔ A.act (g⁻¹*h) x = x
  rw [A.mul]
  exact ⟨fun e => by rw [← e,A.cancelAct],fun e => A.inj g⁻¹ ((A.cancelAct g x).trans e.symm)⟩

/-- The orbit map on the coset space is defined by quotient elimination,
even when the stabilizer is not normal. -/
def orbitMap (x : X) : (A.stabilizer x).Cosets → {y // A.orbit x y} :=
  @Quotient.lift G _ (A.stabilizer x).leftRel (fun g => ⟨A.act g x,g,rfl⟩)
    (fun _ _ e => Subtype.ext (A.eq_act_iff.mpr e))

theorem orbitMap_coset (x : X) (g : G) :
    (A.orbitMap x ((A.stabilizer x).coset g)).val = A.act g x := rfl

theorem orbit_stabilizer (x : X) :
    Function.Injective (A.orbitMap x) ∧ Function.Surjective (A.orbitMap x) := by
  constructor
  · intro a b
    obtain ⟨g,rfl⟩ := (A.stabilizer x).coset_surj a
    obtain ⟨h,rfl⟩ := (A.stabilizer x).coset_surj b
    exact fun e => (A.stabilizer x).coset_eq.mpr (A.eq_act_iff.mp (congrArg Subtype.val e))
  · rintro ⟨_,g,rfl⟩
    exact ⟨(A.stabilizer x).coset g,rfl⟩

theorem orbitMap_equivariant (x : X) (g h : G) :
    (A.orbitMap x ((A.stabilizer x).coset (g*h))).val =
      A.act g (A.orbitMap x ((A.stabilizer x).coset h)).val := A.mul _ _ _

def restrict (H : Subgroup G) : Action H.Elem X :=
  ⟨fun g => A.act g.val,A.one,fun g h => A.mul g.val h.val⟩
def regular (G : Type u) [Group G] : Action G G := ⟨(· * ·),one_mul,mul_assoc⟩
def conjugation (G : Type u) [Group G] : Action G G := ⟨conj,one_conj,mul_conj⟩

def onSets : Action G (X → Prop) where
  act g s x := s (A.act g⁻¹ x)
  one s := funext fun x => by rw [inv_one,A.one]
  mul g h s := funext fun x => by rw [inv_mul_rev,A.mul]

theorem mem_image (g : G) (s : X → Prop) (x : X) :
    A.onSets.act g s x ↔ ∃ y, s y ∧ A.act g y = x := by
  constructor
  · exact fun h => ⟨_,h,A.actCancel g x⟩
  · rintro ⟨y,hy,rfl⟩
    change s (A.act g⁻¹ (A.act g y))
    rwa [A.cancelAct]

def onCosets (H : Subgroup G) : Action G H.Cosets where
  act g := @Quotient.lift G _ H.leftRel (fun x => H.coset (g*x))
    (fun _ _ e => H.coset_shift g (H.coset_eq.mpr e))
  one x := by
    obtain ⟨a,rfl⟩ := H.coset_surj x
    exact congrArg H.coset (one_mul a)
  mul g h x := by
    obtain ⟨a,rfl⟩ := H.coset_surj x
    exact congrArg H.coset (mul_assoc g h a)

theorem coset_fixed_iff (H K : Subgroup G) (g : G) :
    (onCosets K).Fixed H (K.coset g) ↔ ∀ x, x ∈ H → conj g⁻¹ x ∈ K := by
  have step (x : G) : K.coset (x*g) = K.coset g ↔ conj g⁻¹ x ∈ K := by
    rw [eq_comm,K.coset_eq,conj,inv_inv,mul_assoc]
  exact ⟨fun h x hx => (step x).mp (h x hx),fun h x hx => (step x).mpr (h x hx)⟩

def onSubgroups (G : Type u) [Group G] : Action G (Subgroup G) where
  act g H := {
    carrier x := conj g⁻¹ x ∈ H
    one_mem := by rw [conj_one]; exact H.one_mem
    mul_mem := by intro x y hx hy; rw [conj_mul]; exact H.mul_mem hx hy
    inv_mem := by intro x hx; rw [conj_inv]; exact H.inv_mem hx }
  one H := Subgroup.ext fun x => by change conj (1 : G)⁻¹ x ∈ H ↔ _; rw [inv_one,one_conj]
  mul g h H := Subgroup.ext fun x => by
    change conj (g*h)⁻¹ x ∈ H ↔ conj h⁻¹ (conj g⁻¹ x) ∈ H
    rw [inv_mul_rev,mul_conj]
end Action

namespace Subgroup
variable {G : Type u} [Group G] {H K : Subgroup G}

def conjugate (g : G) (H : Subgroup G) := (Action.onSubgroups G).act g H
theorem mem_conjugate {g x : G} : x ∈ conjugate g H ↔ conj g⁻¹ x ∈ H := Iff.rfl
theorem conj_mem {g x : G} : conj g x ∈ conjugate g H ↔ x ∈ H := by
  rw [mem_conjugate,conj_cancel]

def normalizer (H : Subgroup G) := (Action.onSubgroups G).stabilizer H
theorem normalizes_iff : H.Normalizes K ↔ H ≤ K.normalizer := by
  constructor
  · intro h g hg
    change conjugate g K = K
    exact ext fun _ => mem_conjugate.trans (h.iff_mem (H.inv_mem hg))
  · intro h g hg x hx
    have k : conjugate g K = K := h hg
    exact k ▸ (conj_mem (g := g)).mpr hx

theorem le_normalizer (H : Subgroup G) : H ≤ H.normalizer :=
  normalizes_iff.mp H.self_normalizes
theorem normal_iff : H.Normal ↔ ∀ g, conjugate g H = H :=
  ⟨fun h g => normalizes_iff.mp (h.normalizes (top G)) (x := g) trivial,
   fun h g _ hx => (normalizes_iff (H := top G) (K := H)).mpr
     (fun x _ => h x) (x := g) trivial hx⟩

def centralizer (x : G) := (Action.conjugation G).stabilizer x
def conjClass (x : G) := (Action.conjugation G).orbit x
theorem mem_centralizer {g x : G} : g ∈ centralizer x ↔ g*x = x*g := conj_eq_self
def center (G : Type u) [Group G] : Subgroup G where
  carrier x := ∀ y, x ∈ centralizer y
  one_mem y := (centralizer y).one_mem
  mul_mem h k y := (centralizer y).mul_mem (h y) (k y)
  inv_mem h y := (centralizer y).inv_mem (h y)
theorem center_fixed {x : G} :
    x ∈ center G ↔ (Action.conjugation G).Fixed (top G) x :=
  ⟨fun h y _ => conj_eq_self.mpr (mem_centralizer.mp (h y)).symm,
   fun h y => mem_centralizer.mpr (conj_eq_self.mp (h y trivial)).symm⟩
end Subgroup
end Tsumugi
