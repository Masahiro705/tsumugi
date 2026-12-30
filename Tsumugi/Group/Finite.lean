import Tsumugi.Group.Counting
import Tsumugi.Logic.Principles

/-!
# What is finite about a finite group?

The elements of a subgroup can be enumerated precisely when membership
splits in Prop. In a nontrivial finite group, silently demanding this for
all normal subgroups is already as strong as excluded middle.
-/

namespace Tsumugi
universe u v
variable {α : Type u} {β : Type v} {n m : Nat}

theorem HasOrder.fin (n : Nat) : HasOrder (Fin n) n :=
  ⟨List.finRange n,List.nodup_finRange n,fun x => ⟨fun _ => trivial,
    fun _ => List.mem_finRange x⟩,List.length_finRange⟩

theorem HasSize.subtype {s : α → Prop} : HasSize s n ↔ HasOrder (Subtype s) n := by
  constructor
  · intro h
    have k : HasSize (fun _ : Subtype s => True) (n*1) := by
      refine h.fibers Subtype.val (fun x _ => x.property) ?_
      intro y hy
      exact (HasSize.single (⟨y,hy⟩ : Subtype s)).congr fun _ =>
        ⟨fun e => ⟨trivial,congrArg Subtype.val e⟩,fun e => Subtype.ext e.2⟩
    rw [Nat.mul_one] at k
    exact k
  · intro h
    refine (h.all.map Subtype.val (fun _ _ _ _ e => Subtype.ext e)).congr fun x => ?_
    exact ⟨fun ⟨y,_,e⟩ => e ▸ y.property,fun u => ⟨⟨x,u⟩,trivial,rfl⟩⟩

theorem HasOrder.of_bijection (h : HasOrder α n) (f : α → β)
    (inj : Function.Injective f) (surj : Function.Surjective f) : HasOrder β n :=
  (h.all.map f (fun _ _ _ _ e => inj e)).congr fun y =>
    ⟨fun _ => trivial,fun _ => (surj y).imp fun _ e => ⟨trivial,e⟩⟩

theorem HasOrder.finite_iff (g : HasOrder α n) (s : α → Prop) :
    (∃ k, HasSize s k) ↔ ∀ x, s x ∨ ¬ s x :=
  ⟨fun ⟨_,k⟩ => g.mem k,fun h => g.all.filter _ (fun _ _ => trivial) (fun x _ => h x)⟩

variable {G : Type u} [Group G] {H : Subgroup G}

namespace Subgroup
theorem normal_iff_kernel : H.Normal ↔
    ∃ (K : Type u) (_ : Group K) (f : GroupHom G K), f.ker = H := by
  constructor
  · exact fun h => ⟨_,_,proj h,proj_ker h⟩
  · rintro ⟨K,i,f,rfl⟩; exact f.ker_normal

theorem size_iff (g : HasOrder G n) :
    (∃ k, HasSize H.carrier k) ↔ ∀ x, x ∈ H ∨ x ∉ H :=
  g.finite_iff H.carrier

/-- A possibly undecided proposition controls just the elements away from 1. -/
def optional (G : Type u) [Group G] (P : Prop) : Subgroup G where
  carrier x := x = 1 ∨ P
  one_mem := .inl rfl
  mul_mem := by
    rintro _ _ (rfl | h) (rfl | k)
    · exact .inl (Group.one_mul _)
    · exact .inr k
    · exact .inr h
    · exact .inr h
  inv_mem := by rintro _ (rfl | h); exact .inl Group.inv_one; exact .inr h

theorem optional_normal (P : Prop) : (optional G P).Normal := by
  rintro x _ (rfl | h)
  · exact .inl (Group.conj_one x)
  · exact .inr h

theorem all_normal_sizes_iff_em (g : HasOrder G n) {x : G} (hx : x ≠ 1) :
    (∀ H : Subgroup G, H.Normal → ∃ k, HasSize H.carrier k) ↔ EM := by
  constructor
  · intro h P
    have a := (size_iff g).mp (h (optional G P) (optional_normal P)) x
    exact a.imp (fun t => Or.resolve_left t hx) (fun t k => t (.inr k))
  · exact fun em H _ => (size_iff g).mpr fun y => em (y ∈ H)

theorem all_sizes_iff_em (g : HasOrder G n) {x : G} (hx : x ≠ 1) :
    (∀ H : Subgroup G, ∃ k, HasSize H.carrier k) ↔ EM :=
  ⟨fun h => (all_normal_sizes_iff_em g hx).mp fun H _ => h H,
    fun em H => (size_iff g).mpr fun y => em (y ∈ H)⟩

theorem size_iff_cosets (g : HasOrder G n) :
    (∃ k, HasSize H.carrier k) ↔ ∃ d, HasOrder H.Cosets d := by
  constructor
  · rintro ⟨_,k⟩
    obtain ⟨d,hd,_⟩ := lagrange g k
    exact ⟨d,hd⟩
  · rintro ⟨d,hd⟩
    refine (size_iff g).mpr fun x => ?_
    have e : H.coset 1 = H.coset x ↔ x ∈ H := by
      rw [H.coset_eq,Group.inv_one,Group.one_mul]
    exact (hd.casesEq _ _).imp e.mp (fun k h => k (e.mpr h))

/-- A finite index is always positive, even in an infinite group. -/
theorem index_pos (h : HasOrder H.Cosets n) : 0 < n := h.all.pos (x := H.coset 1) trivial
end Subgroup
end Tsumugi
