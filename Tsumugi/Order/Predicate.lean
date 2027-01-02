import Tsumugi.Order.FixedPoint

/-!
# Induction and coinduction on predicates

Intersections and unions are given by quantifiers. Work pointwise so that
even unfolding a fixed predicate does not use extensionality.
-/
namespace Tsumugi.Order.Pred
universe u
variable {α : Type u}

def Sub (P Q : α → Prop) : Prop := ∀ ⦃x⦄, P x → Q x

def inclusion (α : Type u) : Preorder (α → Prop) where
  le := Sub
  refl _ _ h := h
  trans h k _ hx := k (h hx)

def Mono (F : (α → Prop) → α → Prop) : Prop :=
  ∀ ⦃P Q⦄, Sub P Q → Sub (F P) (F Q)

def inter (S : (α → Prop) → Prop) (x : α) : Prop := ∀ P, S P → P x

def union (S : (α → Prop) → Prop) (x : α) : Prop := ∃ P, S P ∧ P x

def infima (α : Type u) : (inclusion α).Infima where
  inf := inter
  spec _ := ⟨fun P h _ hx => hx P h, fun _ h _ hx _ hp => h hp hx⟩

def suprema (α : Type u) : (inclusion α).dual.Infima where
  inf := union
  spec _ := ⟨fun P h _ hx => ⟨P,h,hx⟩, fun _ h _ hx =>
    hx.elim fun _ hp => h hp.1 hp.2⟩

/-- An intersection, whether or not the transformer is monotone. -/
def lfp (F : (α → Prop) → α → Prop) : α → Prop := inter ((inclusion α).Pre F)

/-- A union, with a post-fixed predicate as a witness at each point. -/
def gfp (F : (α → Prop) → α → Prop) : α → Prop := union ((inclusion α).Post F)

variable {F G : (α → Prop) → α → Prop} {P : α → Prop}

theorem lfp_induct (h : Sub (F P) P) : Sub (lfp F) P :=
  ((infima α).spec ((inclusion α).Pre F)).lower h

theorem gfp_coinduct (h : Sub P (F P)) : Sub P (gfp F) :=
  ((suprema α).spec ((inclusion α).Post F)).lower h

theorem lfp_iff (m : Mono F) (x : α) : lfp F x ↔ F (lfp F) x := by
  have k := ((infima α).spec ((inclusion α).Pre F)).bounds m
  exact ⟨fun h => k.2 h, fun h => k.1 h⟩

theorem gfp_iff (m : Mono F) (x : α) : gfp F x ↔ F (gfp F) x := by
  have k := Preorder.IsSup.bounds (p := inclusion α)
    ((suprema α).spec ((inclusion α).Post F)) m
  exact ⟨fun h => k.1 h, fun h => k.2 h⟩

/-- It suffices to compare the transformers at the target intersection. -/
theorem lfp_mono (m : Mono G) (h : Sub (F (lfp G)) (G (lfp G))) : Sub (lfp F) (lfp G) :=
  lfp_induct fun x hx => (lfp_iff m x).mpr (h hx)

theorem gfp_mono (m : Mono F) (h : Sub (F (gfp F)) (G (gfp F))) : Sub (gfp F) (gfp G) :=
  gfp_coinduct fun x hx => h ((gfp_iff m x).mp hx)

theorem lfp_sub_gfp (m : Mono F) : Sub (lfp F) (gfp F) :=
  lfp_induct fun x hx => (gfp_iff m x).mpr hx

/-- The induction hypothesis may retain membership in the least fixed point. -/
theorem lfp_induct_strong (m : Mono F) (h : Sub (F fun x => lfp F x ∧ P x) P) :
    Sub (lfp F) P := by
  have k : Sub (lfp F) (fun x => lfp F x ∧ P x) :=
    lfp_induct fun x hx => ⟨(lfp_iff m x).mpr (m (fun _ hp => hp.1) hx), h hx⟩
  exact fun _ hx => (k hx).2

/-- A coinductive proof may appeal to points already in the greatest fixed point. -/
theorem gfp_coinduct_strong (m : Mono F) (h : Sub P (F fun x => gfp F x ∨ P x)) :
    Sub P (gfp F) := by
  have k : Sub (fun x => gfp F x ∨ P x) (gfp F) :=
    gfp_coinduct fun x hx => hx.elim
      (fun hg => m (fun _ hy => Or.inl hy) ((gfp_iff m x).mp hg)) (fun hp => h hp)
  exact fun _ hx => k (Or.inr hx)

-- Extensionality is isolated from the pointwise interface.
theorem antisymmetric (α : Type u) : (inclusion α).Antisymmetric :=
  fun _ _ h k => funext fun _ => propext ⟨fun hx => h hx,fun hx => k hx⟩

theorem lfp_eq (m : Mono F) : F (lfp F) = lfp F :=
  funext fun x => propext (lfp_iff m x).symm

theorem gfp_eq (m : Mono F) : F (gfp F) = gfp F :=
  funext fun x => propext (gfp_iff m x).symm

end Tsumugi.Order.Pred
