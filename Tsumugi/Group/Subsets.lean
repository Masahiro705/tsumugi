import Tsumugi.Group.Size
import Tsumugi.Group.Prime

/-! Counting subsets without a Boolean predicate for every subset. -/
namespace Tsumugi
universe u v
variable {α : Type u} {β : Type v} {s : α → Prop} {n k : Nat}

namespace HasSize
theorem image (h : HasSize s n) (f : α → β)
    (test : ∀ x, s x → ∀ y, s y → f x = f y ∨ f x ≠ f y) :
    ∃ m, HasSize (fun z => ∃ x, s x ∧ f x = z) m := by
  induction n generalizing s with
  | zero => exact ⟨0,empty fun _ ⟨x,hx,_⟩ => h.none x hx⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := h.exists_mem (Nat.succ_pos _)
    have r := h.erase hx
    obtain ⟨m,k⟩ := ih r (fun i hi j hj => test i hi.1 j hj.1)
    have split (z : β) : (∃ y, s y ∧ f y = z) ↔
        z = f x ∨ ∃ y, (s y ∧ y ≠ x) ∧ f y = z := by
      constructor
      · rintro ⟨y,hy,rfl⟩
        exact (h.eq_cases hy hx).imp (congrArg f) (fun e => ⟨_,⟨hy,e⟩,rfl⟩)
      · rintro (rfl | ⟨y,hy,rfl⟩)
        · exact ⟨x,hx,rfl⟩
        · exact ⟨y,hy.1,rfl⟩
    rcases r.search (P := fun i => f i = f x) (fun i hi => test i hi.1 x hx) with a | b
    · refine ⟨m,k.congr fun z => ?_⟩
      rw [split]
      exact ⟨Or.inr,fun e => e.elim (fun ez => ez.symm ▸ a) id⟩
    · exact ⟨m+1,(k.insert (x := f x) (fun ⟨y,hy,e⟩ => b y hy e)).congr
        (fun z => (split z).symm)⟩

theorem filter (h : HasSize s n) (t : α → Prop) (sub : ∀ x, t x → s x)
    (test : ∀ x, s x → t x ∨ ¬ t x) : ∃ m, HasSize t m := by
  obtain ⟨m,_,k,_⟩ := h.split test
  exact ⟨m,k.congr fun x => ⟨And.right,fun e => ⟨sub x e,e⟩⟩⟩

/-- Exactly k elements of the ambient family. -/
def Subsets (s : α → Prop) (k : Nat) (t : α → Prop) : Prop :=
  (∀ x, t x → s x) ∧ HasSize t k

private theorem ext {s t : α → Prop} (e : ∀ x, s x ↔ t x) : s = t :=
  funext fun x => propext (e x)

theorem subsets (h : HasSize s n) (k : Nat) : HasSize (Subsets s k) (choose n k) := by
  induction n generalizing s k with
  | zero =>
    cases k with
    | zero =>
      refine (single (fun _ : α => False)).congr fun t => ?_
      exact ⟨fun e => e.symm ▸ And.intro (fun _ k => k.elim) (empty fun _ => id),
        fun a => ext fun x => ⟨a.2.none x,False.elim⟩⟩
    | succ k =>
      refine empty fun t ht => ?_
      obtain ⟨x,hx⟩ := ht.2.exists_mem (Nat.succ_pos _)
      exact h.none x (ht.1 x hx)
  | succ n ih =>
    cases k with
    | zero =>
      refine (single (fun _ : α => False)).congr fun t => ?_
      exact ⟨fun e => e.symm ▸ And.intro (fun _ k => k.elim) (empty fun _ => id),
        fun a => ext fun x => ⟨a.2.none x,False.elim⟩⟩
    | succ k =>
      obtain ⟨x,hx⟩ := h.exists_mem (Nat.succ_pos _)
      let r := fun y => s y ∧ y ≠ x
      have hr : HasSize r n := h.erase hx
      let put := fun (t : α → Prop) y => y = x ∨ t y
      have inj : ∀ t, Subsets r k t → ∀ u, Subsets r k u → put t = put u → t = u := by
        intro t ht u hu e
        apply ext
        intro y
        have a : put t y ↔ put u y := iff_of_eq (congrFun e y)
        exact ⟨fun hy => (a.mp (.inr hy)).resolve_left (ht.1 y hy).2,
          fun hy => (a.mpr (.inr hy)).resolve_left (hu.1 y hy).2⟩
      have d := (ih hr k).map put inj
      rw [choose.eq_3]
      refine ((ih hr (k+1)).union d ?_).congr ?_
      · rintro _ ht ⟨u,_,rfl⟩
        exact (ht.1 x (.inl rfl)).2 rfl
      · intro t
        constructor
        · rintro (ht | ⟨u,hu,rfl⟩)
          · exact ⟨fun y hy => (ht.1 y hy).1,ht.2⟩
          · exact ⟨fun y hy => hy.elim (fun e => e.symm ▸ hx) (fun z => (hu.1 y z).1),
              hu.2.insert (fun z => (hu.1 x z).2 rfl)⟩
        · intro ht
          rcases h.mem_cases ht.2 ht.1 hx with yes | no
          · refine .inr ⟨_,⟨fun y (hy : t y ∧ y ≠ x) => ⟨ht.1 y hy.1,hy.2⟩,ht.2.erase yes⟩,?_⟩
            exact ext fun y => ⟨fun a => a.elim (fun e => e.symm ▸ yes) And.left,
              fun a => (h.eq_cases (ht.1 y a) hx).imp_right (fun e => ⟨a,e⟩)⟩
          · exact .inl ⟨fun y hy => ⟨ht.1 y hy,fun e => no (e ▸ hy)⟩,ht.2⟩
end HasSize

namespace HasOrder
variable {α : Type u} {s : α → Prop}
theorem all (h : HasOrder α n) : HasSize (fun _ : α => True) n := h
theorem casesEq (h : HasOrder α n) (x y : α) : x = y ∨ x ≠ y :=
  h.all.eq_cases (x := x) (y := y) trivial trivial
theorem mem (h : HasOrder α n) (t : HasSize s k) (x : α) : s x ∨ ¬ s x :=
  h.all.mem_cases t (fun _ _ => trivial) (x := x) trivial
theorem subsets (h : HasOrder α n) (k : Nat) : HasSize (fun t : α → Prop => HasSize t k)
    (choose n k) := (h.all.subsets k).congr fun _ => ⟨And.right,fun t => ⟨fun _ _ => trivial,t⟩⟩
end HasOrder
end Tsumugi
