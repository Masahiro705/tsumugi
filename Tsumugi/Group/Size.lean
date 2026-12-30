/-!
# Finite cardinality in Prop

A duplicate-free enumeration is enough for finite reasoning. We derive the
disjunctions used to partition a finite family, without making global
decisions on the ambient type or choosing a preferred enumeration.
-/
namespace Tsumugi
universe u v
def HasSize {α : Type u} (s : α → Prop) (n : Nat) : Prop :=
  ∃ xs : List α, xs.Nodup ∧ (∀ x, x ∈ xs ↔ s x) ∧ xs.length = n

def HasOrder (α : Type u) (n : Nat) := HasSize (fun _ : α => True) n
namespace HasSize
variable {α : Type u} {β : Type v} {s t : α → Prop} {a b n m : Nat}

theorem congr (h : HasSize s n) (e : ∀ x, s x ↔ t x) : HasSize t n := by
  obtain ⟨l,hl,k,rfl⟩ := h
  exact ⟨l,hl,fun x => (k x).trans (e x),rfl⟩
theorem empty (h : ∀ x, ¬ s x) : HasSize s 0 :=
  ⟨[],List.nodup_nil,fun x => ⟨fun k => False.elim (List.not_mem_nil k),
    fun k => (h x k).elim⟩,rfl⟩
theorem single (x : α) : HasSize (fun y => y = x) 1 :=
  ⟨[x],by simp,fun y => List.mem_singleton,rfl⟩
theorem none (h : HasSize s 0) (x : α) : ¬ s x := by
  obtain ⟨l,_,hl,e⟩ := h
  obtain rfl := List.length_eq_zero_iff.mp e
  exact fun k => List.not_mem_nil ((hl x).mpr k)
theorem pos (h : HasSize s n) {x : α} (hx : s x) : 0 < n :=
  Nat.pos_of_ne_zero (fun e => (show HasSize s 0 from e ▸ h).none x hx)
theorem exists_mem (h : HasSize s n) (hn : 0 < n) : ∃ x, s x := by
  obtain ⟨l,_,hl,rfl⟩ := h
  cases l with
  | nil => exact (Nat.lt_irrefl 0 hn).elim
  | cons x l => exact ⟨x,(hl x).mp List.mem_cons_self⟩

private theorem peelList {l : List α} (hl : l.Nodup) {x : α} (hx : x ∈ l) :
    ∃ t : List α, l.Perm (x::t) ∧ x ∉ t ∧ t.Nodup := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp hx
  exact ⟨_,List.perm_middle,List.nodup_cons.mp (hl.perm List.perm_middle)⟩

theorem eq_cases (h : HasSize s n) {x y : α} (hx : s x) (hy : s y) : x = y ∨ x ≠ y := by
  obtain ⟨l,hl,k,_⟩ := h
  obtain ⟨t,ht,hn,_⟩ := peelList hl ((k y).mpr hy)
  exact (List.mem_cons.mp (ht.mem_iff.mp ((k x).mpr hx))).imp_right
    (fun hx e => hn (e ▸ hx))

theorem erase (h : HasSize s (n+1)) {x : α} (hx : s x) :
    HasSize (fun y => s y ∧ y ≠ x) n := by
  obtain ⟨l,hl,k,e⟩ := h
  obtain ⟨t,ht,hn,hd⟩ := peelList hl ((k x).mpr hx)
  refine ⟨t,hd,?_,Nat.succ.inj (ht.length_eq.symm.trans e)⟩
  intro y
  change y ∈ t ↔ s y ∧ y ≠ x
  rw [← k,ht.mem_iff,List.mem_cons]
  exact ⟨fun a => ⟨.inr a,fun b => hn (b ▸ a)⟩,fun a => a.1.resolve_left a.2⟩

theorem insert (h : HasSize s n) {x : α} (hx : ¬ s x) :
    HasSize (fun y => y = x ∨ s y) (n+1) := by
  obtain ⟨l,hl,k,rfl⟩ := h
  exact ⟨x::l,List.nodup_cons.mpr ⟨fun a => hx ((k x).mp a),hl⟩,
    fun y => List.mem_cons.trans (or_congr Iff.rfl (k y)),rfl⟩

theorem union (h : HasSize s n) (k : HasSize t m) (d : ∀ x, s x → t x → False) :
    HasSize (fun x => s x ∨ t x) (n+m) := by
  obtain ⟨l,hl,u,rfl⟩ := h
  obtain ⟨r,hr,v,rfl⟩ := k
  refine ⟨l++r,List.nodup_append.mpr ⟨hl,hr,?_⟩,
    fun x => List.mem_append.trans (or_congr (u x) (v x)),List.length_append⟩
  rintro x hx _ hy rfl
  exact d x ((u x).mp hx) ((v x).mp hy)

theorem le (h : HasSize s n) (k : HasSize t m) (sub : ∀ x, s x → t x) : n ≤ m := by
  induction n generalizing s t m with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨x,hx⟩ := h.exists_mem (Nat.succ_pos _)
    cases m with
    | zero => exact (k.none x (sub x hx)).elim
    | succ m =>
      exact Nat.succ_le_succ (ih (h.erase hx) (k.erase (sub x hx)) fun y hy => ⟨sub y hy.1,hy.2⟩)
theorem unique (h : HasSize s n) (k : HasSize s m) : n = m :=
  Nat.le_antisymm (h.le k (fun _ => id)) (k.le h (fun _ => id))

theorem of_subset (h : HasSize s n) (k : HasSize t n) (sub : ∀ x, s x → t x)
    {x : α} (hx : t x) : s x := by
  induction n generalizing s t with
  | zero => exact (k.none _ hx).elim
  | succ n ih =>
    obtain ⟨y,hy⟩ := h.exists_mem (Nat.succ_pos _)
    rcases k.eq_cases hx (sub y hy) with e | e
    · exact e.symm ▸ hy
    · exact (ih (h.erase hy) (k.erase (sub y hy))
        (fun z hz => ⟨sub z hz.1,hz.2⟩) ⟨hx,e⟩).1

theorem map (h : HasSize s n) (f : α → β)
    (inj : ∀ x, s x → ∀ y, s y → f x = f y → x = y) :
    HasSize (fun z => ∃ x, s x ∧ f x = z) n := by
  induction n generalizing s with
  | zero => exact empty fun _ ⟨x,hx,_⟩ => h.none x hx
  | succ n ih =>
    obtain ⟨x,hx⟩ := h.exists_mem (Nat.succ_pos _)
    have k := ih (h.erase hx) (fun a ha b hb => inj a ha.1 b hb.1)
    refine (k.insert (x := f x) ?_).congr ?_
    · rintro ⟨y,hy,e⟩
      exact hy.2 (inj y hy.1 x hx e)
    · intro z
      constructor
      · rintro (rfl | ⟨y,hy,rfl⟩)
        · exact ⟨x,hx,rfl⟩
        · exact ⟨y,hy.1,rfl⟩
      · rintro ⟨y,hy,rfl⟩
        exact (h.eq_cases hy hx).imp (congrArg f) (fun e => ⟨_,⟨hy,e⟩,rfl⟩)

theorem search (h : HasSize s n) {P : α → Prop}
    (test : ∀ x, s x → P x ∨ ¬ P x) :
    (∃ x, s x ∧ P x) ∨ ∀ x, s x → ¬ P x := by
  induction n generalizing s with
  | zero => exact .inr fun x hx => (h.none x hx).elim
  | succ n ih =>
    obtain ⟨x,hx⟩ := h.exists_mem (Nat.succ_pos _)
    rcases test x hx with k | k
    · exact .inl ⟨x,hx,k⟩
    rcases ih (h.erase hx) (fun y hy => test y hy.1) with ⟨y,hy,t⟩ | all
    · exact .inl ⟨y,hy.1,t⟩
    · exact .inr fun y hy => (h.eq_cases hy hx).elim (fun e => e.symm ▸ k)
        (fun e => all y ⟨hy,e⟩)

theorem mem_cases (h : HasSize s n) (k : HasSize t m) (sub : ∀ x, t x → s x)
    {x : α} (hx : s x) : t x ∨ ¬ t x := by
  rcases k.search (P := (· = x)) (fun _ hy => h.eq_cases (sub _ hy) hx) with ⟨y,hy,rfl⟩ | a
  · exact .inl hy
  · exact .inr fun b => a _ b rfl

theorem split (h : HasSize s n) {P : α → Prop} (test : ∀ x, s x → P x ∨ ¬ P x) :
    ∃ a b, HasSize (fun x => s x ∧ P x) a ∧ HasSize (fun x => s x ∧ ¬ P x) b ∧ n = a+b := by
  induction n generalizing s with
  | zero => exact ⟨0,0,empty fun x hx => h.none x hx.1,empty fun x hx => h.none x hx.1,rfl⟩
  | succ n ih =>
    obtain ⟨x,hx⟩ := h.exists_mem (Nat.succ_pos _)
    obtain ⟨a,b,u,v,e⟩ := ih (h.erase hx) (fun y hy => test y hy.1)
    rcases test x hx with k | k
    · refine ⟨a+1,b,(u.insert (x := x) (fun t => t.1.2 rfl)).congr ?_,v.congr ?_,by rw [e,Nat.succ_add]⟩
      · intro y
        exact ⟨fun t => t.elim (fun eq => eq.symm ▸ And.intro hx k) (fun l => ⟨l.1.1,l.2⟩),
          fun l => (h.eq_cases l.1 hx).imp_right (fun q => ⟨⟨l.1,q⟩,l.2⟩)⟩
      · exact fun y => ⟨fun t => ⟨t.1.1,t.2⟩,fun l =>
          ⟨⟨l.1,fun eq => l.2 (eq.symm ▸ k)⟩,l.2⟩⟩
    · refine ⟨a,b+1,u.congr ?_,(v.insert (x := x) (fun t => t.1.2 rfl)).congr ?_,by rw [e,Nat.add_assoc]⟩
      · exact fun y => ⟨fun t => ⟨t.1.1,t.2⟩,fun l =>
          ⟨⟨l.1,fun eq => k (eq ▸ l.2)⟩,l.2⟩⟩
      · intro y
        exact ⟨fun t => t.elim (fun eq => eq.symm ▸ And.intro hx k) (fun l => ⟨l.1.1,l.2⟩),
          fun l => (h.eq_cases l.1 hx).imp_right (fun q => ⟨⟨l.1,q⟩,l.2⟩)⟩

theorem fibers {r : β → Prop} (h : HasSize r b) (f : α → β) (maps : ∀ x, s x → r (f x))
    (k : ∀ y, r y → HasSize (fun x => s x ∧ f x = y) a) : HasSize s (b*a) := by
  induction b generalizing r s with
  | zero => rw [Nat.zero_mul]; exact empty fun x hx => h.none _ (maps x hx)
  | succ b ih =>
    obtain ⟨y,hy⟩ := h.exists_mem (Nat.succ_pos _)
    have d := ih (s := fun x => s x ∧ f x ≠ y) (h.erase hy)
      (fun x hx => ⟨maps x hx.1,hx.2⟩)
      (fun z hz => (k z hz.1).congr fun _ =>
        ⟨fun w => ⟨⟨w.1,fun e => hz.2 (w.2.symm.trans e)⟩,w.2⟩,fun w => ⟨w.1.1,w.2⟩⟩)
    rw [Nat.succ_mul]
    exact (d.union (k y hy) (fun _ l m => l.2 m.2)).congr fun x =>
      ⟨fun l => l.elim And.left And.left,fun l => (h.eq_cases (maps x l) hy).elim
        (fun e => .inr ⟨l,e⟩) (fun e => .inl ⟨l,e⟩)⟩

end HasSize
end Tsumugi
