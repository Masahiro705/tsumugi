import Tsumugi.Group.Sylow
import Tsumugi.Group.Search

/-!
# Executable subgroup and Sylow enumeration for small groups

For a fixed order k, generate only length-k sublists, in the order of the
input. Two sublists with the same members are never emitted twice.
The general Sylow proof is independent of this exponential procedure.
-/
namespace Tsumugi
universe u
structure Listing (α : Type u) extends Cover α where
  nodup : values.Nodup

namespace Listing
variable {α : Type u} {k : Nat} {xs ys : List α}

theorem order (c : Listing α) : HasOrder α c.values.length :=
  ⟨_,c.nodup,fun x => ⟨fun _ => trivial,fun _ => c.complete x⟩,rfl⟩

def selections : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _+1 => []
  | x::xs, k+1 => (selections xs k).map (x :: ·) ++ selections xs (k+1)

theorem selected (h : ys ∈ selections xs k) : ys.Sublist xs ∧ ys.length = k := by
  induction xs generalizing k ys with
  | nil =>
    cases k with
    | zero => rw [selections,List.mem_singleton] at h; subst ys; exact ⟨.slnil,rfl⟩
    | succ k => exact (List.not_mem_nil h).elim
  | cons x xs ih =>
    cases k with
    | zero =>
      rw [selections,List.mem_singleton] at h; subst ys; exact ⟨List.nil_sublist _,rfl⟩
    | succ k =>
      rw [selections,List.mem_append,List.mem_map] at h
      rcases h with ⟨zs,hz,rfl⟩ | hy
      · exact ⟨(ih hz).1.cons_cons x,congrArg Nat.succ (ih hz).2⟩
      · exact ⟨(ih hy).1.cons x,(ih hy).2⟩

private def different (l r : List α) : Prop := ¬ ∀ y, y ∈ l ↔ y ∈ r

private theorem distinct (h : xs.Nodup) (k : Nat) :
    (selections xs k).Pairwise different := by
  induction xs generalizing k with
  | nil => cases k <;> simp [selections]
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp h
    cases k with
    | zero => simp [selections]
    | succ k =>
      rw [selections,List.pairwise_append,List.pairwise_map]
      refine ⟨?_,ih hn _,?_⟩
      · have l := ih hn k
        clear ih
        have aux {ls : List (List α)} (d : ls.Pairwise different)
            (avoid : ∀ r, r ∈ ls → x ∉ r) :
            ls.Pairwise (fun a b => different (x::a) (x::b)) := by
          induction ls with
          | nil => exact .nil
          | cons r rs step =>
            obtain ⟨m,t⟩ := List.pairwise_cons.mp d
            have q := fun y (hy : y ∈ rs) => avoid _ (List.mem_cons_of_mem _ hy)
            refine List.pairwise_cons.mpr ⟨?_,step t q⟩
            intro b hb e
            apply m b hb
            intro y
            have w := e y
            rw [List.mem_cons,List.mem_cons] at w
            exact ⟨fun a => (w.mp (.inr a)).resolve_left (fun eq =>
              avoid _ List.mem_cons_self (eq ▸ a)),fun a =>
              (w.mpr (.inr a)).resolve_left (fun eq => q _ hb (eq ▸ a))⟩
        exact aux l fun _ hy e => hx ((selected hy).1.subset e)
      · intro r hr t ht e
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp hr
        exact hx ((selected ht).1.subset ((e x).mp List.mem_cons_self))

theorem exhaustive {s : α → Prop} (h : HasSize s k)
    (complete : ∀ x, s x → x ∈ xs) (test : ∀ x, s x ∨ ¬ s x) :
    ∃ ys, ys ∈ selections xs k ∧ ∀ x, x ∈ ys ↔ s x := by
  induction xs generalizing s k with
  | nil =>
    have z := h.unique (HasSize.empty fun x hx => List.not_mem_nil (complete x hx))
    subst k
    exact ⟨[],List.mem_singleton.mpr rfl,fun x => ⟨fun e => (List.not_mem_nil e).elim,complete x⟩⟩
  | cons x xs ih =>
    cases k with
    | zero =>
      exact ⟨[],List.mem_singleton.mpr rfl,fun y => ⟨fun e => (List.not_mem_nil e).elim,
        fun hy => (h.none y hy).elim⟩⟩
    | succ k =>
      rcases test x with hx | hx
      · have dec (y : α) : (s y ∧ y ≠ x) ∨ ¬ (s y ∧ y ≠ x) := by
          rcases test y with hy | hy
          · exact (h.eq_cases hy hx).elim (fun e => .inr fun w => w.2 e)
              (fun e => .inl ⟨hy,e⟩)
          · exact .inr (fun w => hy w.1)
        obtain ⟨ys,hy,m⟩ := ih (h.erase hx)
          (fun y t => (List.mem_cons.mp (complete y t.1)).resolve_left t.2) dec
        refine ⟨x::ys,List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,hy,rfl⟩)),?_⟩
        intro y
        rw [List.mem_cons,m]
        exact ⟨fun e => e.elim (fun e => e.symm ▸ hx) And.left,
          fun a => (h.eq_cases a hx).imp_right fun e => ⟨a,e⟩⟩
      · obtain ⟨ys,hy,m⟩ := ih h
          (fun y t => (List.mem_cons.mp (complete y t)).resolve_left (fun e => hx (e ▸ t))) test
        exact ⟨ys,List.mem_append.mpr (.inr hy),m⟩

variable {G : Type u} [Group G] [DecidableEq G]

def closed (l : List G) : Bool :=
  decide (1 ∈ l) && l.all (fun x => decide (x⁻¹ ∈ l) && l.all fun y => decide (x*y ∈ l))

theorem closed_iff (l : List G) : closed l = true ↔
    1 ∈ l ∧ ∀ x, x ∈ l → x⁻¹ ∈ l ∧ ∀ y, y ∈ l → x*y ∈ l := by
  simp only [closed,Bool.and_eq_true,decide_eq_true_iff,List.all_eq_true]

def subgroup (l : List G) (h : closed l = true) : Subgroup G where
  carrier x := x ∈ l
  one_mem := ((closed_iff l).mp h).1
  mul_mem hx hy := (((closed_iff l).mp h).2 _ hx).2 _ hy
  inv_mem hx := (((closed_iff l).mp h).2 _ hx).1

def subgroups (c : Listing G) (k : Nat) : List (Subgroup G) :=
  ((selections c.values k).filter closed).pmap subgroup (fun _ h => (List.mem_filter.mp h).2)

theorem nodup_subgroups (c : Listing G) (k : Nat) : (c.subgroups k).Nodup := by
  unfold subgroups List.Nodup
  rw [List.pairwise_pmap]
  apply List.Pairwise.imp _ ((distinct c.nodup k).sublist List.filter_sublist)
  intro l r d hl hr e
  exact d fun y => iff_of_eq (congrArg (fun H : Subgroup G => y ∈ H) e)

theorem mem_subgroups (c : Listing G) {H : Subgroup G} :
    H ∈ c.subgroups k ↔ HasSize H.carrier k := by
  unfold subgroups
  rw [List.mem_pmap]
  constructor
  · rintro ⟨l,h,rfl⟩
    have t := selected (List.mem_filter.mp h).1
    exact ⟨l,t.1.nodup c.nodup,fun _ => Iff.rfl,t.2⟩
  · intro h
    obtain ⟨l,hl,v⟩ := exhaustive h (fun x _ => c.complete x) (c.order.mem h)
    have t : closed l = true := by
      refine (closed_iff l).mpr ⟨(v _).mpr H.one_mem,?_⟩
      exact fun x hx => ⟨(v _).mpr (H.inv_mem ((v _).mp hx)),
        fun y hy => (v _).mpr (H.mul_mem ((v _).mp hx) ((v _).mp hy))⟩
    exact ⟨l,List.mem_filter.mpr ⟨hl,t⟩,Subgroup.ext v⟩

theorem mem_sylow (c : Listing G) {p a m : Nat} (hp : Prime p)
    (e : c.values.length = p^a*m) (t : ¬ p ∣ m) {H : Subgroup G} :
    H ∈ c.subgroups (p^a) ↔ H.IsSylow p := by
  have g : HasOrder G (p^a*m) := e ▸ c.order
  exact c.mem_subgroups.trans ⟨fun k => ⟨hp,a,m,g,k,t⟩,fun h => h.order g t⟩

/-- Supply a checked factorization of the input size. Only the parameters
p and a are needed for the computation. -/
theorem sylow_spec (c : Listing G) {p a m : Nat} (hp : Prime p)
    (e : c.values.length = p^a*m) (t : ¬ p ∣ m) :
    HasSize (fun H : Subgroup G => H.IsSylow p) (c.subgroups (p^a)).length :=
  ⟨_,c.nodup_subgroups _,fun _ => c.mem_sylow hp e t,rfl⟩

/-- Return a certified Sylow subgroup in input order. The existence proof
only discharges the nonempty-list obligation. -/
def sylow (c : Listing G) {p a m : Nat} (hp : Prime p)
    (e : c.values.length = p^a*m) (t : ¬ p ∣ m) :
    {H : Subgroup G // H.IsSylow p} := by
  have ne : c.subgroups (p^a) ≠ [] := by
    obtain ⟨H,h⟩ := Subgroup.sylow_exists hp c.order
    have k := (c.mem_sylow hp e t).mpr h
    intro empty
    rw [empty] at k
    exact List.not_mem_nil k
  exact ⟨_,(c.mem_sylow hp e t).mp (List.head_mem ne)⟩

/-- Changing the enumeration may change the subgroup, but it can only
change it by conjugation. -/
theorem sylow_conjugate (c d : Listing G) {p a m : Nat} (hp : Prime p)
    (e : c.values.length = p^a*m) (t : ¬ p ∣ m) :
    ∃ g, Subgroup.conjugate g (c.sylow hp e t).val =
      (d.sylow hp ((d.order.all.unique c.order.all).trans e) t).val :=
  Subgroup.sylow_conjugate (c.sylow hp e t).property (d.sylow hp _ t).property
end Listing
end Tsumugi
