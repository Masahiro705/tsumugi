import Tsumugi.Group.Selections
import Tsumugi.Group.Sylow
import Tsumugi.Group.Search

/-!
# Executable subgroup and Sylow enumeration for small groups

For a fixed order k, generate only length-k sublists, in the order of the
input. Two sublists with the same members are never emitted twice.
The general Sylow proof is independent of this exponential procedure.
-/
namespace Tsumugi
universe u v
structure Listing (α : Type u) extends Cover α where
  nodup : values.Nodup

namespace Listing
variable {α : Type u} {k : Nat} {xs ys : List α}

theorem order (c : Listing α) : HasOrder α c.values.length :=
  ⟨_,c.nodup,fun x => ⟨fun _ => trivial,fun _ => c.complete x⟩,rfl⟩

private def different (l r : List α) : Prop := ¬ ∀ y, y ∈ l ↔ y ∈ r

private theorem distinct (h : xs.Nodup) (k : Nat) :
    (selections xs k).Pairwise different := by
  induction xs generalizing k with
  | nil => cases k <;> simp [selections_eq_spec,selectionSpec]
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp h
    cases k with
    | zero => simp [selections_eq_spec,selectionSpec]
    | succ k =>
      rw [selections_cons,List.pairwise_append,List.pairwise_map]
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
      rw [selections_cons]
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

variable {G : Type u} [Group G]

/-- The fuel argument bounds recursion structurally. The exponent is
halved at every recursive step and its half-power is shared. -/
private def squarePowAux (x : G) : Nat → Nat → G
  | 0, _ => 1
  | _+1, 0 => 1
  | _+1, 1 => x
  | fuel+1, n+2 =>
    let y := squarePowAux x fuel ((n+2)/2)
    if (n+2)%2 = 0 then y*y else y*y*x

private theorem squarePowAux_eq (x : G) (fuel n : Nat) (bound : n ≤ fuel) :
    squarePowAux x fuel n = Group.pow x n := by
  induction fuel generalizing n with
  | zero => rw [Nat.eq_zero_of_le_zero bound]; rfl
  | succ f ih =>
    match n with
    | 0 => rfl
    | 1 => exact (Group.pow_one x).symm
    | n+2 =>
      have split := Nat.div_add_mod (n+2) 2
      rw [Nat.two_mul] at split
      -- Derive strict decrease from the same quotient/remainder equation.
      -- Nat.div_lt_self depends on Classical.choice in Lean 4.37.1.
      have small : (n+2)/2 < n+2 := by
        have le : (n+2)/2 + (n+2)/2 ≤ n+2 := Nat.le.intro split
        cases h : (n+2)/2 with
        | zero => exact Nat.succ_pos _
        | succ d =>
          rw [h] at le
          exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos d)) le
      have less : (n+2)/2 ≤ f := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le small bound)
      rw [squarePowAux,ih _ less]
      -- Expose the product for rewriting even when the equation
      -- compiler retains the shared half-power as a local binding.
      change (if (n+2)%2 = 0 then
        Group.pow x ((n+2)/2) * Group.pow x ((n+2)/2)
      else
        Group.pow x ((n+2)/2) * Group.pow x ((n+2)/2) * x) = _
      rw [← Group.pow_add]
      rcases Nat.mod_two_eq_zero_or_one (n+2) with e | e
      · rw [e,Nat.add_zero] at split
        rw [e,ite_eq_left rfl,split]
      · rw [e] at split
        rw [e,ite_eq_right (by decide : ¬ 1 = 0),← Group.pow.eq_2]
        exact congrArg (Group.pow x) split

/-- Exponentiation by squaring for the subgroup search. -/
def squarePow (x : G) (n : Nat) : G := squarePowAux x n n

theorem squarePow_eq (x : G) (n : Nat) : squarePow x n = Group.pow x n :=
  squarePowAux_eq x n n (Nat.le_refl _)

variable [DecidableEq G]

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

private def eligible (ls : List (List G)) : List (Subgroup G) :=
  (ls.filter closed).pmap subgroup (fun _ h => (List.mem_filter.mp h).2)

/-- The original exhaustive enumeration of the closed candidates.
Kept as a specification so both consumers can share the same proof. -/
def subgroupSpec (c : Listing G) (k : Nat) : List (Subgroup G) :=
  eligible (selectionSpec c.values k)

private theorem spec_mem (c : Listing G) {H : Subgroup G} :
    H ∈ c.subgroupSpec k ↔ HasSize H.carrier k := by
  unfold subgroupSpec eligible
  rw [← selections_eq_spec,List.mem_pmap]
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

theorem subgroupSpec_full (c : Listing G) :
    c.subgroupSpec c.values.length = [Subgroup.top G] := by
  have hc : closed c.values = true := (closed_iff _).mpr
    ⟨c.complete 1, fun _ _ => ⟨c.complete _,fun _ _ => c.complete _⟩⟩
  have ht : subgroup c.values hc = Subgroup.top G :=
    Subgroup.ext fun x => ⟨fun _ => trivial,fun _ => c.complete x⟩
  unfold subgroupSpec
  rw [← selections_eq_spec,selections_length]
  unfold eligible
  simp only [List.filter_cons_of_pos hc,List.filter_nil,List.pmap_cons,List.pmap_nil,ht]

theorem subgroupSpec_of_not_dvd (c : Listing G) (h : ¬ k ∣ c.values.length) :
    c.subgroupSpec k = [] := by
  cases e : c.subgroupSpec k with
  | nil => rfl
  | cons H l =>
    have hs := (spec_mem c).mp (show H ∈ c.subgroupSpec k from e.symm ▸ List.mem_cons_self)
    obtain ⟨i,_,hi⟩ := Subgroup.lagrange c.order hs
    exact False.elim (h ⟨i,hi.trans (Nat.mul_comm _ _)⟩)

/-- Every element of an order-k subgroup satisfies x^k = 1. -/
private def candidates (c : Listing G) (k : Nat) : List G :=
  c.values.filter (fun x => decide (squarePow x k = 1))

private theorem eligible_candidates (c : Listing G) (k : Nat) :
    eligible (selectionSpec (candidates c k) k) = c.subgroupSpec k := by
  unfold candidates subgroupSpec eligible
  rw [selectionSpec_filter]
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro ys hy
  cases e : closed ys with
  | false => rfl
  | true =>
    rw [Bool.true_and,List.all_eq_true]
    intro x hx
    have h := selected (show ys ∈ selections c.values k by rw [selections_eq_spec]; exact hy)
    have size : HasSize (subgroup ys e).carrier k :=
      ⟨ys,h.1.nodup c.nodup,fun _ => Iff.rfl,h.2⟩
    obtain ⟨d,hd⟩ := Group.period_in size (x := x) hx
    exact decide_eq_true ((squarePow_eq x k).trans ((hd.iff_dvd k).mpr (hd.dvd_order size hx)))

variable {β : Type v}

private def checkCandidate (step : Subgroup G → (Unit → β) → β)
    (l : List G) (next : Unit → β) : β :=
  if h : closed l = true then step (subgroup l h) next else next ()

private theorem fold_checked (step : Subgroup G → (Unit → β) → β)
    (z : β) (ls : List (List G)) :
    ls.foldr (fun l r => checkCandidate step l (fun _ => r)) z =
      (eligible ls).foldr (fun H r => step H (fun _ => r)) z := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.foldr_cons,ih]
    unfold checkCandidate
    split
    · next h =>
      unfold eligible
      simp only [List.filter_cons_of_pos h,List.pmap_cons,List.foldr_cons]
    · next h =>
      unfold eligible
      simp only [List.filter_cons_of_neg h]

/-- Traverse only candidates that can be subgroups. Lagrange rejects
impossible sizes, the full group needs no closure test and the identity
is mandatory wherever it occurs in the listing. Filter by the power
test once per input element before starting the combinatorial search. -/
private def visitSubgroups (c : Listing G) (k : Nat)
    (step : Subgroup G → (Unit → β) → β) (z : β) : β :=
  if k = c.values.length then step (Subgroup.top G) (fun _ => z)
  else if k ∣ c.values.length then
    Search.visit (fun x => decide (x = 1)) (checkCandidate step)
      (candidates c k) k z
  else z

private theorem visitSubgroups_eq (c : Listing G) (k : Nat)
    (step : Subgroup G → (Unit → β) → β) (z : β) :
    visitSubgroups c k step z =
      (c.subgroupSpec k).foldr (fun H r => step H (fun _ => r)) z := by
  unfold visitSubgroups
  split
  · next h => rw [h,subgroupSpec_full]; rfl
  split
  · rw [Search.visit_eq _ _ (c.candidates k) _ _ (.inl (List.filter_sublist.nodup c.nodup)) (by
      intro x _ hx ys hy next
      obtain rfl := decide_eq_true_iff.mp hx
      unfold checkCandidate
      split
      · next he => exact False.elim (hy ((closed_iff ys).mp he).1)
      · rfl)]
    rw [fold_checked,eligible_candidates]
  · next h => rw [subgroupSpec_of_not_dvd c h]; rfl

def subgroups (c : Listing G) (k : Nat) : List (Subgroup G) :=
  visitSubgroups c k (fun H next => H :: next ()) []

/-- The new traversal preserves the entire output list, including its order. -/
theorem subgroups_eq_spec (c : Listing G) (k : Nat) : c.subgroups k = c.subgroupSpec k := by
  unfold subgroups
  rw [visitSubgroups_eq]
  exact List.foldr_cons_nil

theorem subgroups_full (c : Listing G) :
    c.subgroups c.values.length = [Subgroup.top G] :=
  (c.subgroups_eq_spec _).trans c.subgroupSpec_full

theorem subgroups_of_not_dvd (c : Listing G) (h : ¬ k ∣ c.values.length) :
    c.subgroups k = [] :=
  (c.subgroups_eq_spec k).trans (c.subgroupSpec_of_not_dvd h)

theorem nodup_subgroups (c : Listing G) (k : Nat) : (c.subgroups k).Nodup := by
  rw [subgroups_eq_spec]
  unfold subgroupSpec eligible List.Nodup
  rw [← selections_eq_spec,List.pairwise_pmap]
  apply List.Pairwise.imp _ ((distinct c.nodup k).sublist List.filter_sublist)
  intro l r d hl hr e
  exact d fun y => iff_of_eq (congrArg (fun H : Subgroup G => y ∈ H) e)

theorem mem_subgroups (c : Listing G) {H : Subgroup G} :
    H ∈ c.subgroups k ↔ HasSize H.carrier k := by
  rw [subgroups_eq_spec]
  exact spec_mem c

/-- Stop at the first subgroup, without allocating the remaining candidates. -/
def firstSubgroup? (c : Listing G) (k : Nat) : Option (Subgroup G) :=
  visitSubgroups c k (fun H _ => some H) none

theorem firstSubgroup?_eq (c : Listing G) (k : Nat) :
    c.firstSubgroup? k = (c.subgroups k).head? := by
  unfold firstSubgroup?
  rw [visitSubgroups_eq,subgroups_eq_spec]
  cases c.subgroupSpec k <;> rfl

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
  have result := (c.firstSubgroup?_eq (p^a)).trans (List.head?_eq_some_head ne)
  have ok : (c.firstSubgroup? (p^a)).isSome := by rw [result]; rfl
  refine ⟨(c.firstSubgroup? (p^a)).get ok, (c.mem_sylow hp e t).mp ?_⟩
  apply List.mem_of_mem_head?
  rw [← firstSubgroup?_eq]
  exact (Option.some_get ok).symm

/-- Even when more than one Sylow subgroup exists, search returns
exactly the one selected by the previous exhaustive implementation. -/
theorem sylow_eq_head? (c : Listing G) {p a m : Nat} (hp : Prime p)
    (e : c.values.length = p^a*m) (t : ¬ p ∣ m) :
    some (c.sylow hp e t).val = (c.subgroupSpec (p^a)).head? := by
  rw [← subgroups_eq_spec,← firstSubgroup?_eq]
  unfold sylow
  exact Option.some_get _

/-- Changing the enumeration may change the subgroup, but it can only
change it by conjugation. -/
theorem sylow_conjugate (c d : Listing G) {p a m : Nat} (hp : Prime p)
    (e : c.values.length = p^a*m) (t : ¬ p ∣ m) :
    ∃ g, Subgroup.conjugate g (c.sylow hp e t).val =
      (d.sylow hp ((d.order.all.unique c.order.all).trans e) t).val :=
  Subgroup.sylow_conjugate (c.sylow hp e t).property (d.sylow hp _ t).property
end Listing
end Tsumugi
