import Tsumugi.Group.Finite
import Tsumugi.Group.Element

/-! When actual search data are available, recover inverse maps and
element orders by finite search, with correctness and independence proofs. -/
namespace Tsumugi
universe u v
variable {α : Type u} {β : Type v}

/-- Repetitions do not matter for preimage search. -/
structure Cover (α : Type u) where
  values : List α
  complete (x : α) : x ∈ values

namespace Cover
variable (c : Cover α)
def map (f : α → β) (h : Function.Surjective f) : Cover β where
  values := c.values.map f
  complete y := by
    obtain ⟨x,rfl⟩ := h y
    exact List.mem_map.mpr ⟨x,c.complete _,rfl⟩

variable [DecidableEq β] (f : α → β) (h : Function.Surjective f)
def sectionOf (c : Cover α) (f : α → β) (h : Function.Surjective f) (y : β) : α :=
  (c.values.find? (fun x => decide (f x = y))).get (by
    obtain ⟨x,e⟩ := h y
    exact List.find?_isSome.mpr ⟨x,c.complete _,decide_eq_true_iff.mpr e⟩)

theorem section_spec (y : β) : f (c.sectionOf f h y) = y :=
  decide_eq_true_iff.mp (List.find?_some (l := c.values) (p := fun x => decide (f x = y))
    (a := c.sectionOf f h y) (Option.some_get _).symm)
end Cover

namespace GroupIso
variable {G : Type u} [Group G] {K : Type v} [Group K] (e : GroupIso G K)

def searchInverse [DecidableEq K] (c : Cover G) : GroupIso K G :=
  e.reverse (c.sectionOf e e.surjective) (c.section_spec e e.surjective)
theorem search_inverse_spec [DecidableEq K] (c : Cover G) (y : K) :
    e (e.searchInverse c y) = y := c.section_spec e e.surjective y
theorem search_independent [DecidableEq K] (c d : Cover G) (y : K) :
    e.searchInverse c y = e.searchInverse d y :=
  e.injective ((e.search_inverse_spec c _).trans (e.search_inverse_spec d _).symm)
end GroupIso

namespace GroupHom
variable {G : Type u} [Group G] {K : Type v} [Group K] (f : GroupHom G K)
/-- Search for a preimage in G, comparing only in K. No equality test
on the quotient, or on G itself, is needed. -/
def firstInverse [DecidableEq K] (c : Cover G) : GroupIso f.range.Elem (f.ker.Factor f.ker_normal) :=
  f.firstIso.searchInverse (c.map (Subgroup.classOf f.ker_normal) (Subgroup.mk_surj _))
theorem first_inverse_spec [DecidableEq K] (c : Cover G) (x : G) :
    f.firstInverse c (f.ontoRange x) = Subgroup.classOf f.ker_normal x :=
  f.firstIso.injective (f.firstIso.search_inverse_spec _ _)
end GroupHom

namespace Group
variable {G : Type u} [Group G] [DecidableEq G] {n : Nat}

/-- Positive exponents 1,…,n are enough. The definition uses the size
alone, without extracting a list of group elements from a proof. -/
def order (g : HasOrder G n) (x : G) : Nat :=
  ((List.range n).map Nat.succ |>.find? (fun i => decide (pow x i = 1))).get (by
    refine List.find?_isSome.mpr ⟨n,List.mem_map.mpr ?_,decide_eq_true_iff.mpr (pow_order g x)⟩
    exact ⟨n.pred,List.mem_range.mpr (Nat.pred_lt (Nat.ne_of_gt g.positive)),
      Nat.succ_pred_eq_of_pos g.positive⟩)

private theorem not_before {l : List Nat} {test : Nat → Bool} {a : Nat} (h : l.find? test = some a)
    (inc : l.Pairwise (· < ·)) : ∀ b, b ∈ l → test b = true → a ≤ b := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    rw [List.find?_cons] at h
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp inc
    intro b hb k
    split at h
    · obtain rfl := Option.some.inj h
      exact (List.mem_cons.mp hb).elim (fun e => Nat.le_of_eq e.symm) (fun t => Nat.le_of_lt (hx b t))
    · next no =>
      exact ih h ht _ ((List.mem_cons.mp hb).resolve_left (fun e => Bool.noConfusion (no.symm.trans (e ▸ k)))) k

private theorem increasing (k : Nat) : (List.range k).Pairwise (· < ·) := by
  induction k with
  | zero => exact .nil
  | succ k ih =>
    rw [List.range_succ]
    refine List.pairwise_append.mpr ⟨ih,by simp,?_⟩
    intro x hx y hy
    rw [List.mem_singleton.mp hy]
    exact List.mem_range.mp hx

theorem order_spec (g : HasOrder G n) (x : G) : HasPeriod x (order g x) := by
  have e : ((List.range n).map Nat.succ).find? (fun i => decide (pow x i = 1)) =
      some (order g x) := (Option.some_get _).symm
  have u := List.mem_of_find?_eq_some e
  obtain ⟨j,hj,t⟩ := List.mem_map.mp u
  refine ⟨t ▸ Nat.succ_pos _,decide_eq_true_iff.mp (List.find?_some (p := fun i => decide (pow x i = 1)) e),?_⟩
  intro i hi k
  rcases Nat.le_total i n with h | h
  · apply not_before e _ i _ (decide_eq_true_iff.mpr k)
    · exact List.pairwise_map.mpr ((increasing n).imp fun e => Nat.succ_lt_succ e)
    · have w := Nat.succ_pred_eq_of_pos hi
      exact List.mem_map.mpr ⟨i.pred,List.mem_range.mpr (Nat.lt_of_succ_le (w.symm ▸ h)),w⟩
  · rw [← t]; exact Nat.le_trans (List.mem_range.mp hj) h
end Group
end Tsumugi
