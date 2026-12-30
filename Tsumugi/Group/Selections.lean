/-!
# Ordered, pruned search over fixed-size sublists

The specification branches on taking or skipping the next element. The
implementation counts the remaining elements once and carries a lazy tail.
The fold theorem proves exact agreement including order and multiplicity.
-/

namespace Tsumugi.Listing
universe u v
variable {α : Type u} {β : Type v} {xs ys : List α} {k : Nat}

/-- Original take-before-skip enumeration, used only as a specification. -/
def selectionSpec : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _+1 => []
  | x::xs, k+1 => (selectionSpec xs k).map (x :: ·) ++ selectionSpec xs (k+1)

/-- Filtering the input preserves the original order of all surviving selections. -/
theorem selectionSpec_filter (p : α → Bool) (xs : List α) (k : Nat) :
    selectionSpec (xs.filter p) k = (selectionSpec xs k).filter (fun ys => ys.all p) := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rw [selectionSpec,selectionSpec]; rfl
    | succ k =>
      rw [selectionSpec.eq_3,List.filter_append,List.filter_map,List.filter_cons]
      cases h : p x with
      | true =>
        rw [ite_eq_left rfl]
        simp only [selectionSpec,ih,Function.comp_def,List.all_cons,h,Bool.true_and]
      | false =>
        have no (zs : List (List α)) : zs.filter (fun _ => false) = [] := by
          induction zs with
          | nil => rfl
          | cons _ _ step => rw [List.filter_cons_of_neg (by decide),step]
        rw [ite_eq_right (by decide : ¬ false = true)]
        simp only [Function.comp_def,List.all_cons,h,
          Bool.false_and,no,List.map_nil,List.nil_append,ih]

private theorem of_spec (h : ys ∈ selectionSpec xs k) : ys.Sublist xs ∧ ys.length = k := by
  induction xs generalizing k ys with
  | nil =>
    cases k with
    | zero => rw [selectionSpec,List.mem_singleton] at h; subst ys; exact ⟨.slnil,rfl⟩
    | succ k => exact (List.not_mem_nil h).elim
  | cons x xs ih =>
    cases k with
    | zero =>
      rw [selectionSpec,List.mem_singleton] at h; subst ys; exact ⟨List.nil_sublist _,rfl⟩
    | succ k =>
      rw [selectionSpec,List.mem_append,List.mem_map] at h
      rcases h with ⟨zs,hz,rfl⟩ | hy
      · exact ⟨(ih hz).1.cons_cons x,congrArg Nat.succ (ih hz).2⟩
      · exact ⟨(ih hy).1.cons x,(ih hy).2⟩

private theorem too_large (h : xs.length < k) : selectionSpec xs k = [] := by
  cases e : selectionSpec xs k with
  | nil => rfl
  | cons y ys =>
    have s := of_spec (show y ∈ selectionSpec xs k from e.symm ▸ List.mem_cons_self)
    exact False.elim (Nat.not_lt_of_ge (s.2 ▸ s.1.length_le) h)

private theorem full (xs : List α) : selectionSpec xs xs.length = [xs] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,selectionSpec,ih,too_large (Nat.lt_succ_self xs.length)]
    rfl

namespace Search

/-- `prepend` puts earlier elements back in input order. The skip branch
is suspended, so a consumer looking for just one answer can stop at once. -/
private def visitAux (required : α → Bool) (emit : List α → (Unit → β) → β) :
    List α → Nat → Nat → (List α → List α) → (Unit → β) → β
  | _, _, 0, prepend, next => emit (prepend []) next
  | [], _, _+1, _, next => next ()
  | x::xs, n, k+1, prepend, next =>
    if n < k+1 then next ()
    else if n = k+1 then emit (prepend (x::xs)) next
    else visitAux required emit xs (n-1) k (fun ys => prepend (x::ys)) (fun _ =>
      if required x then next () else visitAux required emit xs (n-1) (k+1) prepend next)

private theorem bypass {zs : List (List α)} {f : List α → β → β} {z : β}
    (h : ∀ l, l ∈ zs → ∀ r, f l r = r) : zs.foldr f z = z := by
  induction zs with
  | nil => rfl
  | cons l ls ih =>
    rw [List.foldr_cons,h _ List.mem_cons_self]
    exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

/-- A mandatory element may be skipped only on a branch whose outputs
would all be rejected. The non-deduplicated case permits no such pruning. -/
private theorem visitAux_eq (required : α → Bool) (emit : List α → (Unit → β) → β)
    (xs : List α) (k : Nat) (prepend : List α → List α) (next : Unit → β)
    (unique : xs.Nodup ∨ ∀ x, required x = false)
    (reject : ∀ x, x ∈ xs → required x = true → ∀ ys : List α,
      x ∉ ys → ∀ r, emit (prepend ys) r = r ()) :
    visitAux required emit xs xs.length k prepend next =
      (selectionSpec xs k).foldr (fun l r => emit (prepend l) (fun _ => r)) (next ()) := by
  induction xs generalizing k prepend next with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [visitAux]
      split
      · next h => rw [too_large h]; rfl
      split
      · next h => rw [← h,full]; rfl
      have tail : xs.Nodup ∨ ∀ x, required x = false :=
        unique.imp_left fun h => (List.nodup_cons.mp h).2
      have absent (y : α) (hy : required y = true) : x ∉ xs := by
        rcases unique with h | h
        · exact (List.nodup_cons.mp h).1
        · exact False.elim (Bool.noConfusion ((h y).symm.trans hy))
      rw [List.length_cons,Nat.succ_sub_one,selectionSpec,List.foldr_append,List.foldr_map]
      rw [ih k _ _ tail (by
        intro y hy r ys no
        apply reject y (List.mem_cons_of_mem _ hy) r
        intro h
        exact (List.mem_cons.mp h).elim (fun e => absent y r (e ▸ hy)) no)]
      apply congrArg (fun z => (selectionSpec xs k).foldr
        (fun l r => emit (prepend (x::l)) (fun _ => r)) z)
      split
      · next h =>
        symm
        apply bypass
        intro l hl r
        exact reject x List.mem_cons_self h l
          (fun a => absent x h ((of_spec hl).1.subset a)) (fun _ => r)
      · exact ih (k+1) prepend next tail (fun y hy => reject y (List.mem_cons_of_mem _ hy))

/-- Fold selected sublists in input order. The final argument of `emit`
is a continuation, which need not be evaluated if a result is available.
A required value suppresses its skip branch. The caller must still test
completed selections, since a selection may fill up before that value. -/
def visit (required : α → Bool) (emit : List α → (Unit → β) → β)
    (xs : List α) (k : Nat) (z : β) : β :=
  visitAux required emit xs xs.length k id (fun _ => z)

theorem visit_eq (required : α → Bool) (emit : List α → (Unit → β) → β)
    (xs : List α) (k : Nat) (z : β) (unique : xs.Nodup ∨ ∀ x, required x = false)
    (reject : ∀ x, x ∈ xs → required x = true → ∀ ys : List α,
      x ∉ ys → ∀ r, emit ys r = r ()) :
    visit required emit xs k z =
      (selectionSpec xs k).foldr (fun l r => emit l (fun _ => r)) z :=
  visitAux_eq required emit xs k id (fun _ => z) unique reject

end Search

/-- Enumerate the k-element sublists, in input order. -/
def selections : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _+1 => []
  | x::xs, k+1 =>
    Search.visit (fun _ => false) (fun l rest => l :: rest ()) (x::xs) (k+1) []

theorem selections_zero (xs : List α) : selections xs 0 = [[]] := rfl

theorem selections_nil (k : Nat) : selections ([] : List α) (k+1) = [] := rfl

theorem selections_eq_spec (xs : List α) (k : Nat) :
    selections xs k = selectionSpec xs k := by
  cases k with
  | zero => rw [selections_zero,selectionSpec]
  | succ k =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [selections,Search.visit_eq _ _ _ _ _ (.inr (fun _ => rfl)) (by intro _ _ h; cases h)]
      exact List.foldr_cons_nil

theorem selections_of_lt (h : xs.length < k) : selections xs k = [] :=
  (selections_eq_spec xs k).trans (too_large h)

theorem selections_length (xs : List α) : selections xs xs.length = [xs] :=
  (selections_eq_spec xs _).trans (full xs)

theorem selections_cons (x : α) (xs : List α) (k : Nat) :
    selections (x::xs) (k+1) = (selections xs k).map (x :: ·) ++ selections xs (k+1) := by
  rw [selections_eq_spec,selectionSpec,selections_eq_spec,selections_eq_spec]

theorem selected (h : ys ∈ selections xs k) : ys.Sublist xs ∧ ys.length = k :=
  of_spec ((selections_eq_spec xs k) ▸ h)

end Tsumugi.Listing
