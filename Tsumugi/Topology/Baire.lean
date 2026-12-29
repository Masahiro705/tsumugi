import Tsumugi.Topology.Baire.Basic
import Tsumugi.Data.Nat.Search

/-!
# The precise choice strength of closure by sequences in Baire space

For a relation `R` with inhabited rows, encode a finite list of witnesses
as a point starting with m zeros and a 1. After this delimiter, interleave
the m rows. The zero point is in the closure of the codes, by finite induction.

Given any sequence of codes converging to zero, search for a code starting
with i+1 zeros. Read its delimiter and extract row i. Both searches are over
decidable predicates, so this direction needs no new choice principle or EM.
-/

namespace Tsumugi.Baire

private def origin : Baire := fun _ => 0

/-- With no rows, pad the tail with zeros. Only a successor can be a divisor. -/
private def interleave : Nat → (Nat → Baire) → Nat → Nat
  | 0, _, _ => 0
  | n+1, f, k => f (k % (n+1)) (k / (n+1))

private def pack (m : Nat) (f : Nat → Baire) (j : Nat) : Nat :=
  if j < m then 0 else if j = m then 1
  else interleave m f (j - (m+1))

-- These equations also test independence of the empty code from every row.
example (f : Nat → Baire) : pack 0 f 0 = 1 := rfl
example (f : Nat → Baire) (j : Nat) : pack 0 f (j+1) = 0 := rfl
example (f : Nat → Baire) : pack 2 f 6 = f 1 1 := rfl

private def readRow (y : Baire) (m i : Nat) : Baire :=
  fun k => y (m+1 + (i + m*k))

private theorem read_pack (f : Nat → Baire) {i m : Nat} (hi : i < m) :
    readRow (pack m f) m i = f i := by
  funext k
  have pos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hi
  have lt : m < m+1 + (i + m*k) := Nat.le_add_right _ _
  unfold readRow pack
  rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_of_lt lt)),
    ite_eq_right (Nat.ne_of_lt lt).symm, Nat.add_sub_cancel_left]
  cases m with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n =>
    rw [interleave, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi,
      Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt hi, Nat.zero_add]

/-- A delimiter can be located without inspecting the relation R. -/
private def Marker (y : Baire) (m : Nat) : Prop := Agree y origin m ∧ y m = 1

private instance (y : Baire) (m : Nat) : Decidable (Marker y m) := by
  unfold Marker
  infer_instance

private theorem marker_pack (m : Nat) (f : Nat → Baire) : Marker (pack m f) m :=
  ⟨fun _ hi => ite_eq_left hi,
    by unfold pack; rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]⟩

private theorem Marker.bound {y : Baire} {m n : Nat} (h : Marker y m)
    (agree : Agree y origin n) : n ≤ m :=
  Nat.le_of_not_lt fun lt => Nat.zero_ne_one ((agree m lt).symm.trans h.2)

/-- Only finitely many witnesses are encoded at once. -/
private def Codes (R : Nat → Baire → Prop) (y : Baire) : Prop :=
  ∃ m, Marker y m ∧ ∀ i, i < m → R i (readRow y m i)

private theorem origin_inClosure {R : Nat → Baire → Prop} (h : ∀ n, ∃ y, R n y) :
    InClosure (Codes R) origin := by
  have finite (m : Nat) : ∃ f : Nat → Baire, ∀ i, i < m → R i (f i) := by
    induction m with
    | zero => exact ⟨fun _ => origin, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
    | succ m ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨y, hy⟩ := h m
      refine ⟨fun i => if i = m then y else f i, fun i hi => ?_⟩
      change R i (if i = m then y else f i)
      cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
      | inl lt => rw [ite_eq_right (Nat.ne_of_lt lt)]; exact hf i lt
      | inr eq => subst i; rw [ite_eq_left rfl]; exact hy
  intro m
  obtain ⟨f, hf⟩ := finite m
  refine ⟨pack m f, ⟨m, marker_pack m f, fun i hi => ?_⟩, (marker_pack m f).1⟩
  rw [read_pack f hi]
  exact hf i hi

/-- Extract one row from a sufficiently close code. The proof of membership
is used only to justify termination of the search and correctness of the row. -/
private noncomputable def extractRow {R : Nat → Baire → Prop} {y : Baire}
    (hy : Codes R y) {i : Nat} (hi : Agree y origin (i+1)) : {z // R i z} := by
  let m := searchNat (Marker y) (hy.elim fun k hk => ⟨k, hk.1⟩)
  refine ⟨readRow y m.val i, ?_⟩
  obtain ⟨k, hk, valid⟩ := hy
  have eq : m.val = k := Nat.le_antisymm (hk.bound m.property.1) (m.property.bound hk.1)
  rw [eq]
  exact valid i (hk.bound hi)

/-- Closure by sequences at the zero point alone already suffices. -/
theorem countableChoiceOfClosureAtZero
    (atZero : ∀ S, InClosure S (fun _ => 0) → InSequentialClosure S (fun _ => 0)) :
    CountableChoiceBaire := by
  intro R h
  obtain ⟨f, hf, lim⟩ := atZero _ (origin_inClosure h)
  have hit (i : Nat) : ∃ k, Agree (f k) origin (i+1) := by
    obtain ⟨k, good⟩ := lim (i+1)
    exact ⟨k, good k (Nat.le_refl _)⟩
  let code (i : Nat) := searchNat (fun k => Agree (f k) origin (i+1)) (hit i)
  let row (i : Nat) := extractRow (hf (code i).val) (code i).property
  exact ⟨fun i => (row i).val, fun i => (row i).property⟩

theorem closureBySequences_iff : ClosureBySequences ↔ CountableChoiceBaire :=
  ⟨fun h => countableChoiceOfClosureAtZero (fun S => h S _), closureBySequences⟩

end Tsumugi.Baire
