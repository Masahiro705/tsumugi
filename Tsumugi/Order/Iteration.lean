import Tsumugi.Order.Predicate

/-!
# When do finite stages exhaust a least fixed predicate?

Kleene iteration from the empty predicate needs preservation of just one
union. The examples below separate this local condition both from
monotonicity and from preservation of all increasing countable unions.
-/

namespace Tsumugi.Order.Pred

universe u
variable {α : Type u}

/-- Stage zero is empty. A successor stage applies the transformer once. -/
def stage (F : (α → Prop) → α → Prop) : Nat → α → Prop :=
  Nat.rec (fun _ => False) (fun _ P => F P)

/-- Membership has a finite witness in `Prop`. No common bound on the stages is required. -/
def finiteStages (F : (α → Prop) → α → Prop) (x : α) : Prop :=
  ∃ n, stage F n x

def Increasing (s : Nat → α → Prop) : Prop :=
  ∀ n, Sub (s n) (s (n+1))

/-- Pointwise preservation, also meaningful for a single specified sequence. -/
def PreservesUnion (F : (α → Prop) → α → Prop) (s : Nat → α → Prop) : Prop :=
  ∀ x, F (fun y => ∃ n, s n y) x ↔ ∃ n, F (s n) x

/-- Preservation of unions of increasing sequences. Monotonicity is a separate input. -/
def OmegaContinuous (F : (α → Prop) → α → Prop) : Prop :=
  ∀ s, Increasing s → PreservesUnion F s

variable {F : (α → Prop) → α → Prop}

/-- Apply continuity to P, Q, Q, … . Identifying its union with Q uses
extensionality. The pointwise iteration theorems below can avoid it. -/
theorem OmegaContinuous.mono (c : OmegaContinuous F) : Mono F := by
  intro P Q h x hx
  let s : Nat → α → Prop := fun n => Nat.casesOn n P (fun _ => Q)
  have inc : Increasing s := by
    intro n
    cases n with
    | zero => exact h
    | succ _ => exact fun _ hy => hy
  have eq : (fun y => ∃ n, s n y) = Q := by
    funext y
    apply propext
    refine ⟨?_,fun hy => ⟨1,hy⟩⟩
    rintro ⟨n,hy⟩
    cases n with
    | zero => exact h hy
    | succ _ => exact hy
  have k := (c s inc x).mpr ⟨0,hx⟩
  exact eq ▸ k

theorem stage_increasing (m : Mono F) : Increasing (stage F) := by
  intro n
  induction n with
  | zero => exact fun _ hx => False.elim hx
  | succ n ih => exact m ih

theorem stage_sub_lfp (m : Mono F) (n : Nat) : Sub (stage F n) (lfp F) := by
  induction n with
  | zero => exact fun _ hx => False.elim hx
  | succ n ih => exact fun x hx => (lfp_iff m x).mpr (m ih hx)

theorem finiteStages_sub_lfp (m : Mono F) : Sub (finiteStages F) (lfp F) := by
  rintro x ⟨n,h⟩
  exact stage_sub_lfp m n h

/-- Dropping stage zero leaves the same union for any transformer. -/
theorem finiteStages_iff (F : (α → Prop) → α → Prop) (x : α) :
    finiteStages F x ↔ ∃ n, F (stage F n) x := by
  constructor
  · rintro ⟨n,h⟩
    cases n with
    | zero => exact False.elim h
    | succ n => exact ⟨n,h⟩
  · rintro ⟨n,h⟩
    exact ⟨n+1,h⟩

/-- No continuity assumption is needed in this direction. -/
theorem finiteStages_sub_map (m : Mono F) : Sub (finiteStages F) (F (finiteStages F)) := by
  intro x hx
  obtain ⟨n,hn⟩ := (finiteStages_iff F x).mp hx
  exact m (P := stage F n) (fun _ hy => ⟨n,hy⟩) hn

/-- The missing inclusion is precisely preservation of the union of the iterates. -/
theorem preservesUnion_stage_iff (m : Mono F) :
    PreservesUnion F (stage F) ↔ Sub (F (finiteStages F)) (finiteStages F) := by
  constructor
  · exact fun h x hx => (finiteStages_iff F x).mpr ((h x).mp hx)
  · intro h x
    exact Iff.trans ⟨fun hx => h hx, fun hx => finiteStages_sub_map m hx⟩ (finiteStages_iff F x)

theorem lfp_iff_finiteStages_iff (m : Mono F) :
    (∀ x, lfp F x ↔ finiteStages F x) ↔ PreservesUnion F (stage F) := by
  refine Iff.trans ?_ (preservesUnion_stage_iff m).symm
  constructor
  · exact fun h x hx => (h x).mp ((lfp_iff m x).mpr (m (finiteStages_sub_lfp m) hx))
  · exact fun h x => ⟨fun hx => lfp_induct h hx, fun hx => finiteStages_sub_lfp m hx⟩

/-- Kleene's theorem for predicates. -/
theorem lfp_iff_finiteStages (m : Mono F) (hc : OmegaContinuous F) (x : α) :
    lfp F x ↔ finiteStages F x :=
  (lfp_iff_finiteStages_iff m).mpr (hc _ (stage_increasing m)) x

/-- A finite set of premises suffices for each particular conclusion.
The list may depend on the predicate and the point. -/
def Finitary (F : (α → Prop) → α → Prop) : Prop :=
  ∀ (P : α → Prop) x, F P x → ∃ l : List α, (∀ y, y ∈ l → P y) ∧ F (fun y => y ∈ l) x

theorem Increasing.sub {s : Nat → α → Prop} (hs : Increasing s) {i j : Nat} (h : i ≤ j) :
    Sub (s i) (s j) := by
  induction h with
  | refl => exact fun _ hx => hx
  | step _ ih => exact fun _ hx => hs _ (ih hx)

/-- Combine finitely many existential witnesses inside a proof. -/
theorem Increasing.finite_bound {s : Nat → α → Prop} (hs : Increasing s)
    (l : List α) (h : ∀ y, y ∈ l → ∃ n, s n y) : ∃ k, ∀ y, y ∈ l → s k y := by
  induction l with
  | nil => exact ⟨0,fun _ hy => nomatch hy⟩
  | cons x xs ih =>
    obtain ⟨i,hi⟩ := h x (.head _)
    obtain ⟨j,hj⟩ := ih fun y hy => h y (.tail _ hy)
    refine ⟨i+j,?_⟩
    intro y hy
    cases hy with
    | head => exact hs.sub (Nat.le_add_right i j) hi
    | tail _ hys => exact hs.sub (Nat.le_add_left j i) (hj y hys)

theorem Finitary.omegaContinuous (hf : Finitary F) (m : Mono F) : OmegaContinuous F := by
  intro s hs x
  constructor
  · intro hx
    obtain ⟨l,hl,hx'⟩ := hf _ x hx
    obtain ⟨k,hk⟩ := hs.finite_bound l hl
    exact ⟨k,m (P := fun y => y ∈ l) hk hx'⟩
  · rintro ⟨k,hk⟩
    exact m (P := s k) (fun _ hy => ⟨k,hy⟩) hk

namespace Limit

/-- A successor chain with an extra point requiring *all* finite points. -/
def step (P : Option Nat → Prop) : Option Nat → Prop
  | some 0 => True
  | some (n+1) => P (some n)
  | none => ∀ n, P (some n)

theorem mono : Mono step := by
  intro P Q h x hx
  cases x with
  | none => exact fun n => h (hx n)
  | some n =>
    cases n with
    | zero => exact True.intro
    | succ n => exact h hx

theorem stage_some_iff (k n : Nat) : stage step k (some n) ↔ n < k := by
  induction k generalizing n with
  | zero => exact ⟨fun h => False.elim h, fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ k ih =>
    cases n with
    | zero => exact ⟨fun _ => Nat.zero_lt_succ k, fun _ => True.intro⟩
    | succ n => exact (ih n).trans Nat.succ_lt_succ_iff.symm

theorem finite_some (n : Nat) : finiteStages step (some n) :=
  ⟨n+1,(stage_some_iff _ _).mpr (Nat.lt_succ_self n)⟩

theorem not_finite_none : ¬ finiteStages step none := by
  rintro ⟨k,hk⟩
  cases k with
  | zero => exact hk
  | succ k => exact Nat.lt_irrefl k ((stage_some_iff k k).mp (hk k))

/-- The point `none` enters one application after the union of all finite stages. -/
theorem gap : lfp step none ∧ ¬ finiteStages step none :=
  ⟨(lfp_iff mono none).mpr (fun n => finiteStages_sub_lfp mono (finite_some n)),
    not_finite_none⟩

theorem not_continuous : ¬ OmegaContinuous step :=
  fun h => gap.2 ((lfp_iff_finiteStages mono h none).mp gap.1)

/-- Remove all rules producing finite points, retaining the same infinitary rule. -/
def onlyLimit (P : Option Nat → Prop) : Option Nat → Prop
  | some _ => False
  | none => ∀ n, P (some n)

theorem onlyLimit_mono : Mono onlyLimit := by
  intro P Q h x hx
  cases x with
  | none => exact fun n => h (hx n)
  | some n => exact False.elim hx

/-- Its own iterates never start, but the chain of `step` still detects discontinuity. -/
theorem local_not_global :
    PreservesUnion onlyLimit (stage onlyLimit) ∧ ¬ OmegaContinuous onlyLimit := by
  constructor
  · apply (preservesUnion_stage_iff onlyLimit_mono).mpr
    intro x hx
    cases x with
    | some n => exact False.elim hx
    | none =>
      obtain ⟨k,hk⟩ := hx 0
      cases k with
      | zero => exact False.elim hk
      | succ k => exact False.elim hk
  · intro hc
    obtain ⟨n,hn⟩ := (hc _ (stage_increasing mono) none).mp finite_some
    exact Nat.lt_irrefl n ((stage_some_iff n n).mp (hn n))

end Limit
end Tsumugi.Order.Pred
