import Tsumugi.Linear.Matrix

/-!
# Index arithmetic for alternating minors

A pair of deleted columns can be selected in either order. The two
expansion terms cancel, also in characteristic two. No division by two
is involved.
-/

namespace Tsumugi.Matrix
universe u
variable {n : Nat} {R : Type u}

theorem skip_lt {j : Fin (n+1)} {k : Fin n} (h : k.val < j.val) :
    skip j k = k.castSucc := by
  unfold skip
  split
  · rfl
  · next h' => exact False.elim (h' h)

theorem skip_ge {j : Fin (n+1)} {k : Fin n} (h : j.val ≤ k.val) :
    skip j k = k.succ := by
  unfold skip
  split
  · next h' => exact False.elim (Nat.not_lt_of_le h h')
  · rfl

theorem skip_succ_zero (j : Fin (n+1)) : skip j.succ 0 = 0 :=
  (skip_lt (Nat.zero_lt_succ j.val)).trans rfl

theorem skip_succ_succ (j : Fin (n+1)) (k : Fin n) :
    skip j.succ k.succ = (skip j k).succ := by
  by_cases h : k.val < j.val
  · rw [skip_lt (Nat.succ_lt_succ h), skip_lt h]
    rfl
  · have hl := Nat.le_of_not_lt h
    rw [skip_ge (Nat.succ_le_succ hl), skip_ge hl]

theorem skip_injective (j : Fin (n+1)) : Function.Injective (skip j) := by
  intro k l e
  unfold skip at e
  split at e <;> split at e
  · exact Fin.ext (congrArg (@Fin.val (n+1)) e)
  · next h h' =>
      have hk : k.val < j.val := h
      have hl : j.val ≤ l.val := Nat.le_of_not_lt h'
      exact False.elim (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hk hl))
        (congrArg Fin.val e))
  · next h h' =>
      have hk : j.val ≤ k.val := Nat.le_of_not_lt h
      have hl : l.val < j.val := h'
      exact False.elim (Nat.ne_of_lt (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hl hk))
        (congrArg Fin.val e.symm))
  · exact Fin.succ_inj.mp e

theorem eq_or_skip (j i : Fin (n+1)) : i = j ∨ ∃ k, skip j k = i := by
  induction n with
  | zero => exact Or.inl (Fin.ext ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ j.isLt)).symm))
  | succ n ih =>
    cases j using Fin.cases with
    | zero =>
      cases i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr ⟨i, skip_zero i⟩
    | succ j =>
      cases i using Fin.cases with
      | zero => exact Or.inr ⟨0, skip_succ_zero j⟩
      | succ i =>
        cases ih j i with
        | inl e => exact Or.inl (congrArg Fin.succ e)
        | inr h =>
          obtain ⟨k, rfl⟩ := h
          exact Or.inr ⟨k.succ, skip_succ_succ j k⟩

theorem skip_comm {a b : Fin (n+1)} (h : a ≤ b) (k : Fin n) :
    skip a.castSucc (skip b k) = skip b.succ (skip a k) := by
  have hab : a.val ≤ b.val := h
  by_cases ha : k.val < a.val
  · have hb := Nat.lt_of_lt_of_le ha hab
    rw [skip_lt hb, skip_lt ha, skip_lt (j := a.castSucc) (k := k.castSucc) ha,
      skip_lt (j := b.succ) (k := k.castSucc) (Nat.lt_succ_of_lt hb)]
  · have hka := Nat.le_of_not_lt ha
    by_cases hb : k.val < b.val
    · rw [skip_lt hb, skip_ge hka, skip_ge (j := a.castSucc) (k := k.castSucc) hka,
        skip_lt (j := b.succ) (k := k.succ) (Nat.succ_lt_succ hb)]
      rfl
    · have hkb := Nat.le_of_not_lt hb
      rw [skip_ge hkb, skip_ge hka, skip_ge (j := a.castSucc) (k := k.succ) (Nat.le_succ_of_le hka),
        skip_ge (j := b.succ) (k := k.succ) (Nat.succ_le_succ hkb)]

namespace Expansion

theorem fsum_last [AddCommMonoid R] (f : Fin (n+1) → R) :
    fsum f = fsum (fun i : Fin n => f i.castSucc) + f (Fin.last n) := by
  induction n with
  | zero => rw [fsum_succ, fsum_empty, fsum_empty, add_zero, zero_add]; rfl
  | succ n ih =>
    rw [fsum_succ, ih (fun i => f i.succ), fsum_succ (fun i => f i.castSucc), add_assoc]
    rfl

theorem pair_cancel [AddCommMonoid R] (f : Fin (n+1) → Fin n → R)
    (h : ∀ a b : Fin n, a ≤ b → f a.castSucc b + f b.succ a = 0) :
    fsum (fun i => fsum (f i)) = 0 := by
  let g (i : Fin (n+1)) (k : Fin n) := if i.val ≤ k.val then f i k else 0
  let l (i : Fin (n+1)) (k : Fin n) := if i.val ≤ k.val then 0 else f i k
  have splitf (i : Fin (n+1)) (k : Fin n) : f i k = g i k + l i k := by
    unfold g l
    split
    · exact (add_zero _).symm
    · exact (zero_add _).symm
  have hg : fsum (g (Fin.last n)) = 0 := by
    have hz (k : Fin n) : ¬(Fin.last n).val ≤ k.val := Nat.not_le_of_lt k.isLt
    simp only [g, hz, ↓reduceIte, fsum_zero]
  have hl : fsum (l 0) = 0 := by
    simp only [l, Fin.val_zero, Nat.zero_le, ↓reduceIte, fsum_zero]
  have hc (a b : Fin n) : g a.castSucc b + l b.succ a = 0 := by
    unfold g l
    by_cases hab : a.val ≤ b.val
    · have hn : ¬ b.succ.val ≤ a.val := Nat.not_le_of_lt (Nat.lt_succ_of_le hab)
      simp only [Fin.val_castSucc, hab, hn, ↓reduceIte]
      exact h a b hab
    · have he : b.succ.val ≤ a.val := Nat.lt_of_not_le hab
      simp only [Fin.val_castSucc, hab, he, ↓reduceIte, add_zero]
  have eq : (fun i => fsum (f i)) = (fun i => fsum (g i) + fsum (l i)) :=
    funext fun i => (congrArg fsum (funext (splitf i))).trans (fsum_add (g i) (l i))
  rw [eq, fsum_add, fsum_last (fun i => fsum (g i)), fsum_succ (fun i => fsum (l i)),
      hg, hl, add_zero, zero_add, fsum_comm (fun i : Fin n => l i.succ), ← fsum_add]
  simp only [← fsum_add, hc, fsum_zero]

def sign [One R] [Neg R] (i : Nat) : R := if i % 2 = 0 then 1 else -1

theorem sign_succ [One R] [AddCommGroup R] (i : Nat) : sign (R := R) (i+1) = -sign i := by
  unfold sign
  rw [← Nat.mod_add_mod i 2 1]
  cases Nat.mod_two_eq_zero_or_one i with
  | inl h => rw [h]; rfl
  | inr h => rw [h]; exact (neg_neg (1 : R)).symm

theorem sign_mul [CommRing R] (i : Nat) (x : R) :
    sign i * x = if i % 2 = 0 then x else -x := by
  unfold sign
  split
  · exact one_mul _
  · rw [neg_mul, one_mul]

end Expansion
end Tsumugi.Matrix
