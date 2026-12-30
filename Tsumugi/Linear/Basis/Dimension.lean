import Tsumugi.Linear.Basis.Length
import Tsumugi.Logic.ExcludedMiddle

/-!
# Exchange and finite dimension

The basis and finite dimension predicates describe finite free modules.
Basis lengths are invariant over every nontrivial commutative semiring.
The ordinary exchange lemma uses the field property as a proposition.
Neither the comparison nor the exchange requires an inverse function.
-/

namespace Tsumugi

universe u v

variable {K : Type u} {V : Type v}

section Ring
variable [CommRing K] [AddCommMonoid V] [Module K V]

namespace Subspace

variable {S T : Subspace K V} {xs ys : List V} {x : V}

private theorem adjoin_swap {R : Type u} {W : Type v}
    [Semiring R] [AddCommMonoid W] [Module R W] (S : Subspace R W) (x y : W) :
    (S.adjoin x).adjoin y ≤ (S.adjoin y).adjoin x :=
  adjoin_le
    (adjoin_le (fun {_} h => (S.adjoin y).le_adjoin x (S.le_adjoin y h))
      ((S.adjoin y).mem_adjoin x))
    ((S.adjoin y).le_adjoin x (S.mem_adjoin y))

/-- A zero test sufficient to reach the proposition C lets us either
retain the old span or remove one generator. For C = False this is
just the implication from a contradiction under a = 0 to a ≠ 0. -/
private theorem exchange_cases [IsField K] {C : Prop} (hx : x ∈ S.spanFrom ys)
    (split : ∀ a : K, (a = 0 → C) → (a ≠ 0 → C) → C)
    (old : x ∈ S → C)
    (swap : ∀ zs : List V, zs.Sublist ys → zs.length + 1 = ys.length →
      S.spanFrom ys ≤ (S.adjoin x).spanFrom zs → C) : C := by
  letI := Module.addCommGroupOfRing K V
  induction ys generalizing S with
  | nil => exact old hx
  | cons y ys ih =>
    refine ih (S := S.adjoin y) hx ?_ ?_
    · rintro ⟨a, z, hz, e⟩
      refine split a (fun ha => old ?_) (fun ha => ?_)
      · rw [e, ha, zero_smul, zero_add]
        exact hz
      · have hy : y ∈ S.adjoin x := by
          have h : x + -z ∈ S.adjoin x :=
            (S.adjoin x).add_mem (S.mem_adjoin x) (S.le_adjoin x (S.neg_mem hz))
          have hxy : x + -z = a • y := by rw [e, add_assoc, add_neg_cancel, add_zero]
          obtain ⟨b, hb⟩ := IsField.exists_inv a ha
          have hy' := (S.adjoin x).smul_mem b h
          rw [hxy, ← mul_smul, mul_comm b a, hb, one_smul] at hy'
          exact hy'
        exact swap ys (.cons _ (.refl _)) rfl (spanFrom_mono (adjoin_le (S.le_adjoin x) hy) ys)
    · intro zs hsub hlen hle
      refine swap (y :: zs) (.cons_cons _ hsub) (congrArg Nat.succ hlen) ?_
      exact fun {_} h => spanFrom_mono (adjoin_swap S y x) zs (hle h)

/-- The Steinitz exchange step removes one occurrence and keeps all
remaining generators in order. A propositional case distinction at zero
suffices. No executable comparison is needed. -/
theorem exchange_of_zero_cases [IsField K] (casesZero : ∀ a : K, a = 0 ∨ a ≠ 0)
    (hx : x ∈ S.spanFrom ys) (hn : x ∉ S) :
    ∃ zs : List V, zs.Sublist ys ∧ zs.length + 1 = ys.length ∧
      S.spanFrom ys = (S.adjoin x).spanFrom zs := by
  refine exchange_cases hx (fun a h₀ h₁ => (casesZero a).elim h₀ h₁)
    (fun h => False.elim (hn h)) ?_
  intro zs hsub hlen hle
  refine ⟨zs, hsub, hlen, Subspace.ext fun v => ⟨fun h => hle h, ?_⟩⟩
  exact fun h => spanFrom_le (adjoin_le (S.le_spanFrom ys) hx)
    (fun _ hv => S.mem_spanFrom (hsub.subset hv)) h

/-- Specialization for a scalar type with zero cases in Prop. -/
theorem exchange [IsField K] [ZeroCases K]
    (hx : x ∈ S.spanFrom ys) (hn : x ∉ S) :
    ∃ zs : List V, zs.Sublist ys ∧ zs.length + 1 = ys.length ∧
      S.spanFrom ys = (S.adjoin x).spanFrom zs :=
  exchange_of_zero_cases ZeroCases.cases_zero hx hn

/-- Use the sequential test only on rings. For semirings see IndependentMod.length_le. -/
theorem IndependentOver.length_le [NontrivialSemiring K] (hi : S.IndependentOver xs)
    (h : S.spanFrom xs ≤ S.spanFrom ys) : xs.length ≤ ys.length :=
  hi.independentMod.length_le h

end Subspace

theorem BalancedElimination.preservesOn_iff (c d : K) :
    PreservesOn c d ↔ (∀ r : K, r*d ≠ 0 → c*(r*d) ≠ 0) := by
  constructor
  · intro h r hr
    have e := h r 0
    rw [mul_zero, mul_zero, mul_comm d r] at e
    exact e hr
  · intro h x y hxy he
    have eq : (x + -y)*d = d*x + -(d*y) := by
      rw [mul_comm, mul_add, mul_neg]
    apply h (x + -y)
    · rw [eq]
      exact fun hz => hxy ((add_neg_eq_zero_iff _ _).mp hz)
    · rw [eq, mul_add, mul_neg, he, add_neg_cancel]

end Ring

namespace Subspace
section
variable [Semiring K] [AddCommMonoid V] [Module K V]
  {S T : Subspace K V} {xs ys : List V}

/-- A basis certifies that this subsemimodule is finite free. -/
structure IsBasis (S : Subspace K V) (xs : List V) : Prop where
  independent : LinearIndependent K xs
  spans : span K xs = S

theorem IsBasis.mem {x : V} (h : S.IsBasis xs) (hx : x ∈ xs) : x ∈ S := by
  rw [← h.spans]
  exact mem_span K hx

/-- Record a basis even when its length is not known to be unique. -/
def HasDimension (S : Subspace K V) (n : Nat) : Prop :=
  ∃ xs : List V, S.IsBasis xs ∧ xs.length = n

theorem hasDimension_zero_iff : S.HasDimension 0 ↔ S = bot K V := by
  constructor
  · rintro ⟨_ | ⟨x, xs⟩, h, e⟩
    · exact h.spans.symm
    · exact False.elim (Nat.succ_ne_zero _ e)
  · rintro rfl
    exact ⟨[], ⟨linearIndependent_nil K, rfl⟩, rfl⟩

/-- A natural-number-valued dimension is partial. Reading it from
existence in Prop uses only a selector for *unique* natural numbers. -/
def dimension (uc : UniqueChoice.{0}) : PartialMap (Subspace K V) Nat :=
  PartialMap.ofUnique HasDimension uc

end

section
variable [CommSemiring K] [AddCommMonoid V] [Module K V]
  {S T : Subspace K V} {xs ys : List V}

theorem IsBasis.length_le [NontrivialSemiring K] (h : S.IsBasis xs) (hy : S ≤ span K ys) :
    xs.length ≤ ys.length := by
  apply h.independent.length_le
  rw [h.spans]
  exact hy

/-- Dimension is independent of the basis, with no decision procedures
or choice operations in the statement. -/
theorem IsBasis.length_eq [NontrivialSemiring K] (h : S.IsBasis xs) (g : S.IsBasis ys) :
    xs.length = ys.length :=
  Nat.le_antisymm (h.length_le (g.spans ▸ fun {_} hv => hv))
    (g.length_le (h.spans ▸ fun {_} hv => hv))

variable {m n : Nat}

theorem HasDimension.unique [NontrivialSemiring K] (h : S.HasDimension m)
    (g : S.HasDimension n) : m = n := by
  obtain ⟨xs, hx, rfl⟩ := h
  obtain ⟨ys, hy, rfl⟩ := g
  exact hx.length_eq hy

theorem HasDimension.mono [NontrivialSemiring K] (hs : S.HasDimension m)
    (ht : T.HasDimension n) (h : S ≤ T) : m ≤ n := by
  obtain ⟨xs, hx, rfl⟩ := hs
  obtain ⟨ys, hy, rfl⟩ := ht
  apply hx.length_le
  rw [hy.spans]
  exact h

theorem dimension_graph [NontrivialSemiring K] (uc : UniqueChoice.{0}) :
    (dimension uc).Graph S n ↔ S.HasDimension n :=
  (PartialMap.graph_ofUnique HasDimension uc S n).trans
    ⟨And.right, fun h => ⟨⟨⟨n, h⟩, fun {_ _} a b => a.unique b⟩, h⟩⟩

theorem dimension_defined [NontrivialSemiring K] (uc : UniqueChoice.{0}) :
    (dimension uc).Defined S ↔ ∃ n, S.HasDimension n :=
  ⟨fun h => h.exists_witness, fun h => ⟨h, fun {_ _} a b => a.unique b⟩⟩

end

variable [CommRing K] [AddCommMonoid V] [Module K V]
  {S : Subspace K V} {xs ys : List V} {x : V}

/-- If a vector lies outside the span it can be appended. Only
stability of scalar equality at zero is needed at this step. -/
theorem independent_append_of_not_mem [IsField K] (stable : ∀ a : K, ¬ ¬ a = 0 → a = 0)
    (hi : LinearIndependent K xs) (hx : x ∉ span K xs) :
    LinearIndependent K (xs ++ [x]) := by
  rw [linearIndependent_iff_independentOver] at hi ⊢
  refine independentOver_append.mpr ⟨hi, ?_, trivial⟩
  intro a ha
  refine stable a fun hne => hx ?_
  obtain ⟨b, hb⟩ := IsField.exists_inv a hne
  have h := (span K xs).smul_mem b ha
  rwa [← mul_smul, mul_comm b a, hb, one_smul] at h

/-- Extend any independent list inside S to a basis of S. A finite
spanning list for an *ambient* space supplies a bound. At each step we
ask whether S has a vector outside the current span. The result is
existential and does not select representatives for arbitrary spaces. -/
theorem extend_basis_of_cases [IsField K] (stable : ∀ a : K, ¬ ¬ a = 0 → a = 0)
    (test : ∀ zs : List V, S ≤ span K zs ∨ ∃ x, x ∈ S ∧ x ∉ span K zs)
    (hgen : S ≤ span K ys)
    (hi : LinearIndependent K xs) (hxs : span K xs ≤ S) :
    ∃ zs : List V, S.IsBasis (xs ++ zs) := by
  suffices ∀ fuel : Nat, ys.length ≤ xs.length + fuel →
      ∃ zs : List V, S.IsBasis (xs ++ zs) from
    this ys.length (Nat.le_add_left _ _)
  intro fuel
  induction fuel generalizing xs with
  | zero =>
    intro hbound
    refine (test xs).elim ?_ ?_
    · intro hmax
      refine ⟨[], ?_⟩
      rw [List.append_nil]
      exact ⟨hi, ext fun _ => ⟨fun h => hxs h, fun h => hmax h⟩⟩
    rintro ⟨x, hx, hn⟩
    apply False.elim
    have he := independent_append_of_not_mem stable hi hn
    have hspan : span K (xs ++ [x]) ≤ S := by
      unfold span
      rw [spanFrom_append]
      exact adjoin_le hxs hx
    have hl := he.length_le (ys := ys) (fun {_} hv => hgen (hspan hv))
    rw [List.length_append] at hl
    exact Nat.not_succ_le_self _ (Nat.le_trans hl hbound)
  | succ fuel ih =>
    intro hbound
    cases test xs with
    | inr outside =>
      obtain ⟨x, hx, hn⟩ := outside
      have he := independent_append_of_not_mem stable hi hn
      have hspan : span K (xs ++ [x]) ≤ S := by
        unfold span
        rw [spanFrom_append]
        exact adjoin_le hxs hx
      have hb : ys.length ≤ (xs ++ [x]).length + fuel := by
        rw [List.length_append, Nat.add_right_comm]
        exact hbound
      obtain ⟨zs, hz⟩ := ih he hspan hb
      rw [List.append_assoc] at hz
      exact ⟨x :: zs, hz⟩
    | inl hmax =>
      refine ⟨[], ?_⟩
      rw [List.append_nil]
      exact ⟨hi, ext fun _ => ⟨fun h => hxs h, fun h => hmax h⟩⟩

/-- Excluded middle supplies both local tests when no concrete
decision procedure is provided. -/
theorem extend_basis [IsField K] (em : EM) (hgen : S ≤ span K ys)
    (hi : LinearIndependent K xs) (hxs : span K xs ≤ S) :
    ∃ zs : List V, S.IsBasis (xs ++ zs) := by
  refine extend_basis_of_cases (fun _ => em.byContradiction) ?_ hgen hi hxs
  intro zs
  cases em (∃ x, x ∈ S ∧ x ∉ span K zs) with
  | inl h => exact .inr h
  | inr h => exact .inl fun {x} hx => em.byContradiction fun hn => h ⟨x, hx, hn⟩

theorem exists_dimension_of_le_span [IsField K] (em : EM) (h : S ≤ span K ys) :
    ∃ n, S.HasDimension n := by
  obtain ⟨xs, hx⟩ := extend_basis em h (xs := []) (linearIndependent_nil K) (span_le (by intro _ hv; cases hv))
  exact ⟨xs.length, xs, hx, rfl⟩

end Subspace
end Tsumugi
