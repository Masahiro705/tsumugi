import Tsumugi.Linear.Basis.Span
import Tsumugi.Logic.ExcludedMiddle

/-!
# Exchange and finite dimension

The exchange proof separates finding a removable generator from comparing
two natural numbers. Only the former branches on scalar equality. The
dimension comparison itself requires neither scalar decidability nor EM.
-/

namespace Tsumugi

universe u v

variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]

namespace Subspace

variable {S T : Subspace K V} {xs ys : List V} {x : V}

private theorem adjoin_swap (S : Subspace K V) (x y : V) :
    (S.adjoin x).adjoin y ≤ (S.adjoin y).adjoin x :=
  adjoin_le
    (adjoin_le (fun {_} h => (S.adjoin y).le_adjoin x (S.le_adjoin y h))
      ((S.adjoin y).mem_adjoin x))
    ((S.adjoin y).le_adjoin x (S.mem_adjoin y))

/-- A zero test sufficient to reach the proposition C lets us either
retain the old span or remove one generator. For C = False this is
just the implication from a contradiction under a = 0 to a ≠ 0. -/
private theorem exchange_cases {C : Prop} (hx : x ∈ S.spanFrom ys)
    (split : ∀ a : K, (a = 0 → C) → (a ≠ 0 → C) → C)
    (old : x ∈ S → C)
    (swap : ∀ zs : List V, zs.Sublist ys → zs.length + 1 = ys.length →
      S.spanFrom ys ≤ (S.adjoin x).spanFrom zs → C) : C := by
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
          have hy' := (S.adjoin x).smul_mem (Field.inv a ha) h
          have hxy : x + -z = a • y := by rw [e, add_assoc, add_neg_cancel, add_zero]
          rw [hxy, inv_smul_smul] at hy'
          exact hy'
        exact swap ys (.cons _ (.refl _)) rfl (spanFrom_mono (adjoin_le (S.le_adjoin x) hy) ys)
    · intro zs hsub hlen hle
      refine swap (y :: zs) (.cons_cons _ hsub) (congrArg Nat.succ hlen) ?_
      exact fun {_} h => spanFrom_mono (adjoin_swap S y x) zs (hle h)

/-- The Steinitz exchange step removes one occurrence and keeps all
remaining generators in order. Scalar decidability is local to this step. -/
theorem exchange [DecidableEq K] (hx : x ∈ S.spanFrom ys) (hn : x ∉ S) :
    ∃ zs : List V, zs.Sublist ys ∧ zs.length + 1 = ys.length ∧
      S.spanFrom ys = (S.adjoin x).spanFrom zs := by
  refine exchange_cases hx (fun a h₀ h₁ => (Decidable.em (a = 0)).elim h₀ h₁)
    (fun h => False.elim (hn h)) ?_
  intro zs hsub hlen hle
  refine ⟨zs, hsub, hlen, Subspace.ext fun v => ⟨fun h => hle h, ?_⟩⟩
  exact fun h => spanFrom_le (adjoin_le (S.le_spanFrom ys) hx)
    (fun _ hv => S.mem_spanFrom (hsub.subset hv)) h

/-- A list independent over S is no longer than any list that spans
it over S. A comparison of naturals is decidable, so we can rule out
failure without deciding equality in K. -/
theorem IndependentOver.length_le (hi : S.IndependentOver xs)
    (h : S.spanFrom xs ≤ S.spanFrom ys) : xs.length ≤ ys.length := by
  induction xs generalizing S ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    refine Decidable.byContradiction fun hn => ?_
    have hx : x ∈ S.spanFrom ys := h (S.mem_spanFrom (.head _))
    refine exchange_cases hx (fun _ h₀ h₁ => h₁ h₀) ?_ ?_
    · intro hmem
      exact one_ne_zero (hi.1 1 ((one_smul (R := K) x).symm ▸ hmem))
    · intro zs _ hlen hle
      have hxs : xs.length ≤ zs.length := ih hi.2 (fun {_} hv => hle (h hv))
      exact hn (hlen ▸ Nat.succ_le_succ hxs)

/-- A finite basis of an actual subspace of V. -/
structure IsBasis (S : Subspace K V) (xs : List V) : Prop where
  independent : LinearIndependent K xs
  spans : span K xs = S

theorem IsBasis.mem (h : S.IsBasis xs) (hx : x ∈ xs) : x ∈ S := by
  rw [← h.spans]
  exact mem_span K hx

theorem IsBasis.length_le (h : S.IsBasis xs) (hy : S ≤ span K ys) :
    xs.length ≤ ys.length := by
  apply IndependentOver.length_le (S := bot K V) h.independent
  change span K xs ≤ span K ys
  rw [h.spans]
  exact hy

/-- Dimension is independent of the basis, with no decision procedures
or choice operations in the statement. -/
theorem IsBasis.length_eq (h : S.IsBasis xs) (g : S.IsBasis ys) :
    xs.length = ys.length :=
  Nat.le_antisymm (h.length_le (g.spans ▸ fun {_} hv => hv))
    (g.length_le (h.spans ▸ fun {_} hv => hv))

/-- The finite dimension relation. An infinite-dimensional space does
not satisfy this predicate for any natural number. -/
def HasDimension (S : Subspace K V) (n : Nat) : Prop :=
  ∃ xs : List V, S.IsBasis xs ∧ xs.length = n

variable {m n : Nat}

theorem HasDimension.unique (h : S.HasDimension m) (g : S.HasDimension n) : m = n := by
  obtain ⟨xs, hx, rfl⟩ := h
  obtain ⟨ys, hy, rfl⟩ := g
  exact hx.length_eq hy

theorem HasDimension.mono (hs : S.HasDimension m) (ht : T.HasDimension n) (h : S ≤ T) :
    m ≤ n := by
  obtain ⟨xs, hx, rfl⟩ := hs
  obtain ⟨ys, hy, rfl⟩ := ht
  apply hx.length_le
  rw [hy.spans]
  exact h

theorem hasDimension_zero_iff : S.HasDimension 0 ↔ S = bot K V := by
  constructor
  · rintro ⟨_ | ⟨x, xs⟩, h, e⟩
    · exact h.spans.symm
    · exact False.elim (Nat.succ_ne_zero _ e)
  · rintro rfl
    exact ⟨[], ⟨trivial, rfl⟩, rfl⟩

/-- A natural-number-valued dimension is partial. Reading it from
existence in Prop uses only a selector for *unique* natural numbers. -/
def dimension (uc : UniqueChoice.{0}) : PartialMap (Subspace K V) Nat :=
  PartialMap.ofUnique HasDimension uc

theorem dimension_graph (uc : UniqueChoice.{0}) :
    (dimension uc).Graph S n ↔ S.HasDimension n :=
  (PartialMap.graph_ofUnique HasDimension uc S n).trans
    ⟨And.right, fun h => ⟨⟨⟨n, h⟩, fun {_ _} a b => a.unique b⟩, h⟩⟩

theorem dimension_defined (uc : UniqueChoice.{0}) :
    (dimension uc).Defined S ↔ ∃ n, S.HasDimension n :=
  ⟨fun h => h.exists_witness, fun h => ⟨h, fun {_ _} a b => a.unique b⟩⟩

/-- If a vector lies outside the span it can be appended. Only
stability of scalar equality at zero is needed at this step. -/
theorem independent_append_of_not_mem (stable : ∀ a : K, ¬ ¬ a = 0 → a = 0)
    (hi : LinearIndependent K xs) (hx : x ∉ span K xs) :
    LinearIndependent K (xs ++ [x]) := by
  refine independentOver_append.mpr ⟨hi, ?_, trivial⟩
  intro a ha
  refine stable a fun hne => hx ?_
  have h := (span K xs).smul_mem (Field.inv a hne) ha
  rwa [inv_smul_smul] at h

/-- Extend any independent list inside S to a basis of S. A finite
spanning list for an *ambient* space supplies a bound. At each step we
ask whether S has a vector outside the current span. The result is
existential and does not select representatives for arbitrary spaces. -/
theorem extend_basis (em : EM) (hgen : S ≤ span K ys)
    (hi : LinearIndependent K xs) (hxs : span K xs ≤ S) :
    ∃ zs : List V, S.IsBasis (xs ++ zs) := by
  suffices ∀ fuel : Nat, ys.length ≤ xs.length + fuel →
      ∃ zs : List V, S.IsBasis (xs ++ zs) from
    this ys.length (Nat.le_add_left _ _)
  intro fuel
  induction fuel generalizing xs with
  | zero =>
    intro hbound
    refine ⟨[], ?_⟩
    rw [List.append_nil]
    refine ⟨hi, ext fun x => ⟨fun h => hxs h, fun hx => em.byContradiction fun hn => ?_⟩⟩
    have he := independent_append_of_not_mem (fun _ => em.byContradiction) hi hn
    have hspan : span K (xs ++ [x]) ≤ S := by
      unfold span
      rw [spanFrom_append]
      exact adjoin_le hxs hx
    have hl := IndependentOver.length_le (S := bot K V) (xs := xs ++ [x]) (ys := ys)
      he (fun {_} hv => hgen (hspan hv))
    rw [List.length_append] at hl
    exact Nat.not_succ_le_self _ (Nat.le_trans hl hbound)
  | succ fuel ih =>
    intro hbound
    cases em (∃ x, x ∈ S ∧ x ∉ span K xs) with
    | inl outside =>
      obtain ⟨x, hx, hn⟩ := outside
      have he := independent_append_of_not_mem (fun _ => em.byContradiction) hi hn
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
    | inr maximal =>
      refine ⟨[], ?_⟩
      rw [List.append_nil]
      exact ⟨hi, ext fun x => ⟨fun h => hxs h, fun hx =>
        em.byContradiction fun hn => maximal ⟨x, hx, hn⟩⟩⟩

theorem exists_dimension_of_le_span (em : EM) (h : S ≤ span K ys) :
    ∃ n, S.HasDimension n := by
  obtain ⟨xs, hx⟩ := extend_basis em h (xs := []) trivial (span_le (by intro _ hv; cases hv))
  exact ⟨xs.length, xs, hx, rfl⟩

end Subspace
end Tsumugi
