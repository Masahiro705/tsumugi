import Tsumugi.Linear.Basis.Span
import Tsumugi.Logic.ExcludedMiddle

/-!
# Exchange and finite dimension

The basis and finite dimension predicates describe finite free modules.
Basis lengths are invariant over every nontrivial commutative ring.
The ordinary exchange lemma uses the field property as a proposition.
Neither the comparison nor the exchange requires an inverse function.
-/

namespace Tsumugi

universe u v

variable {K : Type u} {V : Type v} [CommRing K] [AddCommGroup V] [Module K V]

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

/-- Specialization for a scalar type with a decision at zero. -/
theorem exchange [IsField K] [∀ a : K, Decidable (a = 0)]
    (hx : x ∈ S.spanFrom ys) (hn : x ∉ S) :
    ∃ zs : List V, zs.Sublist ys ∧ zs.length + 1 = ys.length ∧
      S.spanFrom ys = (S.adjoin x).spanFrom zs :=
  exchange_of_zero_cases (fun a => Decidable.em (a = 0)) hx hn

/-!
## The strong rank condition over a nontrivial commutative ring

A nonzero scalar need not be cancellable. Instead keep a nonzero d
and ask that the current scalar c preserve nonvanishing on multiples
of d. If a prospective pivot b killed some nonzero multiple of d,
we could multiply the relation by that factor and eliminate its
pivot term. This is the first branch of `scaled_exchange` below.

We argue toward a contradiction. Thus we can pass a proof that b
preserves nonvanishing to the second branch, without a decision
procedure or a choice of pivots. No division occurs.
-/

private def Preserves {R : Type u} [Zero R] [Mul R] (c d : R) : Prop :=
  ∀ r : R, r * d ≠ 0 → c * (r * d) ≠ 0

private theorem split_generator {R : Type u} {W : Type v}
    [Semiring R] [AddCommMonoid W] [Module R W] (S : Subspace R W) (y : W) (ys : List W) :
    S.spanFrom (y :: ys) ≤ (S.spanFrom ys).adjoin y :=
  spanFrom_le (S := S) (T := (S.spanFrom ys).adjoin y) (xs := y :: ys)
    (fun {_} h => (S.spanFrom ys).le_adjoin y (S.le_spanFrom ys h)) (by
      intro v hv
      cases List.mem_cons.mp hv with
      | inl e => rw [e]; exact (S.spanFrom ys).mem_adjoin y
      | inr h => exact (S.spanFrom ys).le_adjoin y (S.mem_spanFrom h))

private theorem scaled_exchange (hx : x ∈ S.spanFrom ys) (d : K) (hd : d ≠ 0)
    (old : ∀ r : K, r*d ≠ 0 → (r*d) • x ∈ S → False)
    (swap : ∀ (b r : K) (zs : List V), r*d ≠ 0 → Preserves b (r*d) →
      zs.length + 1 = ys.length →
      (∀ v ∈ S.spanFrom ys, b • v ∈ (S.adjoin x).spanFrom zs) → False) : False := by
  induction ys generalizing x d with
  | nil =>
    apply old 1
    · rwa [one_mul]
    · rw [one_mul]
      exact S.smul_mem d hx
  | cons y ys ih =>
    obtain ⟨b, z, hz, e⟩ := split_generator S y ys hx
    refine swap b 1 ys (by rwa [one_mul]) ?_ rfl ?_
    · rw [one_mul]
      intro t ht hzero
      refine ih (x := z) hz (t*d) ht ?_ ?_
      · intro r hr hm
        apply old (r*t)
        · rwa [mul_assoc]
        · rw [mul_assoc, e, smul_add, ← mul_smul, mul_assoc r, mul_comm (t*d) b,
            hzero, mul_zero, zero_smul, zero_add]
          exact hm
      · intro a r zs hr ha hlen hle
        rw [← mul_assoc r t] at hr ha
        refine swap a (r*t) (y :: zs) hr ha (congrArg Nat.succ hlen) ?_
        let U := (S.adjoin x).adjoin y
        have hy : y ∈ U := (S.adjoin x).mem_adjoin y
        have hsub : S.adjoin z ≤ U := by
          refine adjoin_le (fun {_} h => (S.adjoin x).le_adjoin y (S.le_adjoin x h)) ?_
          have h := (S.adjoin x).le_adjoin y (S.mem_adjoin x)
          have gz := U.add_mem (U.neg_mem (U.smul_mem b hy)) h
          have eq : -(b • y) + x = z := by rw [e, neg_add_cancel_left]
          rwa [eq] at gz
        intro v hv
        obtain ⟨p, w, hw, ev⟩ := split_generator S y ys hv
        rw [ev, smul_add]
        exact (U.spanFrom zs).add_mem
          (U.le_spanFrom zs (U.smul_mem a (U.smul_mem p hy))) (spanFrom_mono hsub zs (hle w hw))
    · let U := (S.adjoin x).spanFrom ys
      have hsub : S.spanFrom ys ≤ U := spanFrom_mono (S.le_adjoin x) ys
      have hy : b • y ∈ U := by
        have hm := U.add_mem ((S.adjoin x).le_spanFrom ys (S.mem_adjoin x))
          (U.neg_mem (hsub hz))
        have eq : x + -z = b • y := by rw [e, add_assoc, add_neg_cancel, add_zero]
        rwa [eq] at hm
      intro v hv
      obtain ⟨p, w, hw, ev⟩ := split_generator S y ys hv
      rw [ev, smul_add, ← mul_smul, mul_comm b p, mul_smul]
      exact U.add_mem (U.smul_mem p hy) (U.smul_mem b (hsub hw))

private theorem length_le_scaled (hi : S.IndependentOver xs) (c d : K) (hd : d ≠ 0)
    (hc : Preserves c d)
    (h : ∀ v ∈ S.spanFrom xs, c • v ∈ S.spanFrom ys) : xs.length ≤ ys.length := by
  induction xs generalizing S ys c d with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    refine Decidable.byContradiction fun hn => ?_
    have hx : c • x ∈ S.spanFrom ys := h x (S.mem_spanFrom (.head _))
    refine scaled_exchange (S := S) (ys := ys) (x := c • x) hx d hd ?_ ?_
    · intro r hr hm
      rw [← mul_smul, mul_comm (r*d) c] at hm
      exact hc r hr (hi.1 _ hm)
    · intro b r zs hr hb hlen hle
      have hbc : Preserves (b*c) (r*d) := by
        intro t ht
        have hct : c * (t * (r*d)) ≠ 0 := by
          rw [← mul_assoc t r] at ht ⊢
          exact hc (t*r) ht
        rw [← mul_assoc c t] at hct
        rw [mul_assoc b c, ← mul_assoc c t]
        exact hb _ hct
      have hsub : S.adjoin (c • x) ≤ S.adjoin x :=
        adjoin_le (S.le_adjoin x) ((S.adjoin x).smul_mem c (S.mem_adjoin x))
      have hxs : xs.length ≤ zs.length := by
        refine ih (S := S.adjoin x) (ys := zs) hi.2 (b*c) (r*d) hr hbc ?_
        intro v hv
        rw [mul_smul]
        exact spanFrom_mono hsub zs (hle _ (h v hv))
      exact hn (hlen ▸ Nat.succ_le_succ hxs)

/-- Strong rank condition. Even in the presence of zero divisors,
an independent list over S is no longer than a list spanning it over S. -/
theorem IndependentOver.length_le [NontrivialSemiring K] (hi : S.IndependentOver xs)
    (h : S.spanFrom xs ≤ S.spanFrom ys) : xs.length ≤ ys.length := by
  refine length_le_scaled (ys := ys) hi 1 1 one_ne_zero ?_ ?_
  · intro r hr
    rwa [one_mul]
  · intro v hv
    rw [one_smul]
    exact h hv

/-- A basis certifies that this submodule is finite free. -/
structure IsBasis (S : Subspace K V) (xs : List V) : Prop where
  independent : LinearIndependent K xs
  spans : span K xs = S

theorem IsBasis.mem (h : S.IsBasis xs) (hx : x ∈ xs) : x ∈ S := by
  rw [← h.spans]
  exact mem_span K hx

theorem IsBasis.length_le [NontrivialSemiring K] (h : S.IsBasis xs) (hy : S ≤ span K ys) :
    xs.length ≤ ys.length := by
  apply IndependentOver.length_le (S := bot K V) h.independent
  change span K xs ≤ span K ys
  rw [h.spans]
  exact hy

/-- Dimension is independent of the basis, with no decision procedures
or choice operations in the statement. -/
theorem IsBasis.length_eq [NontrivialSemiring K] (h : S.IsBasis xs) (g : S.IsBasis ys) :
    xs.length = ys.length :=
  Nat.le_antisymm (h.length_le (g.spans ▸ fun {_} hv => hv))
    (g.length_le (h.spans ▸ fun {_} hv => hv))

/-- The finite dimension relation. Over a general commutative ring it
asserts freeness with a basis of length n. Over the zero ring n need
not be unique, hence the nontriviality assumption for comparisons. -/
def HasDimension (S : Subspace K V) (n : Nat) : Prop :=
  ∃ xs : List V, S.IsBasis xs ∧ xs.length = n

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

theorem dimension_graph [NontrivialSemiring K] (uc : UniqueChoice.{0}) :
    (dimension uc).Graph S n ↔ S.HasDimension n :=
  (PartialMap.graph_ofUnique HasDimension uc S n).trans
    ⟨And.right, fun h => ⟨⟨⟨n, h⟩, fun {_ _} a b => a.unique b⟩, h⟩⟩

theorem dimension_defined [NontrivialSemiring K] (uc : UniqueChoice.{0}) :
    (dimension uc).Defined S ↔ ∃ n, S.HasDimension n :=
  ⟨fun h => h.exists_witness, fun h => ⟨h, fun {_ _} a b => a.unique b⟩⟩

/-- If a vector lies outside the span it can be appended. Only
stability of scalar equality at zero is needed at this step. -/
theorem independent_append_of_not_mem [IsField K] (stable : ∀ a : K, ¬ ¬ a = 0 → a = 0)
    (hi : LinearIndependent K xs) (hx : x ∉ span K xs) :
    LinearIndependent K (xs ++ [x]) := by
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
    have hl := IndependentOver.length_le (S := bot K V) (xs := xs ++ [x]) (ys := ys)
      he (fun {_} hv => hgen (hspan hv))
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
  obtain ⟨xs, hx⟩ := extend_basis em h (xs := []) trivial (span_le (by intro _ hv; cases hv))
  exact ⟨xs.length, xs, hx, rfl⟩

end Subspace
end Tsumugi
