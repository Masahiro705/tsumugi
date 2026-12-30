import Tsumugi.Linear.Basis.Append
import Tsumugi.Linear.Basis.Difference
import Tsumugi.Linear.Quotient.Isomorphism
import Tsumugi.Linear.Basis.Comparison

/-!
# Rank and nullity

For an additive group as domain, a kernel basis followed by lifts of an image basis is a basis of the
domain. Only a finite list of lifts is needed, so existential statements
remain in Prop throughout. Neither a section of the map nor a global
choice operation is required.
-/

namespace Tsumugi

universe u v w

variable {K : Type u} {V : Type v} {W : Type w}

namespace LinearMap
open Subspace

variable [Semiring K] [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]
  (f : LinearMap K V W)

theorem lift_list {ys : List W} (h : ∀ y ∈ ys, y ∈ f.range) :
    ∃ zs : List V, zs.map f = ys := by
  induction ys with
  | nil => exact ⟨[], rfl⟩
  | cons y ys ih =>
    obtain ⟨x, hx⟩ := h y (.head _)
    obtain ⟨zs, hz⟩ := ih fun z hmem => h z (.tail _ hmem)
    exact ⟨x :: zs, by rw [List.map_cons, hx, hz]⟩

theorem range_le_span_map {xs : List V} (h : (top K V) ≤ span K xs) :
    f.range ≤ span K (xs.map f) := by
  have hle : span K xs ≤ comap f (span K (xs.map f)) :=
    span_le fun x hx => mem_span K (List.mem_map.mpr ⟨x, hx, rfl⟩)
  rintro _ ⟨x, rfl⟩
  exact hle (h (show x ∈ top K V from trivial))

end LinearMap

namespace Subspace
variable [Semiring K] [AddCommGroup V] [AddCommMonoid W] [Module K V] [Module K W]

theorem comap_adjoin (f : LinearMap K V W) (T : Subspace K W) (x : V) :
    comap f (T.adjoin (f x)) = (comap f T).adjoin x := by
  apply ext
  intro y
  constructor
  · rintro ⟨a, z, hz, e⟩
    refine ⟨a, -(a • x) + y, ?_, ?_⟩
    · change f (-(a • x) + y) ∈ T
      rw [f.map_add, e, ← f.map_smul, ← add_assoc, ← f.map_add, neg_add_cancel, f.map_zero,
        zero_add]
      exact hz
    · rw [← add_assoc, add_neg_cancel, zero_add]
  · exact fun h => adjoin_le (S := comap f T) (T := comap f (T.adjoin (f x)))
      (fun {_} hv => T.le_adjoin _ hv) (T.mem_adjoin _) h

theorem comap_spanFrom (f : LinearMap K V W) (T : Subspace K W) (xs : List V) :
    comap f (T.spanFrom (xs.map f)) = (comap f T).spanFrom xs := by
  induction xs generalizing T with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, spanFrom, spanFrom, ih, comap_adjoin]

theorem independentOver_comap (f : LinearMap K V W) (T : Subspace K W) (xs : List V) :
    (comap f T).IndependentOver xs ↔ T.IndependentOver (xs.map f) := by
  induction xs generalizing T with
  | nil => exact Iff.rfl
  | cons x xs ih =>
    rw [List.map_cons, IndependentOver, IndependentOver, ← comap_adjoin, ih]
    apply and_congr_left
    intro _
    change (∀ a : K, f (a • x) ∈ T → a = 0) ↔ _
    exact ⟨fun h a ha => h a (by rw [f.map_smul]; exact ha),
      fun h a ha => h a (by rw [f.map_smul] at ha; exact ha)⟩

end Subspace

namespace LinearMap

open Subspace

section
variable [Semiring K] [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]
  (f : LinearMap K V W)

/-- Only cancellation on the domain is needed for the lower bound.
Applying f first recovers the coefficients of the lifted vectors. -/
theorem independent_ker_lifts {xs zs : List V} {S : Subspace K V} (hle : S ≤ f.ker)
    (cancel : ∀ x y z : V, x + z = y + z → x = y)
    (hker : S.IsBasis xs) (himg : f.range.IsBasis (zs.map f)) :
    LinearIndependent K (xs ++ zs) := by
  have hz (p : Fin xs.length → K) : f (listCombination xs p) = 0 :=
    hle ((hker.mem_iff_listCombination _).mpr ⟨p,rfl⟩)
  apply (linearIndependent_append_iff K xs zs).mpr
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  change listCombination xs a + listCombination zs b = listCombination xs c + listCombination zs d at e
  have h := congrArg f.toFun e
  rw [f.map_add, f.map_add, hz, hz, zero_add, zero_add] at h
  have eq : b = d := ((f.isBasis_map_iff zs).mp himg).1 h
  subst d
  exact Prod.ext ((linearIndependent_iff_injective_listCombination K xs).mp hker.independent
    (cancel _ _ _ e)) rfl

private theorem mem_lift_span {xs zs : List V} {S : Subspace K V} (hker : S.IsBasis xs)
    (himg : f.range.IsBasis (zs.map f)) (x : V) :
    ∃ y ∈ span K (xs ++ zs), f x = f y ∧ S ≤ span K (xs ++ zs) := by
  obtain ⟨p,hp⟩ := (((f.isBasis_map_iff zs).mp himg).2 (f x)).mp ⟨x,rfl⟩
  refine ⟨_, ?_, hp.symm, ?_⟩
  · have h : span K zs ≤ span K (xs ++ zs) :=
      span_le fun _ hv => mem_span K (List.mem_append.mpr (.inr hv))
    apply h
    have e := span_eq_range K zs.get
    rw [Coordinates.ofFn_get] at e
    rw [e, listCombination_eq_linearCombination]
    exact ⟨p,rfl⟩
  · rw [← hker.spans]
    exact span_le fun _ hv => mem_span K (List.mem_append.mpr (.inl hv))

end

section
variable [CommSemiring K] [NontrivialSemiring K] [AddCommMonoid V] [AddCommMonoid W]
    [Module K V] [Module K W] (f : LinearMap K V W)

/-- The lower bound does not require k-normality. -/
theorem nullity_add_rank_le_of_le_ker {S : Subspace K V} (hle : S ≤ f.ker)
    (cancel : ∀ x y z : V, x + z = y + z → x = y)
    {n k r : Nat} (hn : (top K V).HasDimension n)
    (hk : S.HasDimension k) (hr : f.range.HasDimension r) : k + r ≤ n := by
  obtain ⟨xs,hx,rfl⟩ := hk
  obtain ⟨ys,hy,rfl⟩ := hr
  obtain ⟨zs,rfl⟩ := f.lift_list (ys := ys) fun _ hm => hy.mem hm
  obtain ⟨vs,hv,rfl⟩ := hn
  have h := (f.independent_ker_lifts hle cancel hx hy).length_le (ys := vs)
    (by rw [hv.spans]; exact fun {_} _ => trivial)
  rw [List.length_append] at h
  rwa [List.length_map]

/-- For the converse bound, the congruence gives x+s=y+t with s,t in the
subsemimodule S and y in the span of the lifts. The difference-span lemma compares
lengths without assuming the concatenated family spans the domain. -/
theorem rank_nullity_of_congruence (cancel : ∀ x y z : V, x + z = y + z → x = y)
    {S : Subspace K V} (hle : S ≤ f.ker)
    (hnorm : ∀ ⦃x y⦄, f x = f y → ∃ s t, s ∈ S ∧ t ∈ S ∧ x+s = y+t)
    {n k r : Nat} (hn : (top K V).HasDimension n)
    (hk : S.HasDimension k) (hr : f.range.HasDimension r) : n = k + r := by
  refine Nat.le_antisymm ?_ (f.nullity_add_rank_le_of_le_ker hle cancel hn hk hr)
  obtain ⟨xs,hx,rfl⟩ := hk
  obtain ⟨ys,hy,rfl⟩ := hr
  obtain ⟨zs,rfl⟩ := f.lift_list (ys := ys) fun _ hm => hy.mem hm
  obtain ⟨vs,hv,rfl⟩ := hn
  rw [List.length_map, ← List.length_append]
  apply hv.independent.length_le_of_difference_span cancel
  intro x _
  obtain ⟨y,hy',e,hle⟩ := f.mem_lift_span hx hy x
  obtain ⟨s,t,hs,ht,eq⟩ := hnorm e
  exact ⟨s, hle hs, eq.symm ▸ (span K (xs ++ zs)).add_mem hy' (hle ht)⟩

theorem nullity_add_rank_le (cancel : ∀ x y z : V, x + z = y + z → x = y)
    {n k r : Nat} (hn : (top K V).HasDimension n)
    (hk : f.ker.HasDimension k) (hr : f.range.HasDimension r) : k + r ≤ n :=
  f.nullity_add_rank_le_of_le_ker (fun {_} h => h) cancel hn hk hr

theorem rank_nullity_of_kNormal (cancel : ∀ x y z : V, x + z = y + z → x = y)
    (hnorm : f.IsKNormal) {n k r : Nat} (hn : (top K V).HasDimension n)
    (hk : f.ker.HasDimension k) (hr : f.range.HasDimension r) : n = k + r :=
  f.rank_nullity_of_congruence cancel (fun {_} h => h) hnorm hn hk hr

end

section
variable [Semiring K] [AddCommGroup V] [AddCommMonoid W] [Module K V] [Module K W]
  (f : LinearMap K V W)

theorem basis_of_ker_range {xs zs : List V}
    (hker : f.ker.IsBasis xs) (himg : f.range.IsBasis (zs.map f)) :
    (top K V).IsBasis (xs ++ zs) := by
  constructor
  · exact f.independent_ker_lifts (fun {_} h => h) (fun _ _ _ => add_right_cancel) hker himg
  · change (bot K V).spanFrom (xs ++ zs) = _
    rw [spanFrom_append]
    change (span K xs).spanFrom zs = _
    rw [hker.spans, ker, ← comap_spanFrom]
    change comap f (span K (zs.map f)) = _
    rw [himg.spans]
    exact Subspace.ext fun x => ⟨fun _ => trivial, fun _ => ⟨x, rfl⟩⟩

/-- A finite free kernel and range imply a finite free domain, even over a ring. -/
theorem hasDimension_of_ker_range {k r : Nat} (hk : f.ker.HasDimension k)
    (hr : f.range.HasDimension r) : (top K V).HasDimension (k + r) := by
  obtain ⟨xs, hx, rfl⟩ := hk
  obtain ⟨ys, hy, rfl⟩ := hr
  obtain ⟨zs, rfl⟩ := f.lift_list (ys := ys) fun _ hm => hy.mem hm
  refine ⟨_, f.basis_of_ker_range hx hy, ?_⟩
  rw [List.length_append, List.length_map]

end

section
variable [CommSemiring K] [AddCommGroup V] [AddCommMonoid W] [Module K V] [Module K W]
  (f : LinearMap K V W)

/-- Rank-nullity over a nontrivial commutative semiring when all three
modules are finite free. The kernel and image are not assumed to be
free automatically. No choice or decidability is required. -/
theorem rank_nullity [NontrivialSemiring K] {n k r : Nat} (hn : (top K V).HasDimension n)
    (hk : f.ker.HasDimension k) (hr : f.range.HasDimension r) :
    n = k + r :=
  hn.unique (f.hasDimension_of_ker_range hk hr)

end

variable [CommRing K] [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]
  (f : LinearMap K V W)

/-- With an explicit propositional case split, finite dimensionality
of the domain alone suffices to get both dimensions and the equality. -/
theorem rank_nullity_of_finite [IsField K] (em : EM) {n : Nat} (hn : (top K V).HasDimension n) :
    ∃ k r, f.ker.HasDimension k ∧ f.range.HasDimension r ∧ n = k + r := by
  letI := Module.addCommGroupOfRing K V
  obtain ⟨xs, hx, rfl⟩ := hn
  have h : top K V ≤ span K xs := by rw [hx.spans]; exact fun {_} hv => hv
  obtain ⟨k, hk⟩ := exists_dimension_of_le_span em
    (show f.ker ≤ span K xs from fun {_} _ => h trivial)
  obtain ⟨r, hr⟩ := exists_dimension_of_le_span em (f.range_le_span_map h)
  exact ⟨k, r, hk, hr, f.rank_nullity ⟨xs, hx, rfl⟩ hk hr⟩

end LinearMap
end Tsumugi
