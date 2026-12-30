import Tsumugi.Linear.Basis.Dimension

/-!
# Rank and nullity

A kernel basis followed by lifts of an image basis is a basis of the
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
variable [Semiring K] [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]

theorem comap_adjoin (f : LinearMap K V W) (T : Subspace K W) (x : V) :
    comap f (T.adjoin (f x)) = (comap f T).adjoin x := by
  apply ext
  intro y
  constructor
  · rintro ⟨a, z, hz, e⟩
    refine ⟨a, -(a • x) + y, ?_, ?_⟩
    · change f (-(a • x) + y) ∈ T
      rw [f.map_add, f.map_neg, f.map_smul, e, neg_add_cancel_left]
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

variable [CommRing K] [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
  (f : LinearMap K V W)

theorem basis_of_ker_range {xs zs : List V}
    (hker : f.ker.IsBasis xs) (himg : f.range.IsBasis (zs.map f)) :
    (top K V).IsBasis (xs ++ zs) := by
  constructor
  · apply independentOver_append.mpr
    refine ⟨hker.independent, ?_⟩
    change (span K xs).IndependentOver zs
    rw [hker.spans]
    exact (independentOver_comap f (bot K W) zs).mpr himg.independent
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

/-- Rank-nullity over a nontrivial commutative ring when all three
modules are finite free. The kernel and image are not assumed to be
free automatically. No choice or decidability is required. -/
theorem rank_nullity [NontrivialSemiring K] {n k r : Nat} (hn : (top K V).HasDimension n)
    (hk : f.ker.HasDimension k) (hr : f.range.HasDimension r) :
    n = k + r :=
  hn.unique (f.hasDimension_of_ker_range hk hr)

/-- With an explicit propositional case split, finite dimensionality
of the domain alone suffices to get both dimensions and the equality. -/
theorem rank_nullity_of_finite [IsField K] (em : EM) {n : Nat} (hn : (top K V).HasDimension n) :
    ∃ k r, f.ker.HasDimension k ∧ f.range.HasDimension r ∧ n = k + r := by
  obtain ⟨xs, hx, rfl⟩ := hn
  have h : top K V ≤ span K xs := by rw [hx.spans]; exact fun {_} hv => hv
  obtain ⟨k, hk⟩ := exists_dimension_of_le_span em
    (show f.ker ≤ span K xs from fun {_} _ => h trivial)
  obtain ⟨r, hr⟩ := exists_dimension_of_le_span em (f.range_le_span_map h)
  exact ⟨k, r, hk, hr, f.rank_nullity ⟨xs, hx, rfl⟩ hk hr⟩

/-- Equal finite dimensions make injectivity equivalent to surjectivity.
The two spaces and their universes need not coincide. -/
theorem injective_iff_surjective_of_dimension_eq [IsField K] (em : EM) {n : Nat}
    (hv : (top K V).HasDimension n) (hw : (top K W).HasDimension n) :
    Function.Injective f ↔ Function.Surjective f := by
  rw [f.injective_iff_ker_eq_bot, f.surjective_iff_range_eq_top]
  obtain ⟨k, r, hk, hr, e⟩ := f.rank_nullity_of_finite em hv
  constructor
  · intro he
    have hk0 := hk.unique (hasDimension_zero_iff.mpr he)
    rw [hk0, Nat.zero_add] at e
    obtain ⟨xs, hx, hl⟩ := hr
    obtain ⟨ys, hy, hly⟩ := hw
    have hgen : top K W ≤ span K ys := by rw [hy.spans]; exact fun {_} h => h
    obtain ⟨zs, hz⟩ := extend_basis em hgen hx.independent (fun {_} _ => trivial)
    have hlen := (hz.length_eq hy).trans hly
    rw [List.length_append, hl, e] at hlen
    have hnil : zs = [] := List.length_eq_zero_iff.mp (Nat.add_left_cancel hlen)
    rw [hnil, List.append_nil] at hz
    exact hx.spans.symm.trans hz.spans
  · intro he
    rw [he] at hr
    have hrn := hr.unique hw
    rw [hrn] at e
    have hk0 : k = 0 := Nat.add_right_cancel (e.symm.trans (Nat.zero_add n).symm)
    rw [hk0] at hk
    exact hasDimension_zero_iff.mp hk

end LinearMap
end Tsumugi
