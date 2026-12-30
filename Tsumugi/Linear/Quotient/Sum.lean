import Tsumugi.Linear.Basis.RankNullity

/-!
# Sums, intersections and the dimension formula

Start with a basis of S ∩ T and extend it to one of S. The extra vectors
are independent over T. Consequently a basis of T followed by these
vectors is a basis of S + T. This argument requires no subtraction of
natural numbers and is meaningful even when one of the spaces is zero.
-/

namespace Tsumugi.Subspace
universe u v
variable {K : Type u} {V : Type v}

section
variable [Semiring K] [AddCommMonoid V] [Module K V]

def inter (S T : Subspace K V) : Subspace K V where
  carrier x := x ∈ S ∧ x ∈ T
  zero_mem := ⟨S.zero_mem, T.zero_mem⟩
  add_mem hx hy := ⟨S.add_mem hx.1 hy.1, T.add_mem hx.2 hy.2⟩
  smul_mem a {_} hx := ⟨S.smul_mem a hx.1, T.smul_mem a hx.2⟩

def sum (S T : Subspace K V) : Subspace K V where
  carrier v := ∃ x y, x ∈ S ∧ y ∈ T ∧ x + y = v
  zero_mem := ⟨0, 0, S.zero_mem, T.zero_mem, zero_add _⟩
  add_mem := by
    rintro _ _ ⟨x, y, hx, hy, rfl⟩ ⟨x', y', hx', hy', rfl⟩
    exact ⟨_, _, S.add_mem hx hx', T.add_mem hy hy', add_add_add_comm x x' y y'⟩
  smul_mem := by
    rintro a _ ⟨x, y, hx, hy, rfl⟩
    exact ⟨_, _, S.smul_mem a hx, T.smul_mem a hy, (smul_add a x y).symm⟩

variable (S T U : Subspace K V)

theorem inter_le_left : S.inter T ≤ S := fun {_} h => h.1
theorem inter_le_right : S.inter T ≤ T := fun {_} h => h.2

theorem le_inter_iff : U ≤ S.inter T ↔ U ≤ S ∧ U ≤ T :=
  ⟨fun h => ⟨fun {_} hu => (h hu).1, fun {_} hu => (h hu).2⟩,
    fun h {_} hu => ⟨h.1 hu, h.2 hu⟩⟩

theorem le_sum_left : S ≤ S.sum T := fun {_} h => ⟨_, 0, h, T.zero_mem, add_zero _⟩
theorem le_sum_right : T ≤ S.sum T := fun {_} h => ⟨0, _, S.zero_mem, h, zero_add _⟩

theorem sum_le_iff : S.sum T ≤ U ↔ S ≤ U ∧ T ≤ U := by
  constructor
  · exact fun h => ⟨fun {_} hx => h (S.le_sum_left T hx), fun {_} hx => h (S.le_sum_right T hx)⟩
  · rintro ⟨hs, ht⟩ _ ⟨x, y, hx, hy, rfl⟩
    exact U.add_mem (hs hx) (ht hy)

theorem sum_comm : S.sum T = T.sum S := by
  apply ext
  intro x
  constructor
  · rintro ⟨y, z, hy, hz, rfl⟩
    exact ⟨z, y, hz, hy, add_comm _ _⟩
  · rintro ⟨y, z, hy, hz, rfl⟩
    exact ⟨z, y, hz, hy, add_comm _ _⟩

end

section
variable [CommRing K] [AddCommGroup V] [Module K V] {S T : Subspace K V} {x : V}

/-- Adjoining a vector of S commutes with intersection with S. -/
theorem inter_adjoin (hx : x ∈ S) : S.inter (T.adjoin x) = (S.inter T).adjoin x := by
  apply ext
  intro v
  constructor
  · rintro ⟨hv, a, z, hz, e⟩
    refine ⟨a, z, ⟨?_, hz⟩, e⟩
    rw [e] at hv
    have h := S.add_mem (S.neg_mem (S.smul_mem a hx)) hv
    rwa [neg_add_cancel_left] at h
  · refine fun h => adjoin_le (S := S.inter T) (T := S.inter (T.adjoin x)) (x := x)
      (fun {_} hu => ⟨hu.1, T.le_adjoin x hu.2⟩) ⟨hx, T.mem_adjoin x⟩ h

theorem independentOver_of_inter {xs : List V}
    (h : (S.inter T).IndependentOver xs) (hs : ∀ x ∈ xs, x ∈ S) :
    T.IndependentOver xs := by
  induction xs generalizing T with
  | nil => exact trivial
  | cons x xs ih =>
    have hx := hs x (.head _)
    refine ⟨fun a ha => h.1 a ⟨S.smul_mem a hx, ha⟩, ih ?_ (fun y hy => hs y (.tail _ hy))⟩
    rw [inter_adjoin hx]
    exact h.2

end

variable [CommRing K] [AddCommGroup V] [Module K V] {S T : Subspace K V}

/-- The sum has a basis obtained by adjoining to a T-basis precisely
the vectors added when extending an intersection basis to S. -/
theorem basis_sum {xs ys zs : List V} (hi : (S.inter T).IsBasis zs)
    (hs : S.IsBasis (zs ++ xs)) (ht : T.IsBasis ys) :
    (S.sum T).IsBasis (ys ++ xs) := by
  have hx : ∀ x ∈ xs, x ∈ S := fun _ h => hs.mem (List.mem_append.mpr (.inr h))
  have hind := (independentOver_append.mp hs.independent).2
  change (span K zs).IndependentOver xs at hind
  rw [hi.spans] at hind
  have he (us : List V) : span K (us ++ xs) = (span K us).spanFrom xs :=
    spanFrom_append (bot K V) us xs
  constructor
  · apply independentOver_append.mpr
    refine ⟨ht.independent, ?_⟩
    change (span K ys).IndependentOver xs
    rw [ht.spans]
    exact independentOver_of_inter hind hx
  · rw [he ys, ht.spans]
    have hsx := hs.spans
    rw [he zs, hi.spans] at hsx
    apply ext
    intro v
    constructor
    · exact fun h => spanFrom_le (S.le_sum_right T) (fun x hmem => S.le_sum_left T (hx x hmem)) h
    · have hle : S ≤ T.spanFrom xs := by
        conv => lhs; rw [← hsx]
        exact spanFrom_mono (S.inter_le_right T) xs
      exact fun h => ((sum_le_iff S T _).mpr ⟨hle, T.le_spanFrom xs⟩) h

/-- Grassmann's formula, including existence of both dimensions given
only finite dimensionality of the summands. -/
theorem dimension_sum_inter [IsField K] (em : EM) {s t : Nat} (hs : S.HasDimension s)
    (ht : T.HasDimension t) :
    ∃ d i, (S.sum T).HasDimension d ∧ (S.inter T).HasDimension i ∧ d + i = s + t := by
  obtain ⟨us, hu, rfl⟩ := hs
  obtain ⟨ys, hy, rfl⟩ := ht
  have hgen : S ≤ span K us := by rw [hu.spans]; exact fun {_} h => h
  obtain ⟨_, zs, hz, rfl⟩ := exists_dimension_of_le_span em
    (show S.inter T ≤ span K us from fun {_} h => hgen h.1)
  have hsub : span K zs ≤ S := by
    rw [hz.spans]
    exact S.inter_le_left T
  obtain ⟨xs, hx⟩ := extend_basis em hgen hz.independent hsub
  refine ⟨_, _, ⟨_, basis_sum hz hx hy, rfl⟩, ⟨zs, hz, rfl⟩, ?_⟩
  rw [hu.length_eq hx, List.length_append, List.length_append, Nat.add_comm _ zs.length,
    Nat.add_comm ys.length, Nat.add_assoc]

end Tsumugi.Subspace
