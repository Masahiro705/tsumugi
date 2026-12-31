import Tsumugi.Linear.Basis.Coordinates
import Tsumugi.Linear.Solve

/-!
# Computing finite basis coordinates

A finite basis gives unique coefficients as a proposition over a semiring.
For a coordinate space over a field with decidable equality, elimination
finds those coefficients without invoking unique choice. The optional API
reports a vector outside the subspace as none, not as zero coordinates.
-/
namespace Tsumugi.Subspace.IsBasis
universe u
variable {K : Type u} {m n : Nat} {b : Fin n → Fin m → K}

private theorem act_combination [CommSemiring K] (c : Fin n → K) :
    (Matrix.ofLinearMap (linearCombination K b)).act c = linearCombination K b c := by
  change (Matrix.ofLinearMap (linearCombination K b)).toLinearMap c = _
  rw [Matrix.toLinearMap_ofLinearMap]

variable [Field K] [DecidableEq K] {S : Subspace K (Fin m → K)}

/-- Compute coordinates only for a proved basis; unlike a general solver,
the result identifies the unique coefficient tuple. -/
def coordinates? (_h : S.IsBasis (List.ofFn b)) (x : Fin m → K) : Option (Fin n → K) :=
  (Matrix.ofLinearMap (linearCombination K b)).solve? x

theorem coordinates?_eq_some_iff (h : S.IsBasis (List.ofFn b)) (x : Fin m → K)
    (c : Fin n → K) : h.coordinates? x = some c ↔ linearCombination K b c = x := by
  constructor
  · intro e
    have q := Matrix.solve?_sound e
    rw [act_combination] at q
    exact q
  · intro hc
    cases e : h.coordinates? x with
    | none =>
      have hn := (Matrix.solve?_eq_none_iff (Matrix.ofLinearMap (linearCombination K b)) x).mp e
      exact False.elim (hn ⟨c, (act_combination c).trans hc⟩)
    | some d =>
      have hd := Matrix.solve?_sound e
      rw [act_combination] at hd
      exact congrArg some ((isBasis_ofFn_iff.mp h).1 (hd.trans hc.symm))

theorem coordinates?_eq_none_iff (h : S.IsBasis (List.ofFn b)) (x : Fin m → K) :
    h.coordinates? x = none ↔ x ∉ S := by
  rw [coordinates?, Matrix.solve?_eq_none_iff, ← (isBasis_ofFn_iff.mp h).2]
  constructor
  · intro hn hx
    obtain ⟨c,hc⟩ := hx
    exact hn ⟨c,(act_combination c).trans hc⟩
  · intro hn hx
    obtain ⟨c,hc⟩ := hx
    exact hn ⟨c,(act_combination c).symm.trans hc⟩

theorem coordinates?_isSome_iff (h : S.IsBasis (List.ofFn b)) (x : Fin m → K) :
    (h.coordinates? x).isSome ↔ x ∈ S := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨c,e⟩
    rw [← (isBasis_ofFn_iff.mp h).2]
    exact ⟨c,(h.coordinates?_eq_some_iff x c).mp e⟩
  · intro hx
    obtain ⟨c,e⟩ := (h.uniqueCoordinates hx).exists_witness
    exact ⟨c,(h.coordinates?_eq_some_iff x c).mpr e⟩

/-- A domain witness makes the optional result a certified value without
introducing a fallback or a selector. -/
def computedCoordinates (h : S.IsBasis (List.ofFn b)) :
    PartialMap (Fin m → K) (Fin n → K) where
  Defined x := x ∈ S
  eval x hx := (h.coordinates? x).get (Option.ne_none_iff_isSome.mp
    (fun e => (h.coordinates?_eq_none_iff x).mp e hx))

theorem computedCoordinates_graph (h : S.IsBasis (List.ofFn b)) (x : Fin m → K)
    (c : Fin n → K) : (h.computedCoordinates).Graph x c ↔ linearCombination K b c = x := by
  constructor
  · rintro ⟨hx,rfl⟩
    exact (h.coordinates?_eq_some_iff x _).mp (Option.eq_some_of_isSome _)
  · intro e
    have hx : x ∈ S := by
      rw [← (isBasis_ofFn_iff.mp h).2]
      exact ⟨c,e⟩
    exact ⟨hx,Option.get_of_eq_some _ ((h.coordinates?_eq_some_iff x c).mpr e)⟩

theorem computedCoordinates_agrees (h : S.IsBasis (List.ofFn b)) (uc : UniqueChoice.{u})
    (x : Fin m → K) (c : Fin n → K) :
    (h.computedCoordinates).Graph x c ↔ (h.coordinates uc).Graph x c :=
  (h.computedCoordinates_graph x c).trans (h.coordinates_graph uc x c).symm

end Tsumugi.Subspace.IsBasis
