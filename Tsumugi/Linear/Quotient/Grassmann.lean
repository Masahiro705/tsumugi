import Tsumugi.Linear.Basis.Append
import Tsumugi.Linear.Quotient.Sum
import Tsumugi.Linear.Quotient.Product

/-!
# Grassmann's identity without excluded middle

Over a semiring the addition map tests uniqueness of decompositions.
Cancellation gives Grassmann's inequality via a graph of the addition
map. Equality follows if the congruence of T restricts on S to that
of the intersection. Over rings the restriction holds automatically.
-/

namespace Tsumugi.Subspace
universe u v

variable {K : Type u} {V : Type v}

section
variable [Semiring K] [AddCommMonoid V] [Module K V] (S T : Subspace K V)

def addition : LinearMap K (S.Space × T.Space) V where
  toFun p := p.1.val + p.2.val
  map_add p q := add_add_add_comm p.1.val q.1.val p.2.val q.2.val
  map_smul a p := (smul_add a p.1.val p.2.val).symm

theorem range_addition : (S.addition T).range = S.sum T := by
  apply ext
  intro v
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, _, p.1.property, p.2.property, rfl⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩

/-- Over a semiring, uniqueness of decompositions implies trivial
intersection. Trivial intersection alone need not imply uniqueness. -/
theorem inter_eq_bot_of_addition_injective (hi : Function.Injective (S.addition T)) :
    S.inter T = bot K V := by
  apply ext
  intro x
  constructor
  · intro hx
    have he : (⟨x, hx.1⟩, (0 : T.Space)) = ((0 : S.Space), ⟨x, hx.2⟩) :=
      hi ((add_zero x).trans (zero_add x).symm)
    exact congrArg (fun p : S.Space × T.Space => p.1.val) he
  · intro hx
    rw [show x = 0 from hx]
    exact (S.inter T).zero_mem

/-- The congruence hypothesis replaces subtraction: equal sums force
the first summands to be congruent modulo the intersection. -/
theorem addition_injective_iff_of_congruence
    (cancel : ∀ x y z : V, x + z = y + z → x = y)
    (compat : ∀ x y, x ∈ S → y ∈ S → T.coset x = T.coset y →
      (S.inter T).coset x = (S.inter T).coset y) :
    Function.Injective (S.addition T) ↔ S.inter T = bot K V := by
  refine ⟨S.inter_eq_bot_of_addition_injective T, ?_⟩
  intro hi p q he
  have h := compat _ _ p.1.property q.1.property
    ((T.coset_eq_iff_add _ _).mpr ⟨_, _, p.2.property, q.2.property, he⟩)
  obtain ⟨a, b, ha, hb, e⟩ := ((S.inter T).coset_eq_iff_add _ _).mp h
  rw [hi] at ha hb
  rw [show a = 0 from ha, show b = 0 from hb, add_zero, add_zero] at e
  change p.1.val + p.2.val = q.1.val + q.2.val at he
  rw [e, add_comm q.1.val, add_comm q.1.val] at he
  exact Prod.ext (Subtype.ext e) (Subtype.ext (cancel _ _ _ he))

theorem addition_bijective_iff_unique :
    Function.Injective (S.addition T) ∧ Function.Surjective (S.addition T) ↔
      ∀ v : V, HasUnique (fun p : S.Space × T.Space => p.1.val + p.2.val = v) := by
  constructor
  · exact fun h v => (S.addition T).unique_preimage_of_bijective h.1 h.2 v
  · intro h
    exact ⟨fun {p q} e => (h (S.addition T q)).unique e rfl,
      fun v => (h v).exists_witness⟩

end

section Append
variable [Semiring K] [AddCommMonoid V] [Module K V] {S T : Subspace K V}
  {xs ys : List V}

/-- Concatenating two bases gives a basis for their sum precisely when
the summands of each vector are unique. No cancellation is presumed. -/
theorem IsBasis.append_iff (hs : S.IsBasis xs) (ht : T.IsBasis ys) :
    (S.sum T).IsBasis (xs ++ ys) ↔ Function.Injective (S.addition T) := by
  constructor
  · intro hb p q e
    obtain ⟨a, ha⟩ := (hs.mem_iff_listCombination _).mp p.1.property
    obtain ⟨b, hb'⟩ := (ht.mem_iff_listCombination _).mp p.2.property
    obtain ⟨c, hc⟩ := (hs.mem_iff_listCombination _).mp q.1.property
    obtain ⟨d, hd⟩ := (ht.mem_iff_listCombination _).mp q.2.property
    have he : (a, b) = (c, d) := (linearIndependent_append_iff K xs ys).mp hb.independent
      (show listCombination xs a + listCombination ys b =
        listCombination xs c + listCombination ys d by rw [ha, hb', hc, hd]; exact e)
    cases he
    exact Prod.ext (Subtype.ext (ha.symm.trans hc)) (Subtype.ext (hb'.symm.trans hd))
  · intro hi
    refine ⟨(linearIndependent_append_iff K xs ys).mpr ?_, by rw [span_append, hs.spans, ht.spans]⟩
    let u (a : Fin xs.length → K) : S.Space :=
      ⟨_, (hs.mem_iff_listCombination _).mpr ⟨a, rfl⟩⟩
    let v (b : Fin ys.length → K) : T.Space :=
      ⟨_, (ht.mem_iff_listCombination _).mpr ⟨b, rfl⟩⟩
    intro p q e
    have he : (u p.1, v p.2) = (u q.1, v q.2) := hi e
    exact Prod.ext ((linearIndependent_iff_injective_listCombination K xs).mp hs.independent
      (congrArg (fun z : S.Space × T.Space => z.1.val) he))
      ((linearIndependent_iff_injective_listCombination K ys).mp ht.independent
        (congrArg (fun z : S.Space × T.Space => z.2.val) he))

/-- The exact extra condition in the semiring version of basis_sum:
the new part of the S-basis must add uniquely to T. -/
theorem basis_sum_iff {zs : List V} (hi : (S.inter T).IsBasis zs)
    (hs : S.IsBasis (zs ++ xs)) (ht : T.IsBasis ys) :
    (S.sum T).IsBasis (ys ++ xs) ↔ Function.Injective (T.addition (span K xs)) := by
  have hx : (span K xs).IsBasis xs := by
    refine ⟨(linearIndependent_iff_injective_listCombination K _).mpr ?_, rfl⟩
    intro a b e
    have h : ((0 : Fin zs.length → K), a) = (0, b) :=
      (linearIndependent_append_iff K zs xs).mp hs.independent
        (congrArg (listCombination zs (0 : Fin zs.length → K) + ·) e)
    exact congrArg Prod.snd h
  have he := span_sum hi.spans hs.spans ht.spans
  rw [span_append, ht.spans] at he
  rw [← he]
  exact ht.append_iff hx

end Append

/-- The dimension formula for a direct sum requires no dimension
comparison or nontriviality of the scalar semiring. -/
theorem dimension_sum_of_addition_injective [Semiring K] [AddCommMonoid V] [Module K V]
    {S T : Subspace K V} {s t : Nat} (hs : S.HasDimension s) (ht : T.HasDimension t)
    (hi : Function.Injective (S.addition T)) : (S.sum T).HasDimension (s + t) := by
  rw [← S.range_addition T, (S.addition T).dimension_range_of_injective hi]
  exact dimension_prod (S.dimension_space_iff.mpr hs) (T.dimension_space_iff.mpr ht)

/-- For arbitrary sums of finite free semimodules, generating sets
still give an upper bound whenever the sum has a basis. -/
theorem dimension_sum_le [CommSemiring K] [NontrivialSemiring K] [AddCommMonoid V] [Module K V]
    {S T : Subspace K V} {s t d : Nat} (hs : S.HasDimension s) (ht : T.HasDimension t)
    (hd : (S.sum T).HasDimension d) : d ≤ s + t := by
  rw [← S.range_addition T] at hd
  exact (S.addition T).dimension_range_le
    (dimension_prod (S.dimension_space_iff.mpr hs) (T.dimension_space_iff.mpr ht)) hd

section Cancellation
variable [CommSemiring K] [NontrivialSemiring K] [AddCommMonoid V] [Module K V]
  {S T : Subspace K V} {s t d i : Nat}

/-- Embed S × T by (x,y) ↦ (x+y,x). For z in the intersection, the
vertical vector (0,z) is a difference of (z,z) and (z,0). Lift the
basis of the sum to the graph, and append it to the vertical basis. -/
private theorem dimension_sum_inter_bounds
    (cancel : ∀ x y z : V, x + z = y + z → x = y)
    (hs : S.HasDimension s) (ht : T.HasDimension t)
    (hd : (S.sum T).HasDimension d) (hi : (S.inter T).HasDimension i) :
    d + i ≤ s + t ∧ ((∀ x y, x ∈ S → y ∈ S → T.coset x = T.coset y →
      (S.inter T).coset x = (S.inter T).coset y) → s + t ≤ d + i) := by
  let D := (S.sum T).Space
  let g : LinearMap K (S.Space × T.Space) (D × V) :=
    { toFun := fun p => (⟨p.1.val + p.2.val, ⟨_, _, p.1.property, p.2.property, rfl⟩⟩, p.1.val)
      map_add := fun p q => Prod.ext (Subtype.ext ((S.addition T).map_add p q)) rfl
      map_smul := fun a p => Prod.ext (Subtype.ext ((S.addition T).map_smul a p)) rfl }
  let f := LinearMap.fst K D V
  let j := (LinearMap.inr K D V).comp (S.inter T).inclusion
  have hgi : Function.Injective g := by
    intro p q e
    have hx : p.1.val = q.1.val := congrArg Prod.snd e
    have h : p.1.val + p.2.val = q.1.val + q.2.val :=
      congrArg (fun z : D × V => z.1.val) e
    rw [hx, add_comm q.1.val, add_comm q.1.val] at h
    exact Prod.ext (Subtype.ext hx) (Subtype.ext (cancel _ _ _ h))
  have hji : Function.Injective j := fun _ _ e => Subtype.ext (congrArg Prod.snd e)
  have hcancel (x y z : D × V) (e : x + z = y + z) : x = y :=
    Prod.ext (Subtype.ext (cancel _ _ _ (congrArg (fun a : D × V => a.1.val) e)))
      (cancel _ _ _ (congrArg Prod.snd e))
  obtain ⟨us, hu, eu⟩ := (g.dimension_range_of_injective hgi).mpr
    (dimension_prod (S.dimension_space_iff.mpr hs) (T.dimension_space_iff.mpr ht))
  obtain ⟨xs, hx, ex⟩ := (j.dimension_range_of_injective hji).mpr
    ((S.inter T).dimension_space_iff.mpr hi)
  obtain ⟨ds, hds, ed⟩ := (S.sum T).dimension_space_iff.mpr hd
  have hsurj (w : D) : w ∈ (f.comp g).range := by
    obtain ⟨x, y, hx, hy, he⟩ := w.property
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext he⟩
  obtain ⟨ps, rfl⟩ := (f.comp g).lift_list (ys := ds) fun v _ => hsurj v
  let zs := ps.map g
  have hz : f.range.IsBasis (zs.map f) := by
    rw [f.surjective_iff_range_eq_top.mp (fun w => ⟨(w, 0), rfl⟩)]
    unfold zs
    rw [List.map_map]
    exact hds
  have hle : span K zs ≤ g.range := by
    apply span_le
    intro z hm
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hm
    exact ⟨p, rfl⟩
  have hj : j.range ≤ f.ker := by rintro _ ⟨a, rfl⟩; rfl
  have length : d + i = (xs ++ zs).length := by
    rw [List.length_append, ex, Nat.add_comm]
    unfold zs
    rw [List.length_map]
    rw [List.length_map] at ed
    rw [ed]
  rw [length, ← eu]
  constructor
  · apply (f.independent_ker_lifts hj hcancel hx hz).length_le_of_difference_span hcancel
    intro z hm
    rw [hu.spans]
    cases List.mem_append.mp hm with
    | inl h =>
      obtain ⟨a, rfl⟩ := hx.mem h
      let x : S.Space := ⟨a.val, a.property.1⟩
      let y : T.Space := ⟨a.val, a.property.2⟩
      refine ⟨g (0, y), ⟨_, rfl⟩, (x, 0), Prod.ext (Subtype.ext ?_) ?_⟩
      · change a.val + 0 = 0 + (0 + a.val)
        rw [zero_add, zero_add, add_zero]
      · exact (add_zero a.val).symm
    | inr h => exact ⟨0, g.range.zero_mem, by rw [add_zero]; exact hle (mem_span K h)⟩
  · intro compat
    apply hu.independent.length_le_of_difference_span hcancel
    intro z hm
    obtain ⟨p, rfl⟩ := hu.mem hm
    have hw : f (g p) ∈ span K (zs.map f) := by rw [hz.spans]; exact ⟨_, rfl⟩
    rw [f.span_map] at hw
    obtain ⟨v, hv, he⟩ := hw
    obtain ⟨q, rfl⟩ := hle hv
    have e : p.1.val + p.2.val = q.1.val + q.2.val :=
      congrArg (fun w : D => w.val) he.symm
    have h := compat _ _ p.1.property q.1.property
      ((T.coset_eq_iff_add _ _).mpr ⟨_, _, p.2.property, q.2.property, e⟩)
    obtain ⟨a, b, ha, hb, hab⟩ := ((S.inter T).coset_eq_iff_add _ _).mp h
    have hsum : g p + j ⟨a, ha⟩ = g q + j ⟨b, hb⟩ :=
      Prod.ext (congrArg (· + (0 : D)) he.symm) hab
    rw [span_append, hx.spans]
    refine ⟨j ⟨a, ha⟩, le_sum_left _ _ ⟨_, rfl⟩, ?_⟩
    rw [hsum]
    exact ⟨_, _, ⟨⟨b, hb⟩, rfl⟩, hv, add_comm _ _⟩

/-- Grassmann's inequality over a cancellative semimodule. -/
theorem dimension_sum_inter_le (cancel : ∀ x y z : V, x + z = y + z → x = y)
    (hs : S.HasDimension s) (ht : T.HasDimension t)
    (hd : (S.sum T).HasDimension d) (hi : (S.inter T).HasDimension i) :
    d + i ≤ s + t :=
  (dimension_sum_inter_bounds cancel hs ht hd hi).1

/-- Equality holds when the congruence of T restricted to S is generated
by the intersection. This is automatic for modules over a ring. -/
theorem dimension_sum_inter_eq_of_congruence
    (cancel : ∀ x y z : V, x + z = y + z → x = y)
    (compat : ∀ x y, x ∈ S → y ∈ S → T.coset x = T.coset y →
      (S.inter T).coset x = (S.inter T).coset y)
    (hs : S.HasDimension s) (ht : T.HasDimension t)
    (hd : (S.sum T).HasDimension d) (hi : (S.inter T).HasDimension i) :
    d + i = s + t := by
  obtain ⟨le, ge⟩ := dimension_sum_inter_bounds cancel hs ht hd hi
  exact Nat.le_antisymm le (ge compat)

end Cancellation

section
variable [Semiring K] [AddCommGroup V] [Module K V] (S T : Subspace K V)

/-- Only the second subsemimodule needs to contain the negatives
of its elements. The first can be arbitrary. -/
def antiDiagonalOfSubtractive (ht : T.Subtractive) :
    LinearMap K (S.inter T).Space (S.Space × T.Space) where
  toFun x := (⟨x.val, x.property.1⟩, ⟨-x.val, T.subtractive_iff_neg_mem.mp ht x.property.2⟩)
  map_add x y := Prod.ext (Subtype.ext rfl) (Subtype.ext (neg_add x.val y.val))
  map_smul a x := Prod.ext (Subtype.ext rfl) (Subtype.ext (smul_neg a x.val).symm)

theorem antiDiagonalOfSubtractive_injective (ht : T.Subtractive) :
    Function.Injective (S.antiDiagonalOfSubtractive T ht) :=
  fun _ _ e => Subtype.ext (congrArg (fun p : S.Space × T.Space => p.1.val) e)

theorem ker_addition_of_subtractive (ht : T.Subtractive) :
    (S.addition T).ker = (S.antiDiagonalOfSubtractive T ht).range := by
  apply ext
  intro p
  constructor
  · intro hp
    have h : -p.1.val = p.2.val := neg_eq_of_add_eq_zero hp
    have hx : p.1.val ∈ T := by
      have g := T.subtractive_iff_neg_mem.mp ht p.2.property
      rwa [← h, neg_neg] at g
    exact ⟨⟨p.1.val, p.1.property, hx⟩, Prod.ext (Subtype.ext rfl) (Subtype.ext h)⟩
  · rintro ⟨x, rfl⟩
    exact add_neg_cancel x.val

end

section
variable [CommRing K] [AddCommGroup V] [Module K V] (S T : Subspace K V)

/-- The embedding of the intersection into the kernel of addition. -/
def antiDiagonal : LinearMap K (S.inter T).Space (S.Space × T.Space) :=
  S.antiDiagonalOfSubtractive T T.subtractive

theorem antiDiagonal_injective : Function.Injective (S.antiDiagonal T) :=
  S.antiDiagonalOfSubtractive_injective T T.subtractive

theorem ker_addition : (S.addition T).ker = (S.antiDiagonal T).range :=
  S.ker_addition_of_subtractive T T.subtractive

end

section
variable [CommRing K] [AddCommMonoid V] [Module K V] (S T : Subspace K V)

/-- On a module over a ring the congruence of T restricts on S to
the congruence of the intersection. -/
theorem coset_inter_of_coset (x y : V) (hx : x ∈ S) (hy : y ∈ S)
    (h : T.coset x = T.coset y) : (S.inter T).coset x = (S.inter T).coset y := by
  letI := Module.addCommGroupOfRing K V
  exact ((S.inter T).coset_eq_iff x y).mpr
    ⟨S.add_mem hx (S.neg_mem hy), (T.coset_eq_iff x y).mp h⟩

/-- A direct sum is characterized by uniqueness of decompositions. -/
theorem addition_injective_iff :
    Function.Injective (S.addition T) ↔ S.inter T = bot K V := by
  letI := Module.addCommGroupOfRing K V
  exact S.addition_injective_iff_of_congruence T (fun _ _ _ => add_right_cancel)
    (S.coset_inter_of_coset T)

/-- The internal direct sum fills V exactly when every vector admits
one and only one decomposition. -/
theorem complementary_iff_unique :
    S.inter T = bot K V ∧ S.sum T = top K V ↔
      ∀ v : V, HasUnique (fun p : S.Space × T.Space => p.1.val + p.2.val = v) := by
  rw [← S.addition_injective_iff T, ← S.range_addition T,
    ← (S.addition T).surjective_iff_range_eq_top]
  exact S.addition_bijective_iff_unique T

end

variable [CommRing K] [AddCommMonoid V] [Module K V] {S T : Subspace K V}

theorem dimension_sum_inter_eq [NontrivialSemiring K] {s t d i : Nat}
    (hs : S.HasDimension s) (ht : T.HasDimension t)
    (hd : (S.sum T).HasDimension d) (hi : (S.inter T).HasDimension i) :
    d + i = s + t := by
  letI := Module.addCommGroupOfRing K V
  exact dimension_sum_inter_eq_of_congruence (fun _ _ _ => add_right_cancel)
    (S.coset_inter_of_coset T) hs ht hd hi

end Tsumugi.Subspace
