import Tsumugi.RCLike.Intrinsic

/-!
# Independence of the scalar model requirements and the zero ring

Use the same two-element ring for the two tests. A basis of square roots
can fail the mixed-product test. Conversely a basis passing the mixed
test can fail normalization. In both examples we rule out all other bases.
-/

namespace TsumugiTest.DirectionExamples
open Tsumugi Tsumugi.RCLike Tsumugi.Coordinates

@[instance_reducible] def boolRing : CommRing Bool where
  zero := false
  one := true
  add := Bool.xor
  neg := id
  mul := Bool.and
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  neg_add_cancel := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_add := by decide
  add_mul := by decide
  zero_mul := by decide
  mul_zero := by decide
  mul_comm := by decide

attribute [local instance] boolRing

private abbrev A := AdjoinI Bool
private abbrev D := AdjoinI A
private def i : D := AdjoinI.ofScalar AdjoinI.i
private def j : D := AdjoinI.i
private def s : ScalarMap Bool D where
  toFun a := AdjoinI.ofScalar (AdjoinI.ofScalar a)
  map_add a b := by cases a <;> cases b <;> rfl
  map_mul a b := by cases a <;> cases b <;> rfl
  map_one := rfl

private theorem expand (a b c d : Bool) :
    s a * 1 + (s b * i + (s c * j + (s d * (i*j) + 0))) = ⟨⟨a,b⟩,⟨c,d⟩⟩ := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem four : s.HasBasis [i, j, i*j] := by
  letI := s.module
  constructor
  · rintro p q x y hx hy h
    rw [show x = 0 from hx, show y = 0 from hy, add_zero, add_zero] at h
    have ev (t : Fin 4 → Bool) :
        listCombination [1, i, j, i*j] t =
          ⟨⟨t first,t first.succ⟩,⟨t first.succ.succ,t first.succ.succ.succ⟩⟩ := expand _ _ _ _
    rw [ev, ev] at h
    have r := congrArg AdjoinI.re h
    have m := congrArg AdjoinI.im h
    exact splitFin (congrArg AdjoinI.re r) (splitFin (congrArg AdjoinI.im r)
      (splitFin (congrArg AdjoinI.re m) (splitFin (congrArg AdjoinI.im m) (fun z => Fin.elim0 z))))
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    refine ⟨d, _, ⟨c, _, ⟨b, _, ⟨a, 0, rfl, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- In F₂[i][j], all three directions square to −1, but ij is not a scalar. -/
theorem mixed_product_needed :
    s.HasBasis [i, j, i*j] ∧
    (∀ e ∈ [i, j, i*j], e*e = -1) ∧
    ¬ [i,j,i*j].Pairwise (fun e v => ∃ a, s a = v*e) := by
  refine ⟨four, ?_, ?_⟩
  · exact List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_cons.mpr ⟨rfl,
      List.forall_mem_cons.mpr ⟨rfl, List.forall_mem_nil _⟩⟩⟩
  · intro mixed
    obtain ⟨a, ha⟩ := (List.pairwise_cons.mp mixed).1 j (.head _)
    cases a <;> contradiction

/-- Both i and j would have to be the same generator up to a scalar translation.
No change of basis can remove the obstruction in this example. -/
theorem four_not_classified : ¬ IsRCLike s := by
  intro h
  rcases IsRCLike.classification.mp h with hr | ⟨k,_,hk⟩
  · obtain ⟨a,ha⟩ := (hr i).exists_witness
    cases a <;> contradiction
  · have test (x : D) (hx : ∀ a, s a ≠ x) : k.im = x.im := by
      obtain ⟨⟨a,b⟩,e⟩ := (hk x).exists_witness
      change s a + s b * k = x at e
      cases b
      · rw [show s false = 0 from rfl, zero_mul, add_zero] at e
        exact False.elim (hx a e)
      rw [show s true = 1 from rfl, one_mul] at e
      exact (zero_add _).symm.trans (congrArg AdjoinI.im e)
    exact (by decide : i.im ≠ j.im) ((test i (by decide)).symm.trans (test j (by decide)))

private abbrev B := Bool × Bool

local instance : CommRing B where
  zero := (0,0)
  one := (1,1)
  neg x := (-x.1,-x.2)
  add x y := (x.1+y.1,x.2+y.2)
  mul x y := (x.1*y.1,x.2*y.2)
  add_assoc x y z := Prod.ext (add_assoc x.1 y.1 z.1) (add_assoc x.2 y.2 z.2)
  add_comm x y := Prod.ext (add_comm x.1 y.1) (add_comm x.2 y.2)
  zero_add x := Prod.ext (zero_add x.1) (zero_add x.2)
  neg_add_cancel x := Prod.ext (neg_add_cancel x.1) (neg_add_cancel x.2)
  mul_assoc x y z := Prod.ext (mul_assoc x.1 y.1 z.1) (mul_assoc x.2 y.2 z.2)
  one_mul x := Prod.ext (one_mul x.1) (one_mul x.2)
  mul_one x := Prod.ext (mul_one x.1) (mul_one x.2)
  mul_add x y z := Prod.ext (mul_add x.1 y.1 z.1) (mul_add x.2 y.2 z.2)
  add_mul x y z := Prod.ext (add_mul x.1 y.1 z.1) (add_mul x.2 y.2 z.2)
  zero_mul x := Prod.ext (zero_mul x.1) (zero_mul x.2)
  mul_zero x := Prod.ext (mul_zero x.1) (mul_zero x.2)
  mul_comm x y := Prod.ext (mul_comm x.1 y.1) (mul_comm x.2 y.2)

private def t : ScalarMap Bool B where
  toFun a := (a,a)
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_one := rfl

private def w : B := (0,1)

/-- In F₂ × F₂ over the diagonal copy of F₂, (1,w) is a basis and
there are no distinct positions to test in [w]. Every element is idempotent,
so a square root of −1 would itself be a scalar. -/
theorem normalization_needed :
    t.HasBasis [w] ∧ [w].Pairwise (fun e v => ∃ a, t a = v*e) ∧ ¬ IsRCLike t := by
  refine ⟨ScalarMap.hasBasis_singleton_iff.mpr ?_, .cons (fun _ h => nomatch h) .nil, ?_⟩
  · let read : B → A := fun x => ⟨x.1,x.1+x.2⟩
    have inv (p : A) : read (t.eval w p) = p := by
      rcases p with ⟨a,b⟩
      cases a <;> cases b <;> rfl
    rintro ⟨a,b⟩
    refine ⟨⟨read (a,b), ?_⟩, fun {p q} hp hq =>
      (inv p).symm.trans ((congrArg read (hp.trans hq.symm)).trans (inv q))⟩
    cases a <;> cases b <;> rfl
  · intro h
    rcases IsRCLike.classification.mp h with hr | ⟨k,sq,hk⟩
    · obtain ⟨a,ha⟩ := (hr w).exists_witness
      cases a <;> contradiction
    have idem : k*k = k := by
      rcases k with ⟨a,b⟩
      cases a <;> cases b <;> rfl
    obtain ⟨⟨a,b⟩,e⟩ := (hk w).exists_witness
    rw [idem.symm.trans sq] at e
    cases a <;> cases b <;> contradiction

/-- The empty direction list satisfies both product conditions. The
diagonal copy of F₂ is faithful, but it does not span the product. -/
theorem spanning_needed :
    (letI := t.module; LinearIndependent Bool [(1 : B)]) ∧ ¬ IsRCLike t := by
  letI := t.module
  refine ⟨independent_singleton _ ?_, normalization_needed.2.2⟩
  intro a b e
  change t a * 1 = t b * 1 at e
  rw [mul_one, mul_one] at e
  exact congrArg Prod.fst e

private def fstScalar : ScalarMap B Bool where
  toFun := Prod.fst
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_one := rfl

/-- Projection onto one factor is surjective, hence [1] spans, but
scalar coefficients are not determined. -/
theorem independence_needed :
    (letI := fstScalar.module; ∀ x : Bool, x ∈ Subspace.span B [(1 : Bool)]) ∧
    ¬ IsRCLike fstScalar := by
  exact ⟨fun x => ScalarMap.mem_span_one (s := fstScalar) (a := (x,x)) rfl,
    fun h => (by decide : w ≠ 0) (h.injective rfl)⟩

/-- The repeated list [i,i] is allowed in the generator criterion.
Run its four tests directly, without using the classification. -/
theorem repeated_generator : IsRCLike (extension Bool) := by
  let u := extension Bool
  letI := u.module
  let e := (AdjoinI.i : A)
  refine (IsRCLike.iff_generators (s := u)).mpr ⟨[e,e], ?_, ?_, ?_, ?_⟩
  · rintro ⟨a,b⟩
    apply (Subspace.span Bool [1,e]).le_adjoin e
    exact u.mem_span_pair (a := a) (b := b) (i := e) (by cases a <;> cases b <;> rfl)
  · rintro a ⟨b,y,⟨c,z,hz,hy⟩,h⟩
    rw [show z = 0 from hz, add_zero] at hy
    rw [hy] at h
    change AdjoinI.ofScalar a = AdjoinI.ofScalar b * e + AdjoinI.ofScalar c * e at h
    cases b <;> cases c <;> exact congrArg AdjoinI.re h
  · exact List.forall_mem_cons.mpr ⟨rfl,List.forall_mem_cons.mpr ⟨rfl,List.forall_mem_nil _⟩⟩
  · exact .cons (List.forall_mem_cons.mpr ⟨⟨true,rfl⟩,List.forall_mem_nil _⟩)
      (.cons (fun _ he => nomatch he) .nil)

section ZeroRing

local instance : CommRing Unit where
  zero := ()
  one := ()
  add _ _ := ()
  neg _ := ()
  mul _ _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  neg_add_cancel _ := rfl
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  mul_add _ _ _ := rfl
  add_mul _ _ _ := rfl
  zero_mul _ := rfl
  mul_zero _ := rfl
  mul_comm _ _ := rfl

/-- A two-entry witness really occurs. Both branches hold, so the
classification cannot depend on an exclusive case distinction. -/
theorem zero_ring :
    let z := ScalarMap.identity Unit
    z.HasBasis [(),()] ∧ (∀ e ∈ [(),()], e*e = -(1 : Unit)) ∧
      [(),()].Pairwise (fun e v => ∃ a, z a = v*e) ∧
      (IsReal z ∧ ∃ i, IsComplex z i) := by
  let z := ScalarMap.identity Unit
  exact ⟨z.hasBasis_of_one_eq_zero rfl _, (fun _ _ => rfl),
    .cons (fun _ _ => ⟨(),rfl⟩) (.cons (fun _ _ => ⟨(),rfl⟩) .nil),
    ScalarMap.overlap_iff.mpr rfl⟩

end ZeroRing

end TsumugiTest.DirectionExamples
