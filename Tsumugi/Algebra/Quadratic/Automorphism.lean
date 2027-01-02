import Tsumugi.Algebra.Quadratic.Discriminant
import Tsumugi.Algebra.Quadratic.Presentation

/-!
# Endomorphisms and automorphisms of monic quadratic algebras

The unit discriminant is an explicit input only for the classification.
Idempotent substitutions and the general coefficient test do not need it.
All maps are compared pointwise; no function extensionality or choice.
-/
namespace Tsumugi.Quadratic

open RCLike
universe u
variable {R : Type u} [CommRing R] {t n : R}

/-- A root in the quadratic algebra itself. -/
def IsRoot (r : Quadratic t n) : Prop :=
  r*r = scalar t n t*r + -scalar t n n

/-- A scalar map over the specified base. -/
def FixesScalars (f : ScalarMap (Quadratic t n) (Quadratic t n)) : Prop :=
  ∀ a, f (scalar t n a) = scalar t n a

private theorem factor_aux {S : Type u} [CommRing S] (r x y : S) :
    (r + -x)*(r + -y) = r*r + -(r*(x+y)) + x*y := by
  conv =>
    congr <;> simp only [mul_add, mul_neg, neg_neg, neg_add,
    add_assoc, add_left_comm, add_comm, mul_comm]

theorem root_iff_factor (r : Quadratic t n) :
    IsRoot r ↔ (r + -(gen : Quadratic t n))*(r + -gen.conj) = 0 := by
  rw [factor_aux, add_conj, mul_conj, trace_gen, norm_gen]
  unfold IsRoot
  apply (add_neg_eq_zero_iff (r*r) (scalar t n t*r + -scalar t n n)).symm.trans
  rw [neg_add, neg_neg, add_assoc, mul_comm r (scalar t n t)]

/-- Difference between the two distinguished roots. -/
def rootDifference (t n : R) : Quadratic t n := gen + -gen.conj

theorem rootDifference_sq :
    rootDifference t n * rootDifference t n = scalar t n (discriminant t n) := by
  rw [rootDifference, diff_sq, trace_gen, norm_gen]

/-- The inverse is computed from an actual inverse of the discriminant. -/
def rootDifferenceInv (t n d : R) : Quadratic t n :=
  rootDifference t n * scalar t n d

theorem rootDifference_mul_inv {d : R} (hd : discriminant t n * d = 1) :
    rootDifference t n * rootDifferenceInv t n d = 1 := by
  rw [rootDifferenceInv, ← mul_assoc, rootDifference_sq,
    ← (scalar t n).map_mul, hd, (scalar t n).map_one]

theorem rootDifference_unit (hd : IsUnit (discriminant t n)) :
    IsUnit (rootDifference t n) := by
  obtain ⟨d,h⟩ := hd
  exact ⟨rootDifferenceInv t n d, rootDifference_mul_inv h⟩

/-- Root determined by an idempotent, even without a unit discriminant. -/
def idempotentRoot (e : Quadratic t n) : Quadratic t n :=
  gen.conj + e*rootDifference t n

theorem idempotentRoot_formula (e : Quadratic t n) :
    idempotentRoot e = e*gen + (1 + -e)*gen.conj := by
  conv =>
    congr <;> simp only [idempotentRoot, rootDifference, mul_add, mul_neg, add_mul,
    one_mul, neg_mul, add_left_comm, add_comm]

private theorem root_sub_conj (e : Quadratic t n) :
    idempotentRoot e + -gen.conj = e*rootDifference t n := by
  rw [idempotentRoot, add_comm gen.conj, add_assoc, add_neg_cancel, add_zero]

private theorem root_sub_gen (e : Quadratic t n) :
    idempotentRoot e + -gen = (e + -1)*rootDifference t n := by
  conv =>
    congr <;> simp only [idempotentRoot, rootDifference, add_mul, neg_mul, one_mul, neg_add,
    neg_neg, add_assoc, add_comm]

private theorem idem_factor (e : Quadratic t n) :
    (idempotentRoot e + -gen)*(idempotentRoot e + -gen.conj) =
      (e*e + -e)*(rootDifference t n * rootDifference t n) := by
  rw [root_sub_gen, root_sub_conj, mul_mul_mul_comm, add_mul, neg_mul, one_mul]

theorem isRoot_idempotentRoot {e : Quadratic t n} (he : e*e = e) :
    IsRoot (idempotentRoot e) := by
  apply (root_iff_factor _).mpr
  rw [idem_factor, he, add_neg_cancel, zero_mul]

theorem idempotentRoot_isRoot_iff (hd : IsUnit (discriminant t n))
    (e : Quadratic t n) : IsRoot (idempotentRoot e) ↔ e*e = e := by
  constructor
  · intro hr
    obtain ⟨d,h⟩ := hd
    have q := (root_iff_factor _).mp hr
    rw [idem_factor, rootDifference_sq] at q
    have k := congrArg (fun x => x * scalar t n d) q
    rw [mul_assoc, ← (scalar t n).map_mul, h, (scalar t n).map_one, mul_one, zero_mul] at k
    exact (add_neg_eq_zero_iff _ _).mp k
  · exact isRoot_idempotentRoot

/-- No inverse is silently selected from a proposition. -/
def rootIdempotent (d : R) (r : Quadratic t n) : Quadratic t n :=
  (r + -gen.conj)*rootDifferenceInv t n d

theorem rootIdempotent_idempotentRoot {d : R} (hd : discriminant t n*d = 1)
    (e : Quadratic t n) : rootIdempotent d (idempotentRoot e) = e := by
  rw [rootIdempotent, root_sub_conj, mul_assoc, rootDifference_mul_inv hd, mul_one]

theorem idempotentRoot_rootIdempotent {d : R} (hd : discriminant t n*d = 1)
    (r : Quadratic t n) : idempotentRoot (rootIdempotent d r) = r := by
  rw [idempotentRoot, rootIdempotent, mul_assoc,
    mul_comm (rootDifferenceInv t n d), rootDifference_mul_inv hd, mul_one,
    add_left_comm, add_neg_cancel, add_zero]

theorem rootIdempotent_idempotent {d : R} (hd : discriminant t n*d = 1)
    {r : Quadratic t n} (hr : IsRoot r) :
    rootIdempotent d r * rootIdempotent d r = rootIdempotent d r :=
  (idempotentRoot_isRoot_iff ⟨d,hd⟩ _).mp (by rwa [idempotentRoot_rootIdempotent hd])

/-- Existence and uniqueness in Prop, without choosing an inverse. -/
theorem root_classification (hd : IsUnit (discriminant t n)) (r : Quadratic t n) :
    IsRoot r ↔ HasUnique (fun e => e*e = e ∧ idempotentRoot e = r) := by
  constructor
  · intro hr
    obtain ⟨d,h⟩ := hd
    refine ⟨⟨rootIdempotent d r,rootIdempotent_idempotent h hr,
      idempotentRoot_rootIdempotent h r⟩,?_⟩
    intro a b ha hb
    have eq := congrArg (rootIdempotent d) (ha.2.trans hb.2.symm)
    rwa [rootIdempotent_idempotentRoot h, rootIdempotent_idempotentRoot h] at eq
  · intro h
    obtain ⟨e,he,rfl⟩ := h.exists_witness
    exact isRoot_idempotentRoot he

/-- The explicit endomorphism from an idempotent of the whole algebra. -/
def endomorphismOfIdempotent (e : Quadratic t n) (he : e*e = e) :
    ScalarMap (Quadratic t n) (Quadratic t n) :=
  lift (scalar t n) (idempotentRoot e) (isRoot_idempotentRoot he)

theorem endomorphismOfIdempotent_fixes (e : Quadratic t n) (he : e*e = e) :
    FixesScalars (endomorphismOfIdempotent e he) := lift_scalar _ _

theorem endomorphismOfIdempotent_gen (e : Quadratic t n) (he : e*e = e) :
    endomorphismOfIdempotent e he gen = idempotentRoot e := lift_gen _ _

theorem endomorphismOfIdempotent_apply (e : Quadratic t n) (he : e*e = e)
    (x : Quadratic t n) :
    endomorphismOfIdempotent e he x = e*x + (1 + -e)*x.conj := by
  change eval (scalar t n) (idempotentRoot e) x = _
  rw [eval, idempotentRoot_formula]
  have h : e + (1 + -e) = 1 := by
    rw [add_left_comm e 1, add_neg_cancel, add_zero]
  calc
    _ = (e+(1+-e))*scalar t n x.const +
        scalar t n x.coeff*(e*gen+(1+-e)*gen.conj) := by rw [h, one_mul]
    _ = e*(scalar t n x.const+scalar t n x.coeff*gen) +
        (1+-e)*(scalar t n x.const+scalar t n x.coeff*gen.conj) := by
      conv =>
        congr <;> simp only [add_mul, mul_add, mul_assoc, mul_comm, add_assoc, add_comm, add_left_comm]
    _ = _ := by
      change e*(scalar t n x.const+scalar t n x.coeff*gen) +
        (1+-e)*eval (scalar t n) gen.conj x = _
      rw [decompose x, ← conj_eval x]


theorem endomorphism_classification (hd : IsUnit (discriminant t n))
    (f : ScalarMap (Quadratic t n) (Quadratic t n)) (hf : FixesScalars f) :
    HasUnique (fun e => e*e = e ∧ idempotentRoot e = f gen) :=
  (root_classification hd _).mp (image_root f hf)

theorem endomorphism_classification_apply
    (f : ScalarMap (Quadratic t n) (Quadratic t n)) (hf : FixesScalars f)
    {e : Quadratic t n} (he : e*e = e) (h : idempotentRoot e = f gen)
    (x : Quadratic t n) : f x = endomorphismOfIdempotent e he x :=
  lift_unique f hf h.symm x


/-- The reference root and unit test is exact even when Δ is not a unit. -/
theorem presents_self_iff (r : Quadratic t n) :
    Presents (scalar t n) r t n ↔ IsRoot r ∧ IsUnit r.coeff := by
  refine presents_iff.trans ⟨?_,?_⟩
  · intro h
    exact ⟨h.2,(basis_iff r).mp h.1⟩
  · intro h
    exact ⟨(basis_iff r).mpr h.2,h.1⟩

/-- Exact coordinate test before imposing any discriminant hypothesis. -/
theorem fixesScalars_coords (f : ScalarMap (Quadratic t n) (Quadratic t n))
    (hf : FixesScalars f) (x : Quadratic t n) :
    f x = ⟨x.const+x.coeff*(f gen).const,x.coeff*(f gen).coeff⟩ :=
  (lift_unique f hf rfl x).trans (eval_coords _ _)

theorem surjective_iff_coeff_unit (f : ScalarMap (Quadratic t n) (Quadratic t n))
    (hf : FixesScalars f) : Function.Surjective f ↔ IsUnit (f gen).coeff := by
  constructor
  · intro hs
    obtain ⟨x,hx⟩ := hs gen
    rw [fixesScalars_coords f hf] at hx
    exact ⟨x.coeff,(mul_comm _ _).trans (congrArg coeff hx)⟩
  · rintro ⟨d,hd⟩ y
    refine ⟨⟨y.const + -(y.coeff*d*(f gen).const),y.coeff*d⟩,?_⟩
    rw [fixesScalars_coords f hf]
    apply ext
    · change y.const + -(y.coeff*d*(f gen).const) + y.coeff*d*(f gen).const = y.const
      rw [add_assoc, neg_add_cancel, add_zero]
    · change y.coeff*d*(f gen).coeff = y.coeff
      rw [mul_assoc, mul_comm d, hd, mul_one]

theorem injective_of_surjective (f : ScalarMap (Quadratic t n) (Quadratic t n))
    (hf : FixesScalars f) (hs : Function.Surjective f) : Function.Injective f := by
  obtain ⟨d,hd⟩ := (surjective_iff_coeff_unit f hf).mp hs
  intro x y h
  rw [fixesScalars_coords f hf x, fixesScalars_coords f hf y] at h
  have e := congrArg (fun z => coeff z*d) h
  change x.coeff*(f gen).coeff*d = y.coeff*(f gen).coeff*d at e
  rw [mul_assoc, mul_assoc, hd, mul_one, mul_one] at e
  apply ext (b := e)
  have q := congrArg const h
  change x.const+x.coeff*(f gen).const = y.const+y.coeff*(f gen).const at q
  rw [e] at q
  exact add_right_cancel q

/-- Surjectivity alone implies bijectivity here, by the triangular matrix.
No finiteness, discriminant or excluded middle is used. -/
theorem automorphism_iff_coeff_unit
    (f : ScalarMap (Quadratic t n) (Quadratic t n)) (hf : FixesScalars f) :
    (Function.Injective f ∧ Function.Surjective f) ↔ IsUnit (f gen).coeff :=
  ⟨fun h => (surjective_iff_coeff_unit f hf).mp h.2,
   fun h => let hs := (surjective_iff_coeff_unit f hf).mpr h
            ⟨injective_of_surjective f hf hs,hs⟩⟩

theorem image_gen_trace_norm (f : ScalarMap (Quadratic t n) (Quadratic t n))
    (hf : FixesScalars f) (hs : Function.Surjective f) :
    (f gen).trace = t ∧ (f gen).norm = n :=
  ((change_iff _).mp ⟨f,hf,rfl,injective_of_surjective f hf hs,hs⟩).2

theorem conj_scalar (a : R) : (scalar t n a).conj = scalar t n a := by
  apply ext
  · change a + 0*t = a
    rw [zero_mul, add_zero]
  · exact neg_zero

theorem conj_neg (x : Quadratic t n) : (-x).conj = -x.conj := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← conj_add, add_neg_cancel]
  exact ((scalar t n).map_zero.symm ▸ conj_scalar (t := t) (n := n) 0)

private theorem conj_one : (1 : Quadratic t n).conj = 1 := by
  rw [← (scalar t n).map_one, conj_scalar]

private theorem conj_rootDifferenceInv (d : R) :
    (rootDifferenceInv t n d).conj = -rootDifferenceInv t n d := by
  rw [rootDifferenceInv, conj_mul, conj_scalar, rootDifference, conj_add, conj_neg,
    conj_conj, ← neg_mul, neg_add, neg_neg, add_comm gen.conj]

private theorem trace_eq_conj_diff {r : Quadratic t n} (h : r.trace = t) :
    r.conj + -gen = -(r + -gen.conj) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [add_add_add_comm, add_conj, ← neg_add, add_comm gen.conj, add_conj,
    trace_gen, h, add_neg_cancel]

theorem rootIdempotent_fixed_of_trace {r : Quadratic t n} (d : R) (h : r.trace = t) :
    (rootIdempotent d r).conj = rootIdempotent d r := by
  rw [rootIdempotent, conj_mul, conj_add, conj_neg, conj_conj, trace_eq_conj_diff h,
    conj_rootDifferenceInv, neg_mul, mul_neg, neg_neg]

/-- For the fixed subring, regularity already suffices. -/
theorem conj_fixed_iff_coeff_zero_of_regular (hd : Regular (discriminant t n))
    (x : Quadratic t n) : x.conj = x ↔ x.coeff = 0 := by
  constructor
  · intro h
    have eq := diff_scalar x
    rw [h,add_neg_cancel] at eq
    have k := congrArg (fun z => z*rootDifference t n) eq.symm
    change (scalar t n x.coeff * rootDifference t n)*rootDifference t n = 0*_ at k
    rw [mul_assoc,rootDifference_sq,← (scalar t n).map_mul,zero_mul] at k
    have p : x.coeff*discriminant t n = 0 := congrArg const k
    apply hd
    rw [mul_comm _ x.coeff,p,mul_zero]
  · intro h
    have e : x = scalar t n x.const := ext rfl h
    rw [e,conj_scalar]

/-- A unit discriminant is the convenient special case of regularity. -/
theorem conj_fixed_iff_coeff_zero (hd : IsUnit (discriminant t n)) (x : Quadratic t n) :
    x.conj = x ↔ x.coeff = 0 := by
  obtain ⟨d,hd⟩ := hd
  apply conj_fixed_iff_coeff_zero_of_regular (x := x)
  intro a b h
  have e := congrArg (fun z => d*z) h
  rw [← mul_assoc,← mul_assoc,mul_comm d,hd,one_mul,one_mul] at e
  exact e


private theorem scalar_idempotent {a : R} (h : a*a = a) :
    scalar t n a * scalar t n a = scalar t n a := by
  rw [← (scalar t n).map_mul, h]

section Idempotents
variable {S : Type u} [CommRing S]

private theorem complement_mul (e : S) (h : e*e = e) : e*(1+-e) = 0 := by
  rw [mul_add, mul_one, mul_neg, h, add_neg_cancel]

private theorem complement_sq (e : S) (h : e*e = e) :
    (1+-e)*(1+-e) = 1+-e := by
  rw [add_mul, one_mul, neg_mul, complement_mul e h, neg_zero, add_zero]

private theorem idem_sum_compl (e : S) : e+(1+-e) = 1 := by
  rw [add_left_comm, add_neg_cancel, add_zero]

/-- Boolean composition law: select the same branch twice. -/
def idemCompose (e f : S) : S := e*f + (1+-e)*(1+-f)

theorem idemCompose_idempotent {e f : S} (he : e*e = e) (hf : f*f = f) :
    idemCompose e f * idemCompose e f = idemCompose e f := by
  unfold idemCompose
  have h : (e*f)*((1+-e)*(1+-f)) = 0 := by
    rw [mul_mul_mul_comm, complement_mul e he, zero_mul]
  let a := e*f
  let b := (1+-e)*(1+-f)
  change (a+b)*(a+b) = a+b
  have ha : a*a = a := by
    dsimp [a]
    rw [mul_mul_mul_comm, he, hf]
  have hb : b*b = b := by
    dsimp [b]
    rw [mul_mul_mul_comm, complement_sq _ he, complement_sq _ hf]
  change a*b = 0 at h
  rw [add_mul, mul_add a, mul_add b, h, mul_comm b a, h, ha, hb, add_zero, zero_add]

private theorem idemCompose_complement (e f : S) :
    1 + -idemCompose e f = e*(1+-f)+(1+-e)*f := by
  apply add_left_cancel (a := idemCompose e f)
  rw [add_left_comm, add_neg_cancel, add_zero]
  unfold idemCompose
  rw [add_add_add_comm, ← mul_add, ← mul_add, idem_sum_compl, add_comm (1+-f) f, idem_sum_compl,
    mul_one, mul_one, idem_sum_compl]

end Idempotents

/-- Fixed idempotents give involutions without a discriminant assumption. -/
theorem endomorphismOfIdempotent_involution {e : Quadratic t n} (he : e*e = e)
    (hf : e.conj = e) (x : Quadratic t n) :
    endomorphismOfIdempotent e he (endomorphismOfIdempotent e he x) = x := by
  have hc : (1+-e : Quadratic t n).conj = 1+-e := by
    rw [conj_add, conj_one, conj_neg, hf]
  have hz := complement_mul e he
  rw [endomorphismOfIdempotent_apply, endomorphismOfIdempotent_apply,
    conj_add, conj_mul, conj_mul, hf, hc, conj_conj, mul_add, mul_add,
    ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc, he, hz,
    mul_comm (1+-e) e, hz, complement_sq _ he, zero_mul,
    add_zero, zero_add, ← add_mul, idem_sum_compl, one_mul]

/-- A base idempotent gives an actual, self-inverse algebra map. -/
def automorphismOfIdempotent (a : R) (ha : a*a = a) :
    ScalarMap (Quadratic t n) (Quadratic t n) :=
  endomorphismOfIdempotent (scalar t n a) (scalar_idempotent ha)

theorem automorphismOfIdempotent_apply (a : R) (ha : a*a = a) (x : Quadratic t n) :
    automorphismOfIdempotent (t := t) (n := n) a ha x =
      scalar t n a*x+(1+-scalar t n a)*x.conj := endomorphismOfIdempotent_apply _ _ _

theorem automorphismOfIdempotent_fixes (a : R) (ha : a*a = a) :
    FixesScalars (automorphismOfIdempotent (t := t) (n := n) a ha) :=
  endomorphismOfIdempotent_fixes _ _

theorem automorphismOfIdempotent_involution (a : R) (ha : a*a = a)
    (x : Quadratic t n) :
    automorphismOfIdempotent a ha (automorphismOfIdempotent a ha x) = x :=
  endomorphismOfIdempotent_involution (scalar_idempotent ha) (conj_scalar a) x

theorem automorphismOfIdempotent_bijective (a : R) (ha : a*a = a) :
    Function.Injective (automorphismOfIdempotent (t := t) (n := n) a ha) ∧
    Function.Surjective (automorphismOfIdempotent (t := t) (n := n) a ha) := by
  constructor
  · intro x y h
    exact (automorphismOfIdempotent_involution a ha x).symm.trans
      ((congrArg (automorphismOfIdempotent a ha) h).trans (automorphismOfIdempotent_involution a ha y))
  · intro x
    exact ⟨automorphismOfIdempotent a ha x,automorphismOfIdempotent_involution a ha x⟩

/-- If the discriminant is a unit, the idempotent of a surjective map
descends uniquely to the base. -/
theorem automorphism_classification (hd : IsUnit (discriminant t n))
    (f : ScalarMap (Quadratic t n) (Quadratic t n)) (hf : FixesScalars f)
    (hs : Function.Surjective f) :
    HasUnique (fun a : R => a*a = a ∧ idempotentRoot (scalar t n a) = f gen) := by
  obtain ⟨d,h⟩ := hd
  let e := rootIdempotent d (f gen)
  have he : e*e = e := rootIdempotent_idempotent h (image_root f hf)
  have eq : e.conj = e := rootIdempotent_fixed_of_trace d (image_gen_trace_norm f hf hs).1
  have ec := (conj_fixed_iff_coeff_zero ⟨d,h⟩ e).mp eq
  have es : e = scalar t n e.const := ext rfl ec
  have ea : e.const*e.const = e.const := by
    have hh := he
    rw [es, ← (scalar t n).map_mul] at hh
    exact scalar_injective hh
  refine ⟨⟨e.const,ea,?_⟩,?_⟩
  · rw [← es]
    exact idempotentRoot_rootIdempotent h _
  · intro a b ha hb
    have q := congrArg (rootIdempotent d) (ha.2.trans hb.2.symm)
    rw [rootIdempotent_idempotentRoot h,rootIdempotent_idempotentRoot h] at q
    exact scalar_injective q

theorem automorphism_classification_apply
    (f : ScalarMap (Quadratic t n) (Quadratic t n)) (hf : FixesScalars f)
    {a : R} (ha : a*a = a) (h : idempotentRoot (scalar t n a) = f gen)
    (x : Quadratic t n) : f x = automorphismOfIdempotent a ha x :=
  endomorphism_classification_apply f hf (scalar_idempotent ha) h x

theorem automorphism_involution (hd : IsUnit (discriminant t n))
    (f : ScalarMap (Quadratic t n) (Quadratic t n)) (hf : FixesScalars f)
    (hs : Function.Surjective f) (x : Quadratic t n) : f (f x) = x := by
  obtain ⟨a,ha,h⟩ := (automorphism_classification hd f hf hs).exists_witness
  rw [automorphism_classification_apply f hf ha h (f x),
    automorphism_classification_apply f hf ha h x, automorphismOfIdempotent_involution]


/-- Composition for fixed idempotents; the identity is the branch e=1.
The operation makes sense before imposing a unit discriminant. -/
theorem endomorphismOfIdempotent_compose {e f : Quadratic t n}
    (he : e*e = e) (hf : f*f = f) (hc : f.conj = f) (x : Quadratic t n) :
    endomorphismOfIdempotent e he (endomorphismOfIdempotent f hf x) =
      endomorphismOfIdempotent (idemCompose e f) (idemCompose_idempotent he hf) x := by
  rw [endomorphismOfIdempotent_apply e he, endomorphismOfIdempotent_apply f hf,
    endomorphismOfIdempotent_apply (idemCompose e f), idemCompose_complement, idemCompose]
  conv =>
    congr <;> simp only [conj_add, conj_mul, hc, conj_conj, conj_neg,
    mul_add, add_mul, mul_assoc, mul_left_comm, mul_comm, one_mul, mul_one, add_assoc, add_left_comm, add_comm]

theorem scalar_idemCompose (e f : R) :
    scalar t n (idemCompose e f) = idemCompose (scalar t n e) (scalar t n f) := by
  unfold idemCompose
  rw [(scalar t n).map_add, (scalar t n).map_mul, (scalar t n).map_mul,
    (scalar t n).map_add, (scalar t n).map_add, (scalar t n).map_neg,
    (scalar t n).map_neg, (scalar t n).map_one]

theorem automorphismOfIdempotent_compose {e f : R} (he : e*e = e) (hf : f*f = f)
    (x : Quadratic t n) :
    automorphismOfIdempotent e he (automorphismOfIdempotent f hf x) =
      automorphismOfIdempotent (idemCompose e f) (idemCompose_idempotent he hf) x := by
  unfold automorphismOfIdempotent
  rw [endomorphismOfIdempotent_compose _ _ (conj_scalar f),
    endomorphismOfIdempotent_apply, endomorphismOfIdempotent_apply, scalar_idemCompose]

theorem automorphismOfIdempotent_zero (x : Quadratic t n) :
    automorphismOfIdempotent (0 : R) (zero_mul 0) x = x.conj := by
  rw [automorphismOfIdempotent_apply, (scalar t n).map_zero, zero_mul, neg_zero,
    add_zero, one_mul, zero_add]

theorem automorphismOfIdempotent_one (x : Quadratic t n) :
    automorphismOfIdempotent (1 : R) (one_mul 1) x = x := by
  rw [automorphismOfIdempotent_apply, (scalar t n).map_one, one_mul, add_neg_cancel,
    zero_mul, add_zero]

/-- Connectedness is an explicit idempotent dichotomy, not a global
classical decision procedure. -/
theorem connected_automorphism (hd : IsUnit (discriminant t n))
    (connected : ∀ a : R, a*a = a → a = 0 ∨ a = 1)
    (f : ScalarMap (Quadratic t n) (Quadratic t n)) (hf : FixesScalars f)
    (hs : Function.Surjective f) :
    (∀ x, f x = x) ∨ (∀ x, f x = x.conj) := by
  obtain ⟨a,ha,h⟩ := (automorphism_classification hd f hf hs).exists_witness
  rcases connected a ha with rfl | rfl
  · exact .inr fun x => (automorphism_classification_apply f hf ha h x).trans
      (automorphismOfIdempotent_zero x)
  · exact .inl fun x => (automorphism_classification_apply f hf ha h x).trans
      (automorphismOfIdempotent_one x)

theorem gen_ne_conj_of_unit_discriminant (hd : IsUnit (discriminant t n))
    (nonzero : (0 : R) ≠ 1) : (gen : Quadratic t n) ≠ gen.conj := by
  intro h
  have k : rootDifference t n = 0 := (add_neg_eq_zero_iff _ _).mpr h
  obtain ⟨d,hd⟩ := rootDifference_unit hd
  rw [k, zero_mul] at hd
  exact nonzero (congrArg const hd)

/-- Extract the scalar idempotent using explicit inverse data. -/
def automorphismIdempotent (d : R) (f : ScalarMap (Quadratic t n) (Quadratic t n)) : R :=
  (rootIdempotent d (f gen)).const

theorem automorphismIdempotent_spec {d : R} (hd : discriminant t n*d = 1)
    (f : ScalarMap (Quadratic t n) (Quadratic t n)) (hf : FixesScalars f)
    (hs : Function.Surjective f) :
    let a := automorphismIdempotent d f
    a*a = a ∧ idempotentRoot (scalar t n a) = f gen := by
  obtain ⟨a,ha,h⟩ := (automorphism_classification ⟨d,hd⟩ f hf hs).exists_witness
  have q := congrArg (rootIdempotent d) h
  rw [rootIdempotent_idempotentRoot hd] at q
  have k : automorphismIdempotent d f = a := (congrArg const q).symm
  dsimp only
  rw [k]
  exact ⟨ha,h⟩

theorem automorphismIdempotent_roundtrip {d : R} (hd : discriminant t n*d = 1)
    (a : R) (ha : a*a = a) :
    automorphismIdempotent d (automorphismOfIdempotent (t := t) (n := n) a ha) = a := by
  unfold automorphismIdempotent automorphismOfIdempotent
  rw [endomorphismOfIdempotent_gen, rootIdempotent_idempotentRoot hd]
  rfl


/-- Involutivity requires only regularity of the discriminant, unlike
the classification by base idempotents. In particular this does not
require a half of 1 or the inverse of the discriminant. -/
theorem automorphism_involution_of_regular (hd : Regular (discriminant t n))
    (f : ScalarMap (Quadratic t n) (Quadratic t n)) (hf : FixesScalars f)
    (hs : Function.Surjective f) (x : Quadratic t n) : f (f x) = x := by
  let a := (f gen).const
  let b := (f gen).coeff
  have hn := (image_gen_trace_norm f hf hs).2
  have ht := (image_gen_trace_norm f hf hs).1
  have eq := discriminant_change (f gen)
  rw [ht,hn] at eq
  change discriminant t n = (b*b)*discriminant t n at eq
  have bb : b*b = 1 := hd (by rw [mul_comm _ (b*b), ← eq, mul_one])
  let c := (1+b)*a
  have hgen : f (f gen) = ⟨c,1⟩ := by
    rw [fixesScalars_coords f hf (f gen)]
    exact ext (by change a+b*a = (1+b)*a; rw [add_mul, one_mul]) bb
  let g : ScalarMap (Quadratic t n) (Quadratic t n) :=
    ⟨fun y => f (f y),fun y z => by rw [f.map_add, f.map_add],
      fun y z => by rw [f.map_mul, f.map_mul],by rw [f.map_one, f.map_one]⟩
  have hg : FixesScalars g := by
    intro r
    change f (f (scalar t n r)) = scalar t n r
    rw [hf,hf]
  have hgs : Function.Surjective g := by
    intro y
    obtain ⟨z,hz⟩ := hs y
    obtain ⟨w,hw⟩ := hs z
    exact ⟨w,by change f (f w) = y; rw [hw,hz]⟩
  have tr := (image_gen_trace_norm g hg hgs).1
  change (f (f gen)).trace = t at tr
  rw [hgen] at tr
  change c+c+1*t = t at tr
  rw [one_mul] at tr
  have hc : c+c = 0 := add_right_cancel (tr.trans (zero_add t).symm)
  have no := (image_gen_trace_norm g hg hgs).2
  change (f (f gen)).norm = n at no
  rw [hgen] at no
  change c*c+t*(c*1)+n*(1*1) = n at no
  rw [mul_one,one_mul,mul_one] at no
  have nc : c*c+t*c = 0 := add_right_cancel (no.trans (zero_add n).symm)
  change a*a+t*(a*b)+n*(b*b) = n at hn
  rw [bb,mul_one] at hn
  have na : a*a+t*(a*b) = 0 := add_right_cancel (hn.trans (zero_add n).symm)
  have aa : a*a = -(t*(a*b)) :=
    (neg_eq_of_add_eq_zero ((add_comm _ _).trans na)).symm
  have sq : (1+b)*(1+b) = (1+b)+(1+b) := by
    rw [add_mul, one_mul, mul_add b, mul_one, bb, add_comm b 1]
  have cc : c*c = 0 := by
    calc
      c*c = ((1+b)*(1+b))*(a*a) := mul_mul_mul_comm _ _ _ _
      _ = -((t*b)*(c+c)) := by
        rw [sq,aa]
        unfold c
        conv =>
          congr <;> simp only [mul_add,mul_neg,neg_add,mul_comm,mul_left_comm,
          add_comm,add_left_comm,one_mul]
      _ = 0 := by rw [hc,mul_zero,neg_zero]
  rw [cc,zero_add] at nc
  have nm : (n+n)*c = 0 := by rw [add_mul, ← mul_add, hc, mul_zero]
  have dc : discriminant t n*c = 0 := by
    rw [discriminant,add_mul,mul_assoc,nc,mul_zero,neg_mul,add_mul,nm,add_zero,neg_zero,add_zero]
  have cz : c = 0 := hd (dc.trans (mul_zero _).symm)
  have gg : g gen = gen := by
    change f (f gen) = gen
    rw [hgen,cz]
    rfl
  exact (lift_unique g hg gg x).trans (decompose x)


section Search
variable [DecidableEq R]

/-- Generate the images of the generator directly from a list of base
idempotents. Duplicates are retained if the input contains duplicates.
No inverse of the discriminant is needed to execute this construction. -/
def automorphismRoots (t n : R) : List R → List (Quadratic t n)
  | [] => []
  | a::xs =>
    if a*a = a then idempotentRoot (scalar t n a) :: automorphismRoots t n xs
    else automorphismRoots t n xs

theorem mem_automorphismRoots (xs : List R) (r : Quadratic t n) :
    r ∈ automorphismRoots t n xs ↔
      ∃ a, a ∈ xs ∧ a*a = a ∧ idempotentRoot (scalar t n a) = r := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨a,h,_,_⟩; cases h
  | cons a xs ih =>
    unfold automorphismRoots
    split
    · rename_i ha
      constructor
      · intro h
        cases h with
        | head => exact ⟨a,.head _,ha,rfl⟩
        | tail _ h => obtain ⟨b,hb,hc,hd⟩ := ih.mp h
                      exact ⟨b,.tail _ hb,hc,hd⟩
      · rintro ⟨b,hb,hc,hd⟩
        cases hb with
        | head => rw [← hd]; exact .head _
        | tail _ hb => exact .tail _ (ih.mpr ⟨b,hb,hc,hd⟩)
    · rename_i ha
      constructor
      · intro h
        obtain ⟨b,hb,hc,hd⟩ := ih.mp h
        exact ⟨b,.tail _ hb,hc,hd⟩
      · rintro ⟨b,hb,hc,hd⟩
        cases hb with
        | head => exact (ha hc).elim
        | tail _ hb => exact ih.mpr ⟨b,hb,hc,hd⟩

/-- Soundness on any base ring, completeness for unit discriminant and
an exhaustive input list. The result describes the original algebra,
not merely two coordinates satisfying a relaxed polynomial equation. -/
theorem automorphismRoots_sound (xs : List R) {r : Quadratic t n}
    (hr : r ∈ automorphismRoots t n xs) : Presents (scalar t n) r t n := by
  obtain ⟨a,_,ha,rfl⟩ := (mem_automorphismRoots xs r).mp hr
  exact ⟨automorphismOfIdempotent a ha,automorphismOfIdempotent_fixes a ha,
    endomorphismOfIdempotent_gen _ _,automorphismOfIdempotent_bijective a ha⟩

theorem automorphismRoots_complete (hd : IsUnit (discriminant t n))
    (xs : List R) (hall : ∀ a, a ∈ xs) {r : Quadratic t n}
    (hr : Presents (scalar t n) r t n) : r ∈ automorphismRoots t n xs := by
  obtain ⟨f,hf,he,_,hs⟩ := hr
  obtain ⟨a,ha,eq⟩ := (automorphism_classification hd f hf hs).exists_witness
  exact (mem_automorphismRoots xs r).mpr ⟨a,hall a,ha,eq.trans he⟩

theorem mem_automorphismRoots_iff (hd : IsUnit (discriminant t n))
    (xs : List R) (hall : ∀ a, a ∈ xs) (r : Quadratic t n) :
    r ∈ automorphismRoots t n xs ↔ Presents (scalar t n) r t n :=
  ⟨automorphismRoots_sound xs,automorphismRoots_complete hd xs hall⟩

end Search

end Tsumugi.Quadratic
