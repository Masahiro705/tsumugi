import Tsumugi.Linear.Inverse

/-!
# Eigenvectors, eigenbases and diagonalization

Eigenspaces contain the zero vector. Witnesses for eigenvalues must be
nonzero. The eigenvector equation only needs a semimodule. The
independence proof isolates cancellation of a coefficient acting on a
nonzero vector. Only the final search asks for executable elimination.
-/

namespace Tsumugi
universe u v
namespace LinearMap
variable {K : Type u} {V : Type v}

section
variable [Semiring K] [AddCommMonoid V] [Module K V] (f : LinearMap K V V)

def IsEigenvector (a : K) (x : V) : Prop := x ≠ 0 ∧ f x = a • x

def HasEigenvalue (a : K) : Prop := ∃ x, f.IsEigenvector a x

/-- Uniqueness at a vector only requires that this vector separates scalars. -/
theorem eigenvalue_unique_of_injective {a b : K} {x : V}
    (hx : Function.Injective (fun c : K => c • x))
    (h : f.IsEigenvector a x) (k : f.IsEigenvector b x) : a = b :=
  hx (h.2.symm.trans k.2)

end

section Separation
variable [CommSemiring K] [AddCommMonoid V] [Module K V]
    (f : LinearMap K V V) {n : Nat} {a : Fin n → K} {b : Fin n → V}

/-- A subtraction-free distinct-eigenvalues argument. Each eigenvector
must determine its coefficient even after a common translation. Each
pair of eigenvalues must separate two coefficients by cross-multiplying.
Both tests hold, for example, over the natural numbers in a free module.

Apply f to an equality of combinations and add the opposite side
scaled by a j. The new coefficients agree at j. Repeating this leaves
only i in question. The pairwise test recovers the original equality
of coefficients at i. -/
theorem independent_eigenvectors_of_separation
    (hb : ∀ i (c d : K) (z : V), c • b i + z = d • b i + z → c = d)
    (ha : ∀ i j, i ≠ j → ∀ c d, a i * c + a j * d = a i * d + a j * c → c = d)
    (h : ∀ j, f (b j) = a j • b j) : LinearIndependent K (List.ofFn b) := by
  apply (linearIndependent_ofFn_iff K b).mpr
  intro c d e
  funext i
  have recover (js : List (Fin n)) (p q : Fin n → K)
      (he : linearCombination K b p = linearCombination K b q)
      (hs : ∀ j, i ≠ j → j ∉ js → p j = q j) : p i = q i := by
    induction js generalizing p q with
    | nil =>
      let z := fsum fun j => if i = j then 0 else q j • b j
      have split (r : Fin n → K) (hr : ∀ j, i ≠ j → r j = q j) :
          linearCombination K b r = r i • b i + z := by
        calc
          _ = fsum (fun j => (if i = j then r j • b j else 0) +
                  (if i = j then 0 else q j • b j)) := by
            apply congrArg fsum
            funext j
            split
            · exact (add_zero _).symm
            · next ne => rw [hr j ne, zero_add]
          _ = _ := by rw [fsum_add, fsum_ite i (fun j => r j • b j)]
      rw [split p (fun j ne => hs j ne (fun hm => nomatch hm)), split q (fun _ _ => rfl)] at he
      exact hb _ _ _ _ he
    | cons j js ih =>
      by_cases ne : i = j
      · apply ih p q he
        exact fun k hk hm => hs k hk (fun hin =>
          (List.mem_cons.mp hin).elim (fun e => hk (ne.trans e.symm)) hm)
      let mix (r s : Fin n → K) := fun k => a k * r k + a j * s k
      have eval (r s : Fin n → K) :
          linearCombination K b (mix r s) =
            f (linearCombination K b r) + a j • linearCombination K b s := by
        change fsum (fun k => mix r s k • b k) =
          f (fsum (fun k => r k • b k)) + a j • fsum (fun k => s k • b k)
        rw [f.map_fsum, smul_fsum, ← fsum_add]
        apply congrArg fsum
        funext k
        unfold mix
        rw [add_smul, f.map_smul, h, mul_comm (a k), mul_smul, mul_smul]
      apply ha i j ne
      apply ih (mix p q) (mix q p)
      · rw [eval, eval, he]
      · intro k hk hm
        by_cases hkj : k = j
        · subst k
          exact add_comm _ _
        · have eq := hs k hk (fun hin => (List.mem_cons.mp hin).elim hkj hm)
          simp only [mix, eq]
  apply recover (List.ofFn (fun j => j)) c d e
  exact fun j _ hm => False.elim (hm (List.mem_ofFn.mpr ⟨j, rfl⟩))

end Separation

section Shift
variable [CommSemiring K] [AddCommGroup V] [Module K V] (f : LinearMap K V V)

def shift (a : K) : LinearMap K V V := f + -(a • id K V)

theorem shift_apply (a : K) (x : V) : f.shift a x = f x + -(a • x) := by
  rw [shift, add_apply, neg_apply, smul_apply]
  rfl

theorem eigenspace_eq_ker_shift (a : K) : f.eigenspace a = (f.shift a).ker := by
  apply Subspace.ext
  intro x
  rw [mem_eigenspace, mem_ker, shift_apply, add_neg_eq_zero_iff]

end Shift

section Ring
variable [CommRing K] [AddCommMonoid V] [Module K V] (f : LinearMap K V V)

/-- A nonzero vector cannot be killed by a nonzero scalar. Recovering
a positive equality from this fact only requires stability at zero. -/
private theorem coefficient_eq_zero [IsField K] [StableZero K] (c : K) (x : V)
    (hx : x ≠ 0) (hc : c • x = 0) : c = 0 := by
  apply StableZero.eq_zero
  intro hn
  exact hx (smul_left_cancel hn (hc.trans (smul_zero c).symm))

theorem eigenvalue_unique [IsField K] [StableZero K] {a b : K} {x : V}
    (h : f.IsEigenvector a x) (k : f.IsEigenvector b x) : a = b := by
  apply (add_neg_eq_zero_iff a b).mp
  apply coefficient_eq_zero _ x h.1
  rw [add_smul, ← h.2, k.2, ← add_smul, add_neg_cancel, zero_smul]

variable {n : Nat} {a : Fin n → K} {b : Fin n → V}

/-- Distinct eigenvalues give independent eigenvectors whenever the module
has the indicated cancellation property. -/
theorem independent_eigenvectors_of_cancel
    (regular : ∀ (c : K) (x : V), x ≠ 0 → c • x = 0 → c = 0)
    (h : ∀ i, f.IsEigenvector (a i) (b i))
    (ha : Function.Injective a) : LinearIndependent K (List.ofFn b) := by
  have faithful (x : V) (hx : x ≠ 0) (c d : K) (e : c • x = d • x) : c = d := by
    apply (add_neg_eq_zero_iff c d).mp
    apply regular _ _ hx
    rw [add_smul, e, ← add_smul, add_neg_cancel, zero_smul]
  refine f.independent_eigenvectors_of_separation ?_ ?_ (fun i => (h i).2)
  · intro i c d z e
    have hz : z + (-1 : K) • z = 0 := by
      calc
        _ = (1 : K) • z + (-1 : K) • z := by rw [one_smul]
        _ = 0 := by rw [← add_smul, add_neg_cancel, zero_smul]
    have he := congrArg (fun y => y + (-1 : K) • z) e
    rw [add_assoc, add_assoc, hz, add_zero, add_zero] at he
    exact faithful _ (h i).1 c d he
  · intro i j hij c d e
    have hn : (a i + -a j) • b i ≠ 0 :=
      fun hz => hij (ha ((add_neg_eq_zero_iff ..).mp (regular _ _ (h i).1 hz)))
    apply faithful _ hn
    have eq : (a i + -a j) * c = (a i + -a j) * d := by
      apply add_right_cancel (a := a j * c + a j * d)
      rw [add_mul, add_mul, neg_mul, neg_mul, add_assoc, neg_add_cancel_left, add_assoc,
        add_comm (a j * c), neg_add_cancel_left]
      exact e
    rw [← mul_smul, ← mul_smul, mul_comm c, mul_comm d, eq]

theorem independent_eigenvectors [IsField K] [StableZero K]
    (h : ∀ i, f.IsEigenvector (a i) (b i)) (ha : Function.Injective a) :
    LinearIndependent K (List.ofFn b) :=
  f.independent_eigenvectors_of_cancel coefficient_eq_zero h ha

end Ring

variable [CommRing K] [AddCommGroup V] [Module K V] (f : LinearMap K V V)
  {n : Nat} {a : Fin n → K} {b : Fin n → V}

/-- Compose factors T − λⱼI to kill every listed eigenvector except the
one at i. Only the index type needs a decision procedure. -/
private theorem separate (regular : ∀ (c : K) (x : V), x ≠ 0 → c ≠ 0 → c • x ≠ 0)
    (h : ∀ i, f.IsEigenvector (a i) (b i)) (ha : Function.Injective a)
    (i : Fin n) (js : List (Fin n)) :
    ∃ g : LinearMap K V V, g (b i) ≠ 0 ∧ ∀ j ∈ js, i ≠ j → g (b j) = 0 := by
  induction js with
  | nil => exact ⟨id K V, (h i).1, fun _ hm => nomatch hm⟩
  | cons j js ih =>
    obtain ⟨g, hn, hg⟩ := ih
    by_cases hij : i = j
    · refine ⟨g, hn, ?_⟩
      intro k hk ne
      exact hg k ((List.mem_cons.mp hk).resolve_left (fun e => ne (hij.trans e.symm))) ne
    · have e (k) : (g.comp (f.shift (a j))) (b k) = (a k + -a j) • g (b k) := by
        rw [comp_apply, shift_apply, (h k).2, g.map_add, g.map_neg, g.map_smul,
          g.map_smul, add_smul, neg_smul]
      refine ⟨g.comp (f.shift (a j)), ?_, ?_⟩
      · rw [e]
        have ne : a i + -a j ≠ 0 := fun he => hij (ha ((add_neg_eq_zero_iff ..).mp he))
        exact regular _ _ hn ne
      · intro k hk ne
        rw [e]
        cases List.mem_cons.mp hk with
        | inl he => rw [he, add_neg_cancel, zero_smul]
        | inr hm => rw [hg k hm ne, smul_zero]

end LinearMap

/-- For a fixed field, the universal uniqueness statement for arbitrary
modules is equivalent to stability at zero. Indexing a product by the
proofs of a = 0 detects the difference between nonzero and exhibiting a
nonzero coordinate. -/
theorem LinearMap.eigenvalue_unique_iff_stableZero (K : Type u) [CommRing K] [IsField K] :
    (∀ (V : Type u) [AddCommGroup V] [Module K V] (f : LinearMap K V V)
      (x : V) (a b : K), f.IsEigenvector a x → f.IsEigenvector b x → a = b) ↔
    StableZero K := by
  constructor
  · intro h
    constructor
    intro a hnn
    let I := { _t : Unit // a = 0 }
    let x : I → K := fun _ => 1
    have hn : x ≠ 0 := fun e => hnn fun ha => one_ne_zero (K := K) (congrFun e ⟨(), ha⟩)
    let f : LinearMap K (I → K) (I → K) := 0
    have h1 : f.IsEigenvector a x := by
      refine ⟨hn, ?_⟩
      funext i
      change (0 : K) = a * 1
      rw [mul_one]
      exact i.property.symm
    exact h (I → K) f x a 0 h1 ⟨hn, (zero_smul (R := K) x).symm⟩
  · intro hs V _ _ f x a b h k
    letI : StableZero K := hs
    exact f.eigenvalue_unique h k

namespace Matrix
variable {K : Type u} {n : Nat}

theorem toLinearMap_shift [CommRing K] (A : Matrix K n n) (a : K) :
    (A.shift a).toLinearMap = A.toLinearMap.shift a :=
  LinearMap.ext fun x => (A.act_shift a x).trans (A.toLinearMap.shift_apply a x).symm

theorem eigenspace_eq [CommSemiring K] (A : Matrix K n n) (a : K) :
    A.eigenspace a = A.toLinearMap.eigenspace a := rfl

theorem isEigenvalue_iff [CommSemiring K] (A : Matrix K n n) (a : K) :
    A.IsEigenvalue a ↔ A.toLinearMap.HasEigenvalue a := Iff.rfl

def diagonal [Zero K] (a : Fin n → K) : Matrix K n n :=
  of fun i j => if i = j then a j else 0

theorem mul_diagonal_right [Semiring K] (P : Matrix K n n) (a : Fin n → K) (i j : Fin n) :
    mul P (diagonal a) i j = P i j * a j := by
  refine Eq.trans (congrArg fsum (funext fun k => ?_)) (fsum_ite j (fun k => P i k * a k))
  change P i k * (if k = j then a j else 0) = _
  by_cases e : k = j
  · subst k
    simp only [↓reduceIte]
  · have he : j ≠ k := fun h => e h.symm
    simp only [e, he, ↓reduceIte, Tsumugi.mul_zero]

theorem mul_diagonal [CommSemiring K] (P : Matrix K n n) (a : Fin n → K) (i j : Fin n) :
    mul P (diagonal a) i j = a j * P i j :=
  (mul_diagonal_right P a i j).trans (mul_comm _ _)

theorem eigen_columns_iff [CommSemiring K] (A P : Matrix K n n) (a : Fin n → K) :
    (∀ j, A.act (fun i => P i j) = a j • (fun i => P i j)) ↔
      mul A P = mul P (diagonal a) := by
  constructor
  · intro h
    exact ext fun i j => (congrFun (h j) i).trans (mul_diagonal P a i j).symm
  · intro h j
    exact funext fun i => (congrArg (fun X : Matrix K n n => X i j) h).trans
      (mul_diagonal P a i j)

theorem diagonalization_iff [CommSemiring K] [NontrivialSemiring K]
    (A P Q : Matrix K n n) (a : Fin n → K) (h : IsInverse P Q) :
    mul (mul Q A) P = diagonal a ↔
      ∀ j, A.toLinearMap.IsEigenvector (a j) (fun i => P i j) := by
  have ne (j : Fin n) : (fun i => P i j) ≠ 0 := by
    intro e
    have hz : P.act (unitVector K j) = 0 := (P.act_unitVector j).trans e
    have he := ((h.solve_iff _ _).mp hz).trans Q.toLinearMap.map_zero
    have hj : (if j = j then (1 : K) else 0) = 0 := congrFun he j
    simp only [↓reduceIte] at hj
    exact one_ne_zero hj
  constructor
  · intro he
    have eq := congrArg (mul P) he
    rw [← mul_assoc, ← mul_assoc, h.1, identity_mul] at eq
    exact fun j => ⟨ne j, (eigen_columns_iff A P a).mpr eq j⟩
  · intro he
    rw [mul_assoc, (eigen_columns_iff A P a).mp (fun j => (he j).2),
      ← mul_assoc, h.2, identity_mul]

/-- Assemble finitely many witnesses under double negation. The result
can rule out an equation without returning a tuple of witnesses. -/
private theorem nn_assemble {α : Type u} (p : Fin n → α → Prop)
    (h : ∀ i, ¬¬ ∃ x, p i x) : ¬¬ ∃ f : Fin n → α, ∀ i, p i (f i) := by
  induction n with
  | zero => exact fun hn => hn ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro hn
    apply h 0
    rintro ⟨x, hx⟩
    apply ih (fun j => p j.succ) (fun j => h j.succ)
    rintro ⟨xs, hxs⟩
    apply hn
    refine ⟨Fin.cases x xs, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ j => exact hxs j

private theorem nn_nonzero_coordinate [Zero K]
    (x : Fin n → K) (hx : x ≠ fun _ => 0) : ¬¬ ∃ k, x k ≠ 0 := by
  intro hn
  apply nn_assemble (fun k (_ : Unit) => x k = 0)
    (fun k h => hn ⟨k, fun e => h ⟨(), e⟩⟩)
  rintro ⟨_, h⟩
  exact hx (funext h)

/-- For a complete list of eigenvectors it suffices to exclude a zero
determinant. Separate each column, then normalize a nonzero coordinate
to obtain the corresponding dual row, all under double negation. -/
theorem diagonalize_distinct [CommRing K] [IsField K]
    (A P : Matrix K n n) (a : Fin n → K)
    (h : ∀ j, A.toLinearMap.IsEigenvector (a j) (fun i => P i j))
    (ha : Function.Injective a) :
    ∃ Q, IsInverse P Q ∧ mul (mul Q A) P = diagonal a := by
  let b : Fin n → Fin n → K := fun j i => P i j
  let rowSpec := fun (i : Fin n) (r : Fin n → K) =>
    ∀ j, fsum (fun l => r l * P l j) = identity K n i j
  have each (i : Fin n) : ¬¬ ∃ r, rowSpec i r := by
    obtain ⟨g, hn, hg⟩ := A.toLinearMap.separate (a := a) (b := b)
      (fun c _ hx hc e => hx (smul_left_cancel hc (e.trans (smul_zero c).symm)))
      h ha i (List.ofFn (fun j => j))
    intro noRow
    apply nn_nonzero_coordinate (g (b i)) hn
    rintro ⟨k, hk⟩
    obtain ⟨d, hd⟩ := IsField.exists_inv _ hk
    let M := ofLinearMap g
    have col (j : Fin n) : fsum (fun l => M k l * P l j) = g (b j) k :=
      congrFun (congrArg (fun F : LinearMap K (Fin n → K) (Fin n → K) => F (b j))
        (toLinearMap_ofLinearMap g)) k
    apply noRow
    refine ⟨fun l => d * M k l, ?_⟩
    intro j
    calc
      _ = d * fsum (fun l => M k l * P l j) := by
        simp only [Tsumugi.mul_assoc, mul_fsum]
      _ = identity K n i j := by
        rw [col]
        change d * g (b j) k = if i = j then 1 else 0
        split
        · next e =>
            subst j
            exact (mul_comm _ _).trans hd
        · next ne =>
            rw [hg j (List.mem_ofFn.mpr ⟨j, rfl⟩) ne]
            exact Tsumugi.mul_zero d
  have hdet : det P ≠ 0 := by
    intro hz
    apply nn_assemble rowSpec each
    rintro ⟨rows, hrows⟩
    have he : mul (of rows) P = identity K n := ext hrows
    have e := det_mul (of rows) P
    rw [he, det_identity, hz, Tsumugi.mul_zero] at e
    exact one_ne_zero e
  obtain ⟨Q, hQ⟩ := (det_ne_zero_iff P).mp hdet
  exact ⟨Q, hQ, (diagonalization_iff A P Q a hQ).mpr h⟩

variable [Field K] [DecidableEq K]

/-- Compute a basis of the eigenspace at a proposed scalar. -/
def eigenbasis (A : Matrix K n n) (a : K) :
    {xs : List (Fin n → K) // (A.eigenspace a).IsBasis xs} :=
  let b := (A.shift a).kernelBasis
  ⟨b.val, by rw [eigenspace_eq_ker_shift]; exact b.property⟩

def eigenvector? (A : Matrix K n n) (a : K) : Option (Fin n → K) :=
  (A.eigenbasis a).val.head?

theorem eigenvector?_sound {A : Matrix K n n} {a : K} {x : Fin n → K}
    (h : A.eigenvector? a = some x) : A.toLinearMap.IsEigenvector a x := by
  unfold eigenvector? at h
  have hb := (A.eigenbasis a).property
  cases e : (A.eigenbasis a).val with
  | nil => rw [e] at h; contradiction
  | cons y ys =>
    rw [e] at h hb
    have he : y = x := Option.some.inj h
    subst y
    refine ⟨?_, (A.mem_eigenspace a x).mp (hb.mem (.head _))⟩
    intro hx
    apply one_ne_zero (K := K)
    apply (Subspace.IndependentMod.independentOver hb.independent).1
    rw [one_smul, hx]
    rfl

theorem eigenvector?_eq_none_iff (A : Matrix K n n) (a : K) :
    A.eigenvector? a = none ↔ ¬ A.IsEigenvalue a := by
  constructor
  · intro h
    have he : (A.eigenbasis a).val = [] := List.head?_eq_none_iff.mp h
    have hb := (A.eigenbasis a).property.spans
    rw [he] at hb
    rintro ⟨x, hx, eq⟩
    have hm := (A.mem_eigenspace a x).mpr eq
    rw [← hb] at hm
    exact hx hm
  · intro h
    cases e : A.eigenvector? a with
    | none => rfl
    | some x => exact False.elim (h ⟨x, eigenvector?_sound e⟩)

end Matrix
end Tsumugi
