import Tsumugi.Linear.Inverse

/-!
# Eigenvectors, eigenbases and diagonalization

Eigenspaces contain the zero vector. Witnesses for eigenvalues must be
nonzero. The scalar field is fixed throughout, including in the executable
test for a proposed eigenvalue.
-/

namespace Tsumugi
universe u v
namespace LinearMap
variable {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
  (f : LinearMap K V V)

def shift (a : K) : LinearMap K V V := f + -(a • id K V)

theorem shift_apply (a : K) (x : V) : f.shift a x = f x + -(a • x) := by
  rw [shift, add_apply, neg_apply, smul_apply]
  rfl

def eigenspace (a : K) : Subspace K V := (f.shift a).ker

theorem mem_eigenspace (a : K) (x : V) : x ∈ f.eigenspace a ↔ f x = a • x := by
  rw [eigenspace, mem_ker, shift_apply, add_neg_eq_zero_iff]

def IsEigenvector (a : K) (x : V) : Prop := x ≠ 0 ∧ f x = a • x

def HasEigenvalue (a : K) : Prop := ∃ x, f.IsEigenvector a x

theorem eigenvalue_unique [DecidableEq K] {a b : K} {x : V}
    (h : f.IsEigenvector a x) (k : f.IsEigenvector b x) : a = b := by
  apply (add_neg_eq_zero_iff a b).mp
  apply Decidable.byContradiction
  intro hn
  apply h.1
  apply smul_left_cancel hn
  rw [add_smul, neg_smul, ← h.2, ← k.2, add_neg_cancel, smul_zero]

variable {n : Nat} {a : Fin n → K} {b : Fin n → V}

/-- Compose factors T − λⱼI to kill every listed eigenvector except the
one at i. The proof works over a field without testing scalar equality. -/
private theorem separate (h : ∀ i, f.IsEigenvector (a i) (b i)) (ha : Function.Injective a)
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
        exact fun he => hn (smul_left_cancel ne (he.trans (smul_zero _).symm))
      · intro k hk ne
        rw [e]
        cases List.mem_cons.mp hk with
        | inl he => rw [he, add_neg_cancel, zero_smul]
        | inr hm => rw [hg k hm ne, smul_zero]

theorem independent_eigenvectors [DecidableEq K] (h : ∀ i, f.IsEigenvector (a i) (b i))
    (ha : Function.Injective a) : LinearIndependent K (List.ofFn b) := by
  apply (linearIndependent_ofFn_iff K b).mpr
  apply (linearCombination K b).injective_iff_ker_eq_bot.mpr
  apply Subspace.ext
  intro c
  constructor
  · intro hc
    change c = 0
    funext i
    obtain ⟨g, hn, hg⟩ := f.separate h ha i (List.ofFn (fun j => j))
    have e : g (fsum (fun j => c j • b j)) = 0 :=
      (congrArg g ((linearCombination K b).mem_ker c |>.mp hc)).trans g.map_zero
    rw [g.map_fsum] at e
    have eq (j : Fin n) : g (c j • b j) = if i = j then c j • g (b j) else 0 := by
      rw [g.map_smul]
      split
      · rfl
      · next ne => rw [hg j (List.mem_ofFn.mpr ⟨j, rfl⟩) ne, smul_zero]
    rw [funext eq, fsum_ite i (fun j => c j • g (b j))] at e
    change c i = 0
    exact Decidable.byContradiction fun ne => hn (smul_left_cancel ne (e.trans (smul_zero _).symm))
  · intro h0
    rw [show c = 0 from h0]
    exact (linearCombination K b).ker.zero_mem

end LinearMap

namespace Matrix
variable {K : Type u} [Field K] {n : Nat}

theorem toLinearMap_shift (A : Matrix K n n) (a : K) :
    (A.shift a).toLinearMap = A.toLinearMap.shift a :=
  LinearMap.ext fun x => (A.act_shift a x).trans (A.toLinearMap.shift_apply a x).symm

theorem eigenspace_eq (A : Matrix K n n) (a : K) :
    A.eigenspace a = A.toLinearMap.eigenspace a :=
  congrArg LinearMap.ker (A.toLinearMap_shift a)

theorem isEigenvalue_iff (A : Matrix K n n) (a : K) :
    A.IsEigenvalue a ↔ A.toLinearMap.HasEigenvalue a := Iff.rfl

def diagonal (a : Fin n → K) : Matrix K n n :=
  of fun i j => if i = j then a j else 0

theorem mul_diagonal (P : Matrix K n n) (a : Fin n → K) (i j : Fin n) :
    mul P (diagonal a) i j = a j * P i j := by
  rw [mul_comm]
  refine Eq.trans (congrArg fsum (funext fun k => ?_)) (fsum_ite j (fun k => P i k * a k))
  change P i k * (if k = j then a j else 0) = _
  by_cases e : k = j
  · subst k
    simp only [↓reduceIte]
  · have he : j ≠ k := fun h => e h.symm
    simp only [e, he, ↓reduceIte, Tsumugi.mul_zero]

theorem eigen_columns_iff (A P : Matrix K n n) (a : Fin n → K) :
    (∀ j, A.act (fun i => P i j) = a j • (fun i => P i j)) ↔
      mul A P = mul P (diagonal a) := by
  constructor
  · intro h
    exact ext fun i j => (congrFun (h j) i).trans (mul_diagonal P a i j).symm
  · intro h j
    exact funext fun i => (congrArg (fun X : Matrix K n n => X i j) h).trans
      (mul_diagonal P a i j)

theorem diagonalization_iff (A P Q : Matrix K n n) (a : Fin n → K) (h : IsInverse P Q) :
    mul (mul Q A) P = diagonal a ↔
      ∀ j, A.toLinearMap.IsEigenvector (a j) (fun i => P i j) := by
  have ne (j : Fin n) : (fun i => P i j) ≠ 0 := by
    intro e
    have hz : P.act (unitVector K j) = 0 := (P.act_unitVector j).trans e
    have he := injective_of_left_inverse h.2 (hz.trans P.toLinearMap.map_zero.symm)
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

variable [DecidableEq K]

theorem diagonalize_distinct (A P : Matrix K n n) (a : Fin n → K)
    (h : ∀ j, A.toLinearMap.IsEigenvector (a j) (fun i => P i j))
    (ha : Function.Injective a) :
    ∃ Q, IsInverse P Q ∧ mul (mul Q A) P = diagonal a := by
  have hi := A.toLinearMap.independent_eigenvectors (b := fun j i => P i j) h ha
  obtain ⟨Q, hQ⟩ := (injective_iff_invertible P).mp ((columns_independent_iff P).mp hi)
  exact ⟨Q, hQ, (diagonalization_iff A P Q a hQ).mpr h⟩

/-- Compute a basis of the eigenspace at a proposed scalar. -/
def eigenbasis (A : Matrix K n n) (a : K) :
    {xs : List (Fin n → K) // (A.eigenspace a).IsBasis xs} :=
  (A.shift a).kernelBasis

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
    apply hb.independent.1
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
