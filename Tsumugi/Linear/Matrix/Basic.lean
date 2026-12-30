import Tsumugi.Linear.Basic
import Tsumugi.Data.PartialMap

/-!
# Matrices and their actions

A matrix with m rows and n columns acts on column vectors of length n.
The row index always comes first. Multiplication contracts the inner index,
including the case where the inner dimension is zero.
-/

namespace Tsumugi

universe u v w

/-- A separate type keeps matrix multiplication distinct from pointwise products. -/
structure Matrix (R : Type u) (m n : Nat) where
  of ::
  entry : Fin m → Fin n → R

namespace Matrix

variable {R : Type u} {S : Type v} {T : Type w} {m n p q : Nat}

instance : CoeFun (Matrix R m n) (fun _ => Fin m → Fin n → R) := ⟨entry⟩

theorem ext {A B : Matrix R m n} (h : ∀ i j, A i j = B i j) : A = B :=
  congrArg of (funext fun i => funext (h i))

instance [DecidableEq R] : DecidableEq (Matrix R m n) := fun A B =>
  decidable_of_iff (∀ i j, A i j = B i j)
    ⟨ext, fun h => h ▸ fun _ _ => rfl⟩

/-- The function comes first so that `map f` can be passed to higher-order code. -/
def map (f : R → S) (A : Matrix R m n) : Matrix S m n := of fun i j => f (A i j)

theorem map_apply (f : R → S) (A : Matrix R m n) (i : Fin m) (j : Fin n) :
    map f A i j = f (A i j) := rfl

theorem map_id (A : Matrix R m n) : map id A = A := rfl

theorem map_comp (g : S → T) (f : R → S) (A : Matrix R m n) :
    map (g ∘ f) A = map g (map f A) := rfl

def transpose (A : Matrix R m n) : Matrix R n m := of fun j i => A i j

theorem transpose_transpose (A : Matrix R m n) : A.transpose.transpose = A := rfl

theorem transpose_map (f : R → S) (A : Matrix R m n) :
    (map f A).transpose = map f A.transpose := rfl

def zero (R : Type u) [Zero R] (m n : Nat) : Matrix R m n := of fun _ _ => 0

def add [Add R] (A B : Matrix R m n) : Matrix R m n := of fun i j => A i j + B i j

def scale [Mul R] (a : R) (A : Matrix R m n) : Matrix R m n := map (fun x => a * x) A

/-- One coordinate vector of the standard basis. -/
def unitVector (R : Type u) [Zero R] [One R] {n : Nat} (i : Fin n) : Fin n → R :=
  fun j => if i = j then 1 else 0

def identity (R : Type u) [Zero R] [One R] (n : Nat) : Matrix R n n :=
  of (unitVector R)

theorem transpose_identity [Zero R] [One R] : transpose (identity R n) = identity R n := by
  apply ext
  intro i j
  simp only [transpose, identity, unitVector, eq_comm (a := j) (b := i)]

def trace [AddCommMonoid R] (A : Matrix R n n) : R := fsum fun i => A i i

theorem trace_add [AddCommMonoid R] (A B : Matrix R n n) :
    trace (add A B) = trace A + trace B :=
  fsum_add (fun i => A i i) (fun i => B i i)

section Products

variable [AddCommMonoid R] [Mul R]

def mul (A : Matrix R m n) (B : Matrix R n p) : Matrix R m p :=
  of fun i k => fsum fun j => A i j * B j k

def act (A : Matrix R m n) (x : Fin n → R) : Fin m → R :=
  fun i => fsum fun j => A i j * x j

theorem mul_apply (A : Matrix R m n) (B : Matrix R n p) (i : Fin m) (k : Fin p) :
    mul A B i k = fsum (fun j => A i j * B j k) := rfl

theorem mul_empty (A : Matrix R m 0) (B : Matrix R 0 p) :
    mul A B = zero R m p :=
  ext fun i k => fsum_empty (fun j => A i j * B j k)

end Products

section Semiring

variable [Semiring R]

theorem mul_assoc (A : Matrix R m n) (B : Matrix R n p) (C : Matrix R p q) :
    mul (mul A B) C = mul A (mul B C) := by
  apply ext
  intro i l
  simp only [mul_apply, fsum_mul, mul_fsum, Tsumugi.mul_assoc]
  exact fsum_comm (fun k j => A i j * (B j k * C k l))

theorem mul_add (A : Matrix R m n) (B C : Matrix R n p) :
    mul A (add B C) = add (mul A B) (mul A C) := by
  apply ext
  intro i k
  simp only [add, mul_apply, Tsumugi.mul_add, fsum_add]

theorem add_mul (A B : Matrix R m n) (C : Matrix R n p) :
    mul (add A B) C = add (mul A C) (mul B C) := by
  apply ext
  intro i k
  simp only [add, mul_apply, Tsumugi.add_mul, fsum_add]

theorem zero_mul (A : Matrix R n p) : mul (zero R m n) A = zero R m p := by
  apply ext
  intro i k
  simp only [mul_apply, zero, Tsumugi.zero_mul, fsum_zero]

theorem mul_zero (A : Matrix R m n) : mul A (zero R n p) = zero R m p := by
  apply ext
  intro i k
  simp only [mul_apply, zero, Tsumugi.mul_zero, fsum_zero]

theorem scale_scale (a b : R) (A : Matrix R m n) :
    scale a (scale b A) = scale (a * b) A :=
  ext fun _ _ => (Tsumugi.mul_assoc _ _ _).symm

theorem one_scale (A : Matrix R m n) : scale 1 A = A :=
  ext fun _ _ => one_mul _

theorem scale_mul (a : R) (A : Matrix R m n) (B : Matrix R n p) :
    mul (scale a A) B = scale a (mul A B) := by
  apply ext
  intro i k
  simp only [mul_apply, scale, map_apply, mul_fsum, Tsumugi.mul_assoc]

private theorem unit_contract (i : Fin n) (f : Fin n → R) :
    fsum (fun j => identity R n i j * f j) = f i := by
  refine Eq.trans (congrArg fsum (funext fun j => ?_)) (fsum_ite i f)
  change (if i = j then (1 : R) else 0) * f j = _
  split
  · exact one_mul _
  · exact Tsumugi.zero_mul _

theorem identity_mul (A : Matrix R m n) : mul (identity R m) A = A :=
  ext fun i k => unit_contract i (fun j => A j k)

theorem mul_identity (A : Matrix R m n) : mul A (identity R n) = A := by
  apply ext
  intro i k
  refine Eq.trans (congrArg fsum (funext fun j => ?_)) (fsum_ite k (A i))
  change A i j * (if j = k then (1 : R) else 0) = _
  simp only [eq_comm (a := j) (b := k)]
  split
  · exact mul_one _
  · exact Tsumugi.mul_zero _

theorem act_identity (x : Fin n → R) : act (identity R n) x = x :=
  funext fun i => unit_contract i x

theorem act_unitVector (A : Matrix R m n) (j : Fin n) :
    act A (unitVector R j) = fun i => A i j := by
  funext i
  refine Eq.trans (congrArg fsum (funext fun k => ?_)) (fsum_ite j (A i))
  change A i k * (if j = k then (1 : R) else 0) = _
  split
  · exact mul_one _
  · exact Tsumugi.mul_zero _

theorem standard_expansion (x : Fin n → R) : fsum (fun j => x j • unitVector R j) = x := by
  funext i
  rw [fsum_apply]
  exact congrArg (fun A : Matrix R 1 n => A 0 i) (mul_identity (of fun _ => x))

theorem act_mul (A : Matrix R m n) (B : Matrix R n p) (x : Fin p → R) :
    act (mul A B) x = act A (act B x) := by
  funext i
  simp only [act, mul_apply, fsum_mul, mul_fsum, Tsumugi.mul_assoc]
  exact fsum_comm (fun k j => A i j * (B j k * x k))

theorem act_scale (a : R) (A : Matrix R m n) (x : Fin n → R) :
    act (scale a A) x = a • act A x := by
  funext i
  change fsum (fun j => a * A i j * x j) = a * fsum (fun j => A i j * x j)
  simp only [mul_fsum, Tsumugi.mul_assoc]

theorem act_zero (A : Matrix R m n) : act A 0 = 0 := by
  funext i
  change fsum (fun j => A i j * 0) = 0
  simp only [Tsumugi.mul_zero, fsum_zero]

theorem act_add (A : Matrix R m n) (x y : Fin n → R) :
    act A (x + y) = act A x + act A y := by
  funext i
  change fsum (fun j => A i j * (x j + y j)) = act A x i + act A y i
  simp only [act, Tsumugi.mul_add, fsum_add]

/-- Any left inverse equals any right inverse, including rectangular shapes. -/
theorem left_eq_right_inverse {A : Matrix R m n} {B C : Matrix R n m}
    (hl : mul B A = identity R n) (hr : mul A C = identity R m) : B = C := by
  calc
    B = mul B (identity R m) := (mul_identity B).symm
    _ = mul B (mul A C) := congrArg (mul B) hr.symm
    _ = mul (mul B A) C := (mul_assoc B A C).symm
    _ = C := by rw [hl, identity_mul]

theorem solve_of_right_inverse {A : Matrix R m n} {B : Matrix R n m}
    (h : mul A B = identity R m) (y : Fin m → R) : act A (act B y) = y := by
  rw [← act_mul, h, act_identity]

/-- A two-sided inverse is a relation even when no inverse is known. -/
def IsInverse (A B : Matrix R n n) : Prop :=
  mul A B = identity R n ∧ mul B A = identity R n

theorem IsInverse.symm {A B : Matrix R n n} (h : IsInverse A B) : IsInverse B A :=
  ⟨h.2, h.1⟩

theorem IsInverse.unique {A B C : Matrix R n n} (h : IsInverse A B) (k : IsInverse A C) :
    B = C := left_eq_right_inverse h.2 k.1

/-- A supplied inverse solves each right-hand side constructively. -/
theorem IsInverse.solve {A B : Matrix R n n} (h : IsInverse A B) (y : Fin n → R) :
    act A (act B y) = y := solve_of_right_inverse h.1 y

theorem IsInverse.solve_iff {A B : Matrix R n n} (h : IsInverse A B) (x y : Fin n → R) :
    act A x = y ↔ x = act B y :=
  ⟨fun e => e ▸ (h.symm.solve x).symm, fun e => e.symm ▸ h.solve y⟩

theorem IsInverse.hasUnique_solution {A B : Matrix R n n} (h : IsInverse A B) (y : Fin n → R) :
    HasUnique (fun x => act A x = y) :=
  ⟨⟨act B y, h.solve y⟩, fun hx hz =>
    ((h.solve_iff _ y).mp hx).trans ((h.solve_iff _ y).mp hz).symm⟩

/-- Only extraction from a bare existential needs a selector. -/
def inverse (uc : UniqueChoice.{u}) : PartialMap (Matrix R n n) (Matrix R n n) where
  Defined A := ∃ B, IsInverse A B
  eval A h := uc.choose (P := IsInverse A) ⟨h, fun p q => p.unique q⟩

theorem inverse_graph (uc : UniqueChoice.{u}) (A B : Matrix R n n) :
    (inverse uc).Graph A B ↔ IsInverse A B := by
  constructor
  · rintro ⟨h, rfl⟩
    exact uc.choose_spec (P := IsInverse A) ⟨h, fun p q => p.unique q⟩
  · intro h
    exact ⟨⟨B, h⟩, uc.choose_eq (P := IsInverse A) ⟨⟨B, h⟩, fun p q => p.unique q⟩ h⟩

/-- Finite assembly is a proof by induction in Prop. No operation selecting
an element of an arbitrary inhabited type is used. -/
theorem assemble {α : Type u} (P : Fin m → α → Prop)
    (h : ∀ j, ∃ x, P j x) : ∃ f : Fin m → α, ∀ j, P j (f j) := by
  induction m with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨x, hx⟩ := h 0
    obtain ⟨xs, hxs⟩ := ih (fun j => P j.succ) (fun j => h j.succ)
    refine ⟨Fin.cases x xs, ?_⟩
    intro j
    cases j using Fin.cases with
    | zero => exact hx
    | succ i => exact hxs i

theorem mul_eq_of_columns (A : Matrix R m n) (B : Matrix R m p)
    (h : ∀ j, ∃ x, act A x = fun i => B i j) :
    ∃ C, mul A C = B := by
  obtain ⟨cols, hc⟩ := assemble (fun j x => act A x = fun i => B i j) h
  exact ⟨of fun i j => cols j i, ext fun i j => congrFun (hc j) i⟩

theorem surjective_iff_right_inverse (A : Matrix R m n) :
    (∀ y, ∃ x, act A x = y) ↔ ∃ B, mul A B = identity R m := by
  constructor
  · intro h
    exact mul_eq_of_columns A (identity R m) (fun _ => h _)
  · rintro ⟨B, e⟩ y
    exact ⟨act B y, solve_of_right_inverse e y⟩

theorem injective_of_left_inverse {A : Matrix R m n} {B : Matrix R n m}
    (h : mul B A = identity R n) : Function.Injective A.act :=
  fun {x y} e => (solve_of_right_inverse h x).symm.trans
    ((congrArg B.act e).trans (solve_of_right_inverse h y))

theorem left_of_injective_right {A : Matrix R m n} {B : Matrix R n m}
    (hi : Function.Injective A.act) (h : mul A B = identity R m) :
    mul B A = identity R n := by
  have e (x) : act (mul B A) x = act (identity R n) x := by
    rw [act_identity, act_mul]
    exact hi (solve_of_right_inverse h (act A x))
  apply ext
  intro i j
  have eq := e (unitVector R j)
  rw [act_unitVector, act_unitVector] at eq
  exact congrFun eq i

theorem unique_solution_iff_invertible (A : Matrix R n n) :
    (∀ y, HasUnique (fun x => act A x = y)) ↔ ∃ B, IsInverse A B := by
  constructor
  · intro h
    have hi : Function.Injective A.act := fun {x y} e => (h (act A y)).unique e rfl
    obtain ⟨B, hB⟩ := (surjective_iff_right_inverse A).mp (fun y => (h y).exists_witness)
    exact ⟨B, hB, left_of_injective_right hi hB⟩
  · rintro ⟨_, h⟩
    exact h.hasUnique_solution

/-- Column j is the image of the j-th unit vector. -/
def ofLinearMap (f : LinearMap R (Fin n → R) (Fin m → R)) : Matrix R m n :=
  of fun i j => f (unitVector R j) i

end Semiring

section CommSemiring

variable [CommSemiring R]

theorem mul_scale (a : R) (A : Matrix R m n) (B : Matrix R n p) :
    mul A (scale a B) = scale a (mul A B) := by
  apply ext
  intro i k
  simp only [mul_apply, scale, map_apply, mul_fsum]
  exact congrArg fsum (funext fun j => mul_left_comm (A i j) a _)

theorem transpose_mul (A : Matrix R m n) (B : Matrix R n p) :
    transpose (mul A B) = mul B.transpose A.transpose := by
  apply ext
  intro i k
  exact congrArg fsum (funext fun j => mul_comm (A k j) (B j i))

theorem trace_mul_comm (A : Matrix R m n) (B : Matrix R n m) :
    trace (mul A B) = trace (mul B A) := by
  refine (fsum_comm (fun i j => A i j * B j i)).trans ?_
  exact congrArg fsum (funext fun j => congrArg fsum (funext fun i => mul_comm _ _))

theorem act_smul (A : Matrix R m n) (a : R) (x : Fin n → R) :
    act A (a • x) = a • act A x := by
  funext i
  change fsum (fun j => A i j * (a * x j)) = a * fsum (fun j => A i j * x j)
  rw [mul_fsum]
  exact congrArg fsum (funext fun j => by
    rw [← Tsumugi.mul_assoc, mul_comm (A i j) a, Tsumugi.mul_assoc])

def toLinearMap (A : Matrix R m n) : LinearMap R (Fin n → R) (Fin m → R) where
  toFun := act A
  map_add := act_add A
  map_smul := act_smul A

theorem toLinearMap_mul (A : Matrix R m n) (B : Matrix R n p) :
    toLinearMap (mul A B) = (toLinearMap A).comp (toLinearMap B) :=
  LinearMap.ext (act_mul A B)

theorem toLinearMap_identity :
    toLinearMap (identity R n) = LinearMap.id R (Fin n → R) :=
  LinearMap.ext act_identity

theorem ofLinearMap_toLinearMap (A : Matrix R m n) : ofLinearMap (toLinearMap A) = A :=
  ext fun i j => congrFun (act_unitVector A j) i

theorem toLinearMap_ofLinearMap (f : LinearMap R (Fin n → R) (Fin m → R)) :
    toLinearMap (ofLinearMap f) = f := by
  apply LinearMap.ext
  intro x
  have h : f x = fsum (fun j => x j • f (unitVector R j)) := by
    calc
      f x = f (fsum (fun j => x j • unitVector R j)) :=
        congrArg f (standard_expansion x).symm
      _ = _ := by
        rw [fsum_hom f f.map_zero f.map_add]
        exact congrArg fsum (funext fun j => f.map_smul _ _)
  rw [h]
  funext i
  rw [fsum_apply]
  exact congrArg fsum (funext fun j => mul_comm (f (unitVector R j) i) (x j))

theorem ofLinearMap_comp (g : LinearMap R (Fin n → R) (Fin m → R))
    (f : LinearMap R (Fin p → R) (Fin n → R)) :
    ofLinearMap (g.comp f) = mul (ofLinearMap g) (ofLinearMap f) := by
  have h := toLinearMap_mul (ofLinearMap g) (ofLinearMap f)
  rw [toLinearMap_ofLinearMap, toLinearMap_ofLinearMap] at h
  rw [← h, ofLinearMap_toLinearMap]

end CommSemiring
end Matrix
end Tsumugi
