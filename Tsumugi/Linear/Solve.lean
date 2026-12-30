import Tsumugi.Linear.Matrix.Basic
import Tsumugi.Linear.Operations

/-!
# Certified elimination for rectangular systems

Represent the remaining solutions by p + P t, t arbitrary. A new equation
either has a pivot in the current directions, is redundant, or makes the
system inconsistent. Parameters may be redundant. All choices are finite.
-/

namespace Tsumugi
universe u

namespace Elimination
variable {K : Type u} {n : Nat}

section
variable [Semiring K]

structure Family (K : Type u) [Semiring K] (n : Nat) where
  point : Fin n → K
  directions : LinearMap K (Fin n → K) (Fin n → K)

namespace Family
variable (F : Family K n)

def eval (t : Fin n → K) : Fin n → K := F.point + F.directions t

theorem eval_zero : F.eval 0 = F.point := by rw [eval, F.directions.map_zero, add_zero]

end Family
end

namespace Family
section
variable [CommRing K] (F : Family K n) (l : LinearMap K (Fin n → K) K) (b : K) (v t : Fin n → K)

/-- Subtract the excess along a direction normalized to have l(Pv) = 1. -/
def cut : Family K n where
  point := F.point + (b + -l F.point) • F.directions v
  directions := F.directions +
    (LinearMap.line K (F.directions v)).comp (-(l.comp F.directions))

theorem cut_eval : (F.cut l b v).eval t =
    F.eval t + (b + -l (F.eval t)) • F.directions v := by
  change (F.point + (b + -l F.point) • F.directions v) +
    (F.directions t + (-(l.comp F.directions)) t • F.directions v) = _
  rw [LinearMap.neg_apply, LinearMap.comp_apply, add_add_add_comm, ← add_smul, add_assoc b,
    ← neg_add, ← l.map_add]
  rfl

theorem cut_old : ∃ s, F.eval s = (F.cut l b v).eval t := by
  refine ⟨t + (b + -l (F.eval t)) • v, ?_⟩
  rw [cut_eval, eval, F.directions.map_add, F.directions.map_smul, ← add_assoc]
  rfl

theorem cut_new (h : l (F.directions v) = 1) : l ((F.cut l b v).eval t) = b := by
  rw [cut_eval, l.map_add, l.map_smul, h, smul_eq_mul, mul_one, add_left_comm,
    add_neg_cancel, add_zero]

theorem cut_fixed (h : l (F.eval t) = b) : (F.cut l b v).eval t = F.eval t := by
  rw [cut_eval, h, add_neg_cancel, zero_smul, add_zero]

end

variable [CommSemiring K] (F : Family K n)

/-- Materialize a finite function once. Going via List.ofFn gives a
choice-free correctness proof on the supported Lean toolchain. -/
private def tabulate {α : Type u} (f : Fin n → α) : Vector α n :=
  ⟨(List.ofFn f).toArray, by rw [List.size_toArray, List.length_ofFn]⟩

private theorem tabulate_get {α : Type u} (f : Fin n → α) (i : Fin n) :
    (tabulate f).get i = f i := by
  unfold tabulate Vector.get
  simp only [List.getElem_toArray, List.getElem_ofFn]
  rfl

/-- Store the point and matrix of the direction map after a pivot. This
prevents later steps from recursively rerunning all earlier corrections. -/
def cache : Family K n :=
  let p := tabulate F.point
  let A := tabulate (fun i => tabulate ((Matrix.ofLinearMap F.directions) i))
  ⟨p.get, (Matrix.of (fun i => (A.get i).get)).toLinearMap⟩

theorem cache_eq : F.cache = F := by
  have h (x : Fin n → K) : (tabulate x).get = x := funext (tabulate_get x)
  unfold cache
  simp only [tabulate_get, h]
  rw [show Matrix.of (fun i => (Matrix.ofLinearMap F.directions) i) =
      Matrix.ofLinearMap F.directions from rfl, Matrix.toLinearMap_ofLinearMap]

end Family

section
variable [Zero K]

inductive Pivot (f : Fin n → K) where
  | found (i : Fin n) (h : f i ≠ 0)
  | vanishes (h : ∀ i, f i = 0)

def search [DecidableEq K] : {k : Nat} → (f : Fin k → K) → Pivot f
  | 0, _ => .vanishes (fun i => Fin.elim0 i)
  | k + 1, f =>
    if h : f 0 = 0 then
      match search (k := k) (fun i => f i.succ) with
      | .found i hi => .found i.succ hi
      | .vanishes he => .vanishes (Fin.forall_fin_succ.mpr ⟨h, he⟩)
    else .found 0 h

end

section
variable [Semiring K]

theorem vanishes (l : LinearMap K (Fin n → K) K)
    (h : ∀ i, l (Matrix.unitVector K i) = 0) (x : Fin n → K) : l x = 0 := by
  rw [← Matrix.standard_expansion x, l.map_fsum]
  simp only [l.map_smul, h, smul_zero, fsum_zero]

/-- Describe a set by a complete parametrization or refute membership.
This logical alternative does not need a vector space structure. -/
inductive Description {A P V : Type u} (eval : A → P → V) (S : V → Prop) where
  | impossible (h : ∀ x, ¬ S x)
  | family (F : A) (sound : ∀ t, S (eval F t))
      (complete : ∀ x, S x → ∃ t, eval F t = x)

abbrev Result (S : (Fin n → K) → Prop) := Description (Family.eval (K := K) (n := n)) S

namespace Result
variable {S T : (Fin n → K) → Prop}

def relabel (h : ∀ x, S x ↔ T x) : Result S → Result T
  | .impossible hn => .impossible fun x hx => hn x ((h x).mpr hx)
  | .family F hs hc => .family F (fun t => (h _).mp (hs t)) (fun x hx => hc x ((h x).mpr hx))

def point? : Result S → Option (Fin n → K)
  | .impossible _ => none
  | .family F _ _ => some F.point

theorem sound {r : Result S} {x} (h : r.point? = some x) : S x := by
  cases r with
  | impossible _ => cases h
  | family F hs _ =>
    have he : F.point = x := Option.some.inj h
    rw [← he, ← F.eval_zero]
    exact hs 0

theorem none_iff (r : Result S) : r.point? = none ↔ ¬ ∃ x, S x := by
  cases r with
  | impossible hn => exact ⟨fun _ ⟨x,hx⟩ => hn x hx, fun _ => rfl⟩
  | family F hs _ => exact ⟨fun h => (nomatch h), fun h => False.elim (h ⟨_, hs 0⟩)⟩

end Result

end

namespace Result
variable {S : (Fin n → K) → Prop}

/-- Normalizing a pivot is the only use of division in a successful step. -/
def normalized [CommRing K] (l : LinearMap K (Fin n → K) K) (b : K) (F : Family K n)
    (hs : ∀ t, S (F.eval t)) (hc : ∀ x, S x → ∃ t, F.eval t = x)
    (v : Fin n → K) (hv : l (F.directions v) = 1) :
    Result (fun x => S x ∧ l x = b) :=
  .family (F.cut l b v).cache
    (by rw [Family.cache_eq]; exact fun t => ⟨(F.cut_old l b v t).elim fun s he => he ▸ hs s, F.cut_new l b v t hv⟩)
    (by
      rw [Family.cache_eq]
      intro x hx
      obtain ⟨t, rfl⟩ := hc x hx.1
      exact ⟨t, F.cut_fixed l b v t hx.2⟩)

/-- No pivot is needed when the new equation is constant on the family. -/
def constant [Semiring K] (l : LinearMap K (Fin n → K) K) (b : K) (F : Family K n)
    (hs : ∀ t, S (F.eval t)) (hc : ∀ x, S x → ∃ t, F.eval t = x)
    (hz : ∀ i, l (F.directions (Matrix.unitVector K i)) = 0)
    (test : Decidable (l F.point = b)) : Result (fun x => S x ∧ l x = b) :=
  have same (t) : l (F.eval t) = l F.point := by
    have h : l (F.directions t) = 0 := vanishes (l.comp F.directions) hz t
    rw [Family.eval, l.map_add, h, add_zero]
  match test with
  | .isTrue h =>
    .family F (fun t => ⟨hs t, (same t).trans h⟩) (fun x hx => hc x hx.1)
  | .isFalse h =>
    .impossible (by
      intro x hx
      obtain ⟨t, rfl⟩ := hc x hx.1
      exact h ((same t).symm.trans hx.2))

def step [Field K] [DecidableEq K] (l : LinearMap K (Fin n → K) K) (b : K) :
    Result S → Result (fun x => S x ∧ l x = b)
  | .impossible hn => .impossible fun x hx => hn x hx.1
  | .family F hs hc =>
    let g := l.comp F.directions
    match search (fun i => g (Matrix.unitVector K i)) with
    | .found i hi =>
      let e := Matrix.unitVector K i
      let v := Field.inv (g e) hi • e
      have hv : g v = 1 := by
        unfold v
        rw [g.map_smul, smul_eq_mul, inv_mul_cancel]
      normalized l b F hs hc v hv
    | .vanishes hz => constant l b F hs hc hz inferInstance

end Result

def eliminate [Field K] [DecidableEq K] : {k : Nat} → (L : Fin k → LinearMap K (Fin n → K) K) →
    (b : Fin k → K) → Result (fun x => ∀ i, L i x = b i)
  | 0, _, _ => .family ⟨0, LinearMap.id K _⟩ (fun _ i => Fin.elim0 i)
      (fun x _ => ⟨x, zero_add x⟩)
  | k+1, L, b =>
    let tail := eliminate (k := k) (fun i => L i.succ) (fun i => b i.succ)
    (tail.step (L 0) (b 0)).relabel fun _ => and_comm.trans Fin.forall_fin_succ.symm

/-- A finite case split in Prop suffices when only a proof is needed. -/
theorem pivot_exists [Zero K] (hz : ∀ a : K, a = 0 ∨ a ≠ 0) (f : Fin n → K) :
    Nonempty (Pivot f) := by
  induction n with
  | zero => exact ⟨.vanishes fun i => Fin.elim0 i⟩
  | succ n ih =>
    rcases hz (f 0) with h | h
    · obtain ⟨p⟩ := ih (fun i => f i.succ)
      cases p with
      | found i hi => exact ⟨.found i.succ hi⟩
      | vanishes he => exact ⟨.vanishes (Fin.forall_fin_succ.mpr ⟨h, he⟩)⟩
    · exact ⟨.found 0 h⟩

section
variable [CommRing K] [IsField K] {S : (Fin n → K) → Prop}

/-- Eliminate a single row using only a local inverse witness in Prop. -/
theorem Result.exists_step (hz : ∀ a : K, a = 0 ∨ a ≠ 0)
    (l : LinearMap K (Fin n → K) K) (b : K) (r : Result S) :
    Nonempty (Result (fun x => S x ∧ l x = b)) := by
  cases r with
  | impossible hn => exact ⟨.impossible fun x hx => hn x hx.1⟩
  | family F hs hc =>
    let g := l.comp F.directions
    obtain ⟨p⟩ := pivot_exists hz (fun i => g (Matrix.unitVector K i))
    cases p with
    | found i hi =>
      let e := Matrix.unitVector K i
      obtain ⟨a, ha⟩ := IsField.exists_inv (g e) hi
      have hv : g (a • e) = 1 := by
        rw [g.map_smul, smul_eq_mul, mul_comm, ha]
      exact ⟨Result.normalized l b F hs hc (a • e) hv⟩
    | vanishes h =>
      rcases hz (l F.point + -b) with he | he
      · exact ⟨Result.constant l b F hs hc h (.isTrue ((add_neg_eq_zero_iff _ _).mp he))⟩
      · exact ⟨Result.constant l b F hs hc h
          (.isFalse fun eq => he ((add_neg_eq_zero_iff _ _).mpr eq))⟩

theorem exists_elimination (hz : ∀ a : K, a = 0 ∨ a ≠ 0)
    {k : Nat} (L : Fin k → LinearMap K (Fin n → K) K) (b : Fin k → K) :
    Nonempty (Result (fun x => ∀ i, L i x = b i)) := by
  induction k with
  | zero => exact ⟨.family ⟨0, LinearMap.id K _⟩ (fun _ i => Fin.elim0 i)
      (fun x _ => ⟨x, zero_add x⟩)⟩
  | succ k ih =>
    obtain ⟨r⟩ := ih (fun i => L i.succ) (fun i => b i.succ)
    obtain ⟨s⟩ := Result.exists_step hz (L 0) (b 0) r
    exact ⟨s.relabel fun _ => and_comm.trans Fin.forall_fin_succ.symm⟩

end

end Elimination

namespace Matrix
open Elimination
variable {K : Type u} {m n : Nat}

/-- Only scalar zero *cases in Prop* are needed for existence of a complete
description. Inverses may stay inside their existential quantifiers. -/
theorem exists_description [CommRing K] [IsField K] (hz : ∀ a : K, a = 0 ∨ a ≠ 0)
    (A : Matrix K m n) (b : Fin m → K) : Nonempty (Result (fun x => A.act x = b)) := by
  obtain ⟨r⟩ := exists_elimination hz (fun i => (LinearMap.proj K i).comp A.toLinearMap) b
  exact ⟨r.relabel fun _ => ⟨fun h => funext h, fun h i => congrFun h i⟩⟩

/-- The converse already follows by testing a one-row system with no
unknowns. No inverse, nontriviality or choice principle is needed here. -/
theorem zero_cases_of_descriptions [Semiring K]
    (h : ∀ (A : Matrix K 1 0) (b : Fin 1 → K), Nonempty (Result (fun x => A.act x = b)))
    (a : K) : a = 0 ∨ a ≠ 0 := by
  obtain ⟨r⟩ := h (zero K 1 0) (fun _ => a)
  cases r with
  | impossible hn =>
    right
    intro e
    apply hn 0
    funext i
    exact e.symm
  | family F hs _ =>
    left
    exact (congrFun (hs 0) 0).symm

theorem descriptions_iff_zero_cases (K : Type u) [CommRing K] [IsField K] :
    (∀ (m n : Nat) (A : Matrix K m n) (b : Fin m → K),
      Nonempty (Result (fun x => A.act x = b))) ↔ ∀ a : K, a = 0 ∨ a ≠ 0 :=
  ⟨fun h => zero_cases_of_descriptions (h 1 0), fun h _ _ => exists_description h⟩

variable [Field K] [DecidableEq K]

/-- A complete parametrization with proofs, or a proof of inconsistency. -/
def solve (A : Matrix K m n) (b : Fin m → K) : Result (fun x => A.act x = b) :=
  (eliminate (fun i => (LinearMap.proj K i).comp A.toLinearMap) b).relabel
    fun _ => ⟨fun h => funext h, fun h i => congrFun h i⟩

/-- One particular solution, using the zero parameter. -/
def solve? (A : Matrix K m n) (b : Fin m → K) : Option (Fin n → K) := (A.solve b).point?

theorem solve?_sound {A : Matrix K m n} {b : Fin m → K} {x : Fin n → K}
    (h : A.solve? b = some x) : A.act x = b :=
  Result.sound (r := A.solve b) h

theorem solve?_eq_none_iff (A : Matrix K m n) (b : Fin m → K) :
    A.solve? b = none ↔ ¬ ∃ x, A.act x = b :=
  (A.solve b).none_iff

end Matrix
end Tsumugi
