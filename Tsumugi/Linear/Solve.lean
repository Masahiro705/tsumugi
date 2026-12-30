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
variable {K : Type u} [Field K] {m n : Nat}

structure Family (K : Type u) [Field K] (n : Nat) where
  point : Fin n → K
  directions : LinearMap K (Fin n → K) (Fin n → K)

namespace Family
variable (F : Family K n) (l : LinearMap K (Fin n → K) K) (b : K) (v t : Fin n → K)

def eval (t : Fin n → K) : Fin n → K := F.point + F.directions t

theorem eval_zero : F.eval 0 = F.point := by rw [eval, F.directions.map_zero, add_zero]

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

def step [DecidableEq K] (l : LinearMap K (Fin n → K) K) (b : K) :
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
      .family (F.cut l b v).cache
        (by rw [Family.cache_eq]; exact fun t => ⟨(F.cut_old l b v t).elim fun s he => he ▸ hs s, F.cut_new l b v t hv⟩)
        (by
          rw [Family.cache_eq]
          intro x hx
          obtain ⟨t, rfl⟩ := hc x hx.1
          exact ⟨t, F.cut_fixed l b v t hx.2⟩)
    | .vanishes hz =>
      have same (t) : l (F.eval t) = l F.point := by
        have h : l (F.directions t) = 0 := vanishes g hz t
        rw [Family.eval, l.map_add, h, add_zero]
      if h : l F.point = b then
        .family F (fun t => ⟨hs t, (same t).trans h⟩) (fun x hx => hc x hx.1)
      else
        .impossible (by
          intro x hx
          obtain ⟨t, rfl⟩ := hc x hx.1
          exact h ((same t).symm.trans hx.2))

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

def eliminate [DecidableEq K] : {k : Nat} → (L : Fin k → LinearMap K (Fin n → K) K) →
    (b : Fin k → K) → Result (fun x => ∀ i, L i x = b i)
  | 0, _, _ => .family ⟨0, LinearMap.id K _⟩ (fun _ i => Fin.elim0 i)
      (fun x _ => ⟨x, zero_add x⟩)
  | k+1, L, b =>
    let tail := eliminate (k := k) (fun i => L i.succ) (fun i => b i.succ)
    (tail.step (L 0) (b 0)).relabel fun _ => and_comm.trans Fin.forall_fin_succ.symm

end Elimination

namespace Matrix
open Elimination
variable {K : Type u} [Field K] [DecidableEq K] {m n : Nat}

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
