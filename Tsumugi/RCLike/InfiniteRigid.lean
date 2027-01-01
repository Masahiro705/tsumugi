import Tsumugi.RCLike.ResidueRigid

/-! A characteristic-two counterexample. Model F₂[T] by polynomials in
the left shift on binary sequences. The lead coefficient is detected by
a single impulse and the degree law is proved directly on sequences. -/
namespace Tsumugi.RCLike.RealPartRigid
universe u v w

/-- Even allowing an infinite first factor with injective doubling
and an arbitrary Boolean ring would force idempotence on the kernel. -/
theorem product_idempotent {R : Type u} {A : Type v} {B : Type w}
    [CommRing R] [CommRing A] [CommRing B] (iso : ProductIso R A B)
    (a : CancelDouble A) (b : BooleanRing B) : IdempotentAtTwo R := by
  intro x hx
  have eq := (cancelDouble_iff.mp a) (iso.fst x) (by rw [← iso.fst.map_add,hx,iso.fst.map_zero])
  apply iso.ext
  · rw [iso.fst.map_mul,eq,zero_mul]
  · rw [iso.snd.map_mul,b]

namespace Shift
abbrev Bit := Fin 2
abbrev Seq := Nat → Bit
abbrev Op := Seq → Seq

-- A literal bit keeps the inductive predicate independent of the ring-law proofs.
def nil : Op := fun _ _ => ⟨0,Nat.succ_pos _⟩
def plus (p q : Op) : Op := fun x i => p x i + q x i
def cons (c : Bit) (p : Op) : Op := fun x i => c*x i + p x (i+1)

inductive Poly : Op → Prop where
  | zero : Poly nil
  | step {p : Op} (c : Bit) (h : Poly p) : Poly (cons c p)

variable {p q : Op}

theorem ident : Poly id := by
  have eq : cons 1 nil = id := by
    funext x i
    change 1*x i + 0 = x i
    rw [one_mul,add_zero]
  exact eq ▸ Poly.step 1 .zero

theorem Poly.add (hp : Poly p) (hq : Poly q) : Poly (plus p q) := by
  induction hp generalizing q with
  | zero =>
    have eq : plus nil q = q := funext fun x => funext fun i => zero_add (q x i)
    rwa [eq]
  | @step p c _ ih =>
    cases hq with
    | zero =>
      have eq : plus (cons c p) nil = cons c p := funext fun x => funext fun i =>
        add_zero (cons c p x i)
      rw [eq]
      exact .step c (by assumption)
    | @step q d h =>
      have eq : plus (cons c p) (cons d q) = cons (c+d) (plus p q) := by
        funext x i
        unfold plus cons
        rw [add_add_add_comm,add_mul]
      rw [eq]
      exact .step _ (ih h)

theorem Poly.comp (hp : Poly p) (hq : Poly q) : Poly (p ∘ q) := by
  induction hp with
  | zero => exact .zero
  | @step p c _ ih =>
    have casesBit : ∀ b : Bit, b = 0 ∨ b = 1 := by decide
    rcases casesBit c with rfl | rfl
    · have eq : cons 0 p ∘ q = cons 0 (p ∘ q) := by
        funext x i
        change 0*q x i + p (q x) (i+1) = 0*x i + p (q x) (i+1)
        rw [zero_mul,zero_mul]
      rw [eq]
      exact .step 0 ih
    · have eq : cons 1 p ∘ q = plus q (cons 0 (p ∘ q)) := by
        funext x i
        change 1*q x i + p (q x) (i+1) = q x i + (0*x i + p (q x) (i+1))
        rw [one_mul,zero_mul,zero_add]
      rw [eq]
      exact hq.add (.step 0 ih)

theorem Poly.onZero (hp : Poly p) (i : Nat) : p (fun _ => 0) i = 0 := by
  induction hp generalizing i with
  | zero => rfl
  | step c _ ih => rw [cons,mul_zero,ih,zero_add]

theorem Poly.distrib (hp : Poly p) (x y : Seq) (i : Nat) :
    p (fun j => x j + y j) i = p x i + p y i := by
  induction hp generalizing i with
  | zero => exact (zero_add (0 : Bit)).symm
  | step c _ ih => unfold cons; rw [mul_add,ih,add_add_add_comm]

theorem Poly.horner (hp : Poly p) (c : Bit) (x y : Seq) (i : Nat) :
    p (fun j => c*x j + y (j+1)) i = c*p x i + p y (i+1) := by
  induction hp generalizing i with
  | zero => change 0 = c*(0 : Bit)+0; rw [mul_zero,zero_add]
  | step d _ ih =>
    unfold cons
    rw [mul_add,ih,add_add_add_comm,mul_left_comm d c,← mul_add]

theorem Poly.commute (hp : Poly p) (hq : Poly q) (x : Seq) (i : Nat) :
    p (q x) i = q (p x) i := by
  induction hp generalizing i with
  | zero => exact (hq.onZero _).symm
  | @step p c _ ih =>
    change c*q x i + p (q x) (i+1) = q (fun j => c*x j + p x (j+1)) i
    rw [hq.horner,ih]

def Ring := {p : Op // Poly p}

theorem ext {a b : Ring} (h : ∀ x i, a.val x i = b.val x i) : a = b :=
  Subtype.ext (funext fun x => funext fun i => h x i)

instance : CommRing Ring where
  zero := ⟨nil,.zero⟩
  one := ⟨id,ident⟩
  add p q := ⟨plus p.val q.val,p.property.add q.property⟩
  neg p := p
  mul p q := ⟨p.val ∘ q.val,p.property.comp q.property⟩
  add_assoc p q r := ext fun x i => add_assoc (p.val x i) (q.val x i) (r.val x i)
  add_comm p q := ext fun x i => add_comm (p.val x i) (q.val x i)
  zero_add p := ext fun x i => zero_add (p.val x i)
  neg_add_cancel p := ext fun x i => (by decide : ∀ a : Bit, a+a = 0) (p.val x i)
  mul_assoc _ _ _ := rfl
  mul_comm p q := ext (p.property.commute q.property)
  one_mul _ := rfl
  mul_one _ := rfl
  mul_add p q r := ext fun x i => p.property.distrib (q.val x) (r.val x) i
  add_mul _ _ _ := rfl
  zero_mul _ := rfl
  mul_zero p := ext fun _ i => p.property.onZero i


/-- If the first d entries vanish, the output at the start of the
window is exactly its entry at offset d. -/
def Lead (p : Op) (d : Nat) : Prop :=
  ∀ (x : Seq) (i : Nat), (∀ j, j < d → x (i+j) = 0) → p x i = x (i+d)

theorem Poly.lead (hp : Poly p) : p = nil ∨ ∃ d, Lead p d := by
  induction hp with
  | zero => exact .inl rfl
  | @step p c _ ih =>
    rcases ih with rfl | ⟨d,t⟩
    · rcases (by decide : ∀ a : Bit, a = 0 ∨ a = 1) c with rfl | rfl
      · left
        funext x i
        change 0*x i+0 = 0
        rw [zero_mul,add_zero]
      · right
        refine ⟨0,fun x i _ => ?_⟩
        change 1*x i+0 = x i
        rw [one_mul,add_zero]
    · right
      refine ⟨d+1,fun x i hx => ?_⟩
      have z : x i = 0 := hx 0 (Nat.succ_pos _)
      rw [cons,z,mul_zero,zero_add,t, Nat.add_right_comm,Nat.add_assoc]
      intro j l
      rw [Nat.add_right_comm,Nat.add_assoc]
      exact hx (j+1) (Nat.succ_lt_succ l)

theorem Lead.comp {d e : Nat} (a : Lead p d) (b : Lead q e) : Lead (p ∘ q) (d+e) := by
  intro x i hx
  have atOffset (j : Nat) (l : j ≤ d) : q x (i+j) = x (i+(j+e)) := by
    rw [b,Nat.add_assoc]
    intro k t
    rw [Nat.add_assoc]
    exact hx _ (Nat.add_lt_add_of_le_of_lt l t)
  change p (q x) i = _
  rw [a,atOffset d (Nat.le_refl _)]
  intro j l
  rw [atOffset j (Nat.le_of_lt l)]
  exact hx _ (Nat.add_lt_add_right l e)

private def pulse (n : Nat) : Seq := fun i => if i = n then 1 else 0

private theorem nonzero_lead {d : Nat} (a : Lead p d) : p ≠ nil := by
  intro h
  have t := a (pulse d) 0 (fun j l => by
    rw [Nat.zero_add]; exact ite_eq_right (Nat.ne_of_lt l))
  rw [h,Nat.zero_add] at t
  exact (by decide : (0 : Bit) ≠ 1) (t.trans (ite_eq_left rfl))

theorem unit_eq_one (a : Ring) (u : Quadratic.IsUnit a) : a = 1 := by
  obtain ⟨b,hb⟩ := u
  have eq : a.val ∘ b.val = id := congrArg Subtype.val hb
  have idLead : Lead id 0 := fun _ _ _ => rfl
  rcases a.property.lead with ha | ⟨d,t⟩
  · rw [ha] at eq
    exact (nonzero_lead idLead eq.symm).elim
  rcases b.property.lead with h | ⟨e,s⟩
  · rw [h] at eq
    have z : a.val ∘ nil = nil := funext fun _ => funext a.property.onZero
    exact (nonzero_lead idLead (eq.symm.trans z)).elim
  cases d with
  | zero => exact ext fun x i => t x i (fun _ l => (Nat.not_lt_zero _ l).elim)
  | succ d =>
    have w := t.comp s
    rw [eq] at w
    have l : 0 < d+1+e := Nat.lt_add_right _ (Nat.succ_pos _)
    have c := w (pulse (d+1+e)) 0 (fun j k => by
      rw [Nat.zero_add]; exact ite_eq_right (Nat.ne_of_lt k))
    rw [Nat.zero_add] at c
    exact ((by decide : (0 : Bit) ≠ 1)
      ((ite_eq_right (Nat.ne_of_lt l) : pulse (d+1+e) 0 = 0).symm.trans (c.trans (ite_eq_left rfl)))).elim

theorem rigid : RealPartRigid Ring := by
  intro a _ hu
  exact add_left_cancel ((unit_eq_one _ hu).trans (add_zero 1).symm)

def T : Ring := ⟨cons 0 id,.step 0 ident⟩

theorem obstruction : ¬ IdempotentAtTwo Ring := by
  intro h
  have eq := h T (neg_add_cancel T)
  have t := congrArg (fun a : Ring => a.val (pulse 2) 0) eq
  exact (by decide : (1 : Bit) ≠ 0) t

theorem infinite (n : Nat) : ¬ HasOrder Ring n :=
  fun h => obstruction ((iff_idempotent h).mp rigid)

theorem no_product {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (a : CancelDouble A) (b : BooleanRing B) : ¬ Nonempty (ProductIso Ring A B) :=
  fun ⟨iso⟩ => obstruction (product_idempotent iso a b)

end Shift
end Tsumugi.RCLike.RealPartRigid
