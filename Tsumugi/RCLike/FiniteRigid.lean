import Tsumugi.RCLike.Rebase
import Tsumugi.Group.Cauchy
import Tsumugi.Group.Finite
import Tsumugi.Linear.Matrix.Radical

/-! Finite real-part rigidity. Finiteness is an exact cardinality in Prop.
No equality instance or choice of a global enumeration is required. -/
namespace Tsumugi.RCLike.RealPartRigid

open Matrix.Radical
universe u v w
variable {R : Type u} [CommRing R] {n : Nat}

private theorem collision {X : Type u} (h : HasOrder X n) (g : Nat → X) :
    ∃ i d, 0 < d ∧ g (i+d) = g i := by
  let S := (HasOrder.fin (n+1)).all
  let P := fun i j : Fin (n+1) => i.val < j.val ∧ g j.val = g i.val
  have test (i j : Fin (n+1)) : P i j ∨ ¬ P i j := by
    rcases Nat.lt_or_ge i.val j.val with l | l
    · exact (h.casesEq (g j.val) (g i.val)).imp (fun e => ⟨l,e⟩) (fun ne e => ne e.2)
    · exact .inr fun e => Nat.not_lt_of_ge l e.1
  have row (i : Fin (n+1)) : (∃ j, P i j) ∨ ¬ ∃ j, P i j := by
    rcases S.search (P := P i) (fun j _ => test i j) with ⟨j,_,e⟩ | no
    · exact .inl ⟨j,e⟩
    · exact .inr fun ⟨j,e⟩ => no j trivial e
  rcases S.search (P := fun i => ∃ j, P i j) (fun i _ => row i) with ⟨i,_,j,l,e⟩ | no
  · exact ⟨i.val,j.val-i.val,Nat.sub_pos_of_lt l,by rwa [Nat.add_sub_of_le (Nat.le_of_lt l)]⟩
  · have k := S.map (fun i => g i.val) (by
      intro i _ j _ e
      apply Fin.ext
      exact Nat.le_antisymm (Nat.le_of_not_gt fun l => no j trivial ⟨i,l,e⟩)
        (Nat.le_of_not_gt fun l => no i trivial ⟨j,l,e.symm⟩))
    exact (Nat.not_succ_le_self _ (k.le h.all fun _ _ => trivial)).elim

/-- A positive idempotent power, also for nonunits. -/
theorem idempotentPower (h : HasOrder R n) (a : R) :
    ∃ k : Nat, pow a (k+1) * pow a (k+1) = pow a (k+1) := by
  obtain ⟨i,d,hd,e⟩ := collision h (pow a)
  have step (j : Nat) (l : i ≤ j) : pow a (j+d) = pow a j := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [Nat.add_right_comm, pow_add a (i+d), e, ← pow_add]
  have repeatStep (j : Nat) (l : i ≤ j) (m : Nat) : pow a (j+d*m) = pow a j := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, step _ (Nat.le_trans l (Nat.le_add_right _ _)), ih]
  have le : i+1 ≤ d*(i+1) := Nat.le_mul_of_pos_left _ hd
  have eq := repeatStep (d*(i+1)) (Nat.le_trans (Nat.le_succ _) le) (i+1)
  rw [pow_add] at eq
  cases he : d*(i+1) with
  | zero => rw [he] at le; exact (Nat.not_succ_le_zero _ le).elim
  | succ k => exact ⟨k,he ▸ eq⟩

theorem unit_of_kernel (h : HasOrder R n) (a : R) (ker : ∀ x, a*x = 0 → x = 0) :
    Quadratic.IsUnit a := by
  have im := h.all.map (a * ·) (by
    intro x _ y _ e
    apply (add_neg_eq_zero_iff x y).mp
    apply ker
    rw [mul_add, mul_neg, e, add_neg_cancel])
  obtain ⟨x,_,eq⟩ := im.of_subset h.all (fun _ _ => trivial) (x := 1) trivial
  exact ⟨x,eq⟩

private theorem power_double {a : R} (ha : a+a = 0) (k : Nat) :
    pow a (k+1) + pow a (k+1) = 0 := by
  rw [pow_succ, ← add_mul, ha, zero_mul]

/-- On the two complementary summands of e = a^(k+1), 1+a+e
acts as a and 1+a respectively. The kernel argument avoids choosing bases. -/
private theorem unit_shift (h : HasOrder R n) {a : R} (ha : a+a = 0)
    (k : Nat) (he : pow a (k+1) * pow a (k+1) = pow a (k+1)) :
    Quadratic.IsUnit (1+(a+pow a (k+1))) := by
  let e := pow a (k+1)
  have de : e+e = 0 := power_double ha k
  apply unit_of_kernel h
  intro x hx
  change (1+(a+e))*x = 0 at hx
  rw [add_mul, one_mul, add_mul, add_comm (a*x), ← add_assoc] at hx
  have ax : a*x = x+e*x := by
    apply add_right_cancel (a := a*x)
    rw [hx, ← add_mul, ha, zero_mul]
  have ex : e*(x+e*x) = 0 := by
    change e*e = e at he
    rw [mul_add, ← mul_assoc, he, ← add_mul, de, zero_mul]
  have p (m : Nat) : pow a (m+1)*x = x+e*x := by
    induction m with
    | zero => rw [pow_succ, pow_zero, mul_one, ax]
    | succ m ih =>
      rw [pow_succ, mul_assoc, ih, mul_add, mul_left_comm a e, ax, ex, add_zero]
  exact add_right_cancel ((p k).symm.trans (zero_add (e*x)).symm)

def IdempotentAtTwo (R : Type u) [CommRing R] : Prop :=
  ∀ a : R, a+a = 0 → a*a = a

theorem of_idempotent (b : IdempotentAtTwo R) : RealPartRigid R := by
  rintro a ha ⟨y,hy⟩
  calc
    a = a*((1+a)*y) := by rw [hy,mul_one]
    _ = 0 := by rw [← mul_assoc,mul_add,mul_one,b a ha,ha,zero_mul]

theorem iff_idempotent (h : HasOrder R n) :
    RealPartRigid R ↔ IdempotentAtTwo R := by
  refine ⟨?_,of_idempotent⟩
  intro rigid a ha
  obtain ⟨k,he⟩ := idempotentPower h a
  have hz := rigid _ (by rw [add_add_add_comm,ha,power_double ha,zero_add])
    (unit_shift h ha k he)
  have heq : a = pow a (k+1) :=
    add_left_cancel (ha.trans hz.symm)
  rw [heq]
  exact he


/-- Use the additive group only at explicit applications of the group API. -/
@[instance_reducible] private def additive (R : Type u) [CommRing R] : Group R where
  one := 0
  mul := (· + ·)
  inv := Neg.neg
  mul_assoc := add_assoc
  one_mul := zero_add
  inv_mul := neg_add_cancel

theorem odd_iff_cancel (h : HasOrder R n) : (¬ 2 ∣ n) ↔ CancelDouble R := by
  rw [cancelDouble_iff]
  constructor
  · intro odd x hx
    have p (k : Nat) : @Group.pow R (additive R) x (2*k) = (0 : R) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Nat.mul_succ]
        change @Group.pow R (additive R) x (2*k) + x + x = 0
        rw [ih,zero_add,hx]
    have e := @Group.pow_order R (additive R) n h x
    have l : n = 2*(n/2)+1 := by
      have a := Nat.mod_add_div n 2
      have c : n % 2 ≠ 0 := fun t => odd (Nat.dvd_of_mod_eq_zero t)
      rw [Nat.mod_two_ne_zero.mp c,Nat.add_comm] at a
      exact a.symm
    rw [l] at e
    change @Group.pow R (additive R) x (2*(n/2)) + x = (0 : R) at e
    rwa [p,zero_add] at e
  · intro hz d
    obtain ⟨x,ne,t⟩ := @Group.cauchy R (additive R) 2 n (by decide) h d
    have eq : (0 : R)+x+x = 0 := @Group.HasPeriod.eq R (additive R) _ _ t
    rw [zero_add] at eq
    exact ne (hz x eq)

def BooleanRing (R : Type u) [CommRing R] : Prop := ∀ a : R, a*a = a

/-- Two unital projections and an actual two-sided inverse to their pairing. -/
structure ProductIso (R : Type u) (A : Type v) (B : Type w)
    [CommRing R] [CommRing A] [CommRing B] where
  fst : ScalarMap R A
  snd : ScalarMap R B
  join : A → B → R
  left (a : A) (b : B) : fst (join a b) = a
  right (a : A) (b : B) : snd (join a b) = b
  recover (x : R) : join (fst x) (snd x) = x

section
variable {A : Type v} {B : Type w} [CommRing A] [CommRing B]

theorem ProductIso.ext (p : ProductIso R A B) {x y : R}
    (a : p.fst x = p.fst y) (b : p.snd x = p.snd y) : x = y :=
  (p.recover x).symm.trans (by rw [a,b,p.recover])

private theorem map_rigid {x y : R} (hx : x+x = 0) (hy : (1+x)*y = 1)
    (f : ScalarMap R A) (hc : RealPartRigid A) : f x = f 0 := by
  rw [f.map_zero]
  apply hc
  · rw [← f.map_add,hx,f.map_zero]
  · exact ⟨f y, by rw [← f.map_one,← f.map_add,← f.map_mul,hy]⟩

theorem ProductIso.of_factors (p : ProductIso R A B)
    (ha : RealPartRigid A) (hb : RealPartRigid B) : RealPartRigid R := by
  rintro x hx ⟨y,hy⟩
  exact p.ext (map_rigid hx hy p.fst ha) (map_rigid hx hy p.snd hb)

def ProductIso.swap (p : ProductIso R A B) : ProductIso R B A :=
  ⟨p.snd,p.fst,fun b a => p.join a b,fun _ _ => p.right _ _,fun _ _ => p.left _ _,p.recover⟩

theorem ProductIso.first (p : ProductIso R A B) (h : RealPartRigid R) : RealPartRigid A := by
  rintro a ha ⟨b,hb⟩
  have hz := h (p.join a 0) (by
    apply p.ext
    · rw [p.fst.map_add,p.left,ha,p.fst.map_zero]
    · rw [p.snd.map_add,p.right,zero_add,p.snd.map_zero])
    ⟨p.join b 1, by
      apply p.ext
      · rw [p.fst.map_mul,p.fst.map_add,p.fst.map_one,p.left,p.left,hb]
      · rw [p.snd.map_mul,p.snd.map_add,p.snd.map_one,p.right,p.right,add_zero,mul_one]⟩
  exact (p.left a 0).symm.trans (by rw [hz,p.fst.map_zero])

theorem ProductIso.iff_factors (p : ProductIso R A B) :
    RealPartRigid R ↔ RealPartRigid A ∧ RealPartRigid B := by
  let q := p.swap
  exact ⟨fun h => ⟨p.first h,q.first h⟩,fun h => p.of_factors h.1 h.2⟩
end

structure Projector (R : Type u) [CommRing R] where
  val : R
  idem : val*val = val

namespace Projector
variable (e : Projector R)

def other : Projector R where
  val := 1 + -e.val
  idem := by
    rw [add_mul,one_mul,neg_mul,mul_add,mul_one,mul_neg,e.idem,add_neg_cancel,neg_zero,add_zero]

theorem total : e.val + e.other.val = 1 := by
  change e.val + (1 + -e.val) = 1
  rw [add_left_comm,add_neg_cancel,add_zero]

theorem orthogonal : e.val * e.other.val = 0 := by
  change e.val * (1 + -e.val) = 0
  rw [mul_add,mul_one,mul_neg,e.idem,add_neg_cancel]

def Part := {x : R // e.val*x = x}

instance : CommRing e.Part where
  zero := ⟨0,mul_zero _⟩
  one := ⟨e.val,e.idem⟩
  add x y := ⟨x.val+y.val,by rw [mul_add,x.property,y.property]⟩
  neg x := ⟨-x.val,by rw [mul_neg,x.property]⟩
  mul x y := ⟨x.val*y.val,by rw [← mul_assoc,x.property]⟩
  add_assoc x y z := Subtype.ext (add_assoc x.val y.val z.val)
  add_comm x y := Subtype.ext (add_comm x.val y.val)
  zero_add x := Subtype.ext (zero_add x.val)
  neg_add_cancel x := Subtype.ext (neg_add_cancel x.val)
  mul_assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)
  mul_comm x y := Subtype.ext (mul_comm x.val y.val)
  one_mul x := Subtype.ext x.property
  mul_one x := Subtype.ext ((mul_comm x.val _).trans x.property)
  mul_add x y z := Subtype.ext (mul_add x.val y.val z.val)
  add_mul x y z := Subtype.ext (add_mul x.val y.val z.val)
  zero_mul x := Subtype.ext (zero_mul x.val)
  mul_zero x := Subtype.ext (mul_zero x.val)

def proj : ScalarMap R e.Part where
  toFun x := ⟨e.val*x,by rw [← mul_assoc,e.idem]⟩
  map_one := Subtype.ext (mul_one _)
  map_add x y := Subtype.ext (mul_add _ x y)
  map_mul x y := Subtype.ext (by
    change e.val*(x*y) = (e.val*x)*(e.val*y)
    rw [mul_mul_mul_comm,e.idem])

def split : ProductIso R e.Part e.other.Part where
  fst := e.proj
  snd := e.other.proj
  join x y := x.val + y.val
  left x y := Subtype.ext (by
    change e.val*(x.val+y.val) = x.val
    rw [mul_add,x.property,← y.property,← mul_assoc,e.orthogonal,zero_mul,add_zero])
  right x y := Subtype.ext (by
    change e.other.val*(x.val+y.val) = y.val
    rw [mul_add,y.property,← x.property,← mul_assoc,mul_comm e.other.val,e.orthogonal,zero_mul,zero_add])
  recover x := by
    change e.val*x+e.other.val*x = x
    rw [← add_mul,e.total,one_mul]

theorem finite (h : HasOrder R n) : ∃ m, HasOrder e.Part m := by
  obtain ⟨m,k⟩ := (h.finite_iff (fun x => e.val*x = x)).mpr (fun _ => h.casesEq _ _)
  exact ⟨m,HasSize.subtype.mp k⟩
end Projector


/-- If an iterate of doubling vanishes, rigidity already kills the first double. -/
theorem descend (b : IdempotentAtTwo R) (x : R) (k : Nat)
    (z : pow (1+1 : R) (k+1)*x = 0) : x+x = 0 := by
  induction k with
  | zero => rwa [pow_succ,pow_zero,mul_one,add_mul,one_mul] at z
  | succ k ih =>
    apply ih
    let y := pow (1+1 : R) (k+1)*x
    have d : y+y = 0 := by
      rw [pow_succ,mul_assoc,add_mul,one_mul] at z
      exact z
    have q : y*y = 0 := by
      change (pow (1+1 : R) (k+1)*x)*y = 0
      rw [pow_succ, mul_assoc (1+1 : R), mul_comm (1+1 : R), mul_assoc, add_mul, one_mul, d, mul_zero]
    exact (b y d).symm.trans q

/-- Every finite commutative ring, independently of rigidity. The second
factor is annihilated by a power of two. -/
theorem twoPrimary (h : HasOrder R n) :
    ∃ (e : Projector R) (m l k : Nat), HasOrder e.Part m ∧ (¬ 2 ∣ m) ∧
      HasOrder e.other.Part l ∧
      (∀ x : e.other.Part, pow (1+1 : R) (k+1)*x.val = 0) ∧
      e.val = pow (1+1 : R) (k+1) := by
  obtain ⟨k,he⟩ := idempotentPower h (1+1 : R)
  let e : Projector R := ⟨_,he⟩
  obtain ⟨m,hm⟩ := e.finite h
  obtain ⟨l,hl⟩ := e.other.finite h
  refine ⟨e,m,l,k,hm,(odd_iff_cancel hm).mpr (cancelDouble_iff.mpr ?_),hl,?_,rfl⟩
  · intro x hx
    have d : x.val+x.val = 0 := congrArg Subtype.val hx
    apply Subtype.ext
    change x.val = 0
    rw [← x.property]
    change pow (1+1 : R) (k+1)*x.val = 0
    rw [pow_succ,mul_comm (1+1 : R),mul_assoc,add_mul,one_mul,d,mul_zero]
  · intro x
    change e.val*x.val = 0
    rw [← x.property,← mul_assoc,e.orthogonal,zero_mul]

/-- External classification, including trivial factors. -/
def OddBoolean (R : Type u) [CommRing R] : Prop :=
  ∃ (A B : Type u) (_ : CommRing A) (_ : CommRing B) (m l : Nat),
    HasOrder A m ∧ (¬ 2 ∣ m) ∧ HasOrder B l ∧ BooleanRing B ∧ Nonempty (ProductIso R A B)

theorem of_oddBoolean (split : OddBoolean R) : RealPartRigid R := by
  obtain ⟨A,B,_,_,_,_,ha,odd,_,hb,⟨p⟩⟩ := split
  exact p.of_factors (realPartRigid_of_cancelDouble ((odd_iff_cancel ha).mp odd))
    (of_idempotent fun a _ => hb a)

theorem classification (h : HasOrder R n) : RealPartRigid R ↔ OddBoolean R := by
  refine ⟨?_,of_oddBoolean⟩
  intro rigid
  have b := (iff_idempotent h).mp rigid
  obtain ⟨e,m,l,k,hm,odd,hl,z,_⟩ := twoPrimary h
  refine ⟨e.Part,e.other.Part,_,_,m,l,hm,odd,hl,?_,⟨e.split⟩⟩
  exact fun x => Subtype.ext (b x.val (descend b x.val k (z x)))


/-- The summands are intrinsic, independent of the exponent used to find e.
Their underlying ideals are the image and the kernel of doubling. -/
theorem canonical (h : HasOrder R n) (rigid : RealPartRigid R) :
    ∃ e : Projector R, (∀ x, e.val*x = x ↔ ∃ y, x = y+y) ∧
      (∀ x, e.other.val*x = x ↔ x+x = 0) ∧
      (∀ f : Projector R, (∀ x, f.val*x = x ↔ ∃ y, x = y+y) → f = e) := by
  have b := (iff_idempotent h).mp rigid
  obtain ⟨e,_,_,k,_,_,_,z,he⟩ := twoPrimary h
  have complement (x : R) : e.val*x + e.other.val*x = x := by
    rw [← add_mul,e.total,one_mul]
  have kill (x : R) : e.other.val*x + e.other.val*x = 0 :=
    descend b _ k (z (e.other.proj x))
  have image : ∀ x, e.val*x = x ↔ ∃ y, x = y+y := by
    intro x
    constructor
    · intro hx
      refine ⟨pow (1+1 : R) k*x,?_⟩
      rw [← add_mul]
      exact hx.symm.trans (by rw [he,pow_succ,add_mul,one_mul])
    · rintro ⟨y,rfl⟩
      have t := complement (y+y)
      rwa [mul_add e.other.val,kill,add_zero] at t
  refine ⟨e,image,?_,?_⟩
  · intro x
    constructor
    · intro hx
      have t := kill x
      rwa [hx] at t
    · intro hx
      have s : e.val*x = 0 := by
        rw [he,pow_succ,mul_comm (1+1 : R),mul_assoc,add_mul,one_mul,hx,mul_zero]
      have t := complement x
      rwa [s,zero_add] at t
  · intro f hf
    have u := (image f.val).mpr ((hf f.val).mp f.idem)
    have v := (hf e.val).mpr ((image e.val).mp e.idem)
    have eq := u.symm.trans ((mul_comm _ _).trans v)
    cases f; cases e; cases eq; rfl

theorem frame_iff {K : Type v} [CommRing K] {s : ScalarMap R K}
    (F : Frame s) (hi : IsComplex s F.I) (h : HasOrder R n) :
    (∀ (G : Frame s) (x : K), F.re x = G.re x) ↔ OddBoolean R :=
  (F.re_independent_iff hi).trans (classification h)

end Tsumugi.RCLike.RealPartRigid
