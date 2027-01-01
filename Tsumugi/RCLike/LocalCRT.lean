import Tsumugi.RCLike.FiniteRigid

/-! Recursive CRT into nonzero finite local rings. A zero ring corresponds
to the empty product. Each internal node records both maps and the inverse. -/
namespace Tsumugi.RCLike.RealPartRigid
open Matrix.Radical Quadratic
universe u
variable {R : Type u} [CommRing R] {n : Nat}

theorem Projector.kernels (e : Projector R) (x : R) :
    (e.proj x = 0 ↔ ∃ y, x = e.other.val*y) ∧
    (e.other.proj x = 0 ↔ ∃ y, x = e.val*y) := by
  have sum : e.val*x+e.other.val*x = x := by rw [← add_mul,e.total,one_mul]
  constructor
  · constructor
    · intro h
      have hx : e.val*x = 0 := congrArg Subtype.val h
      rw [hx,zero_add] at sum
      exact ⟨x,sum.symm⟩
    · rintro ⟨y,rfl⟩
      apply Subtype.ext
      change e.val*(e.other.val*y) = 0
      rw [← mul_assoc,e.orthogonal,zero_mul]
  · constructor
    · intro h
      have hx : e.other.val*x = 0 := congrArg Subtype.val h
      rw [hx,add_zero] at sum
      exact ⟨x,sum.symm⟩
    · rintro ⟨y,rfl⟩
      apply Subtype.ext
      change e.other.val*(e.val*y) = 0
      rw [← mul_assoc,mul_comm e.other.val,e.orthogonal,zero_mul]

private theorem smaller (h : HasOrder R n) (e : Projector R) (ne : e.val ≠ 1) :
    ∃ m, m < n ∧ HasOrder e.Part m := by
  obtain ⟨m,hm⟩ := e.finite h
  have t := HasSize.subtype.mpr (show HasOrder {x : R // e.val*x = x} m from hm)
  refine ⟨m,Nat.lt_of_le_of_ne (t.le h.all fun _ _ => trivial) ?_,hm⟩
  intro eq
  subst m
  have e1 : e.val*1 = 1 := t.of_subset h.all (fun _ _ => trivial) (x := 1) trivial
  exact ne ((mul_one e.val).symm.trans e1)

def LocalRing (R : Type u) [CommRing R] : Prop :=
  (0 : R) ≠ 1 ∧ ∀ x : R, IsUnit x ∨ IsUnit (1 + -x)

private theorem local_idem (loc : LocalRing R) (a : R) (ha : a*a = a) :
    a = 0 ∨ a = 1 := by
  rcases loc.2 a with ⟨b,hb⟩ | ⟨b,hb⟩
  · right
    calc
      a = a*(a*b) := by rw [hb,mul_one]
      _ = 1 := by rw [← mul_assoc,ha,hb]
  · left
    calc
      a = a*((1 + -a)*b) := by rw [hb,mul_one]
      _ = 0 := by rw [← mul_assoc,mul_add,mul_one,mul_neg,ha,add_neg_cancel,zero_mul]

private theorem local_of_trivial (h : HasOrder R n) (ne : (0 : R) ≠ 1)
    (t : ∀ x : R, x*x = x → x = 0 ∨ x = 1) : LocalRing R := by
  refine ⟨ne,fun x => ?_⟩
  obtain ⟨k,he⟩ := idempotentPower h x
  rcases t _ he with z | u
  · right
    apply unit_of_kernel h
    intro y hy
    rw [add_mul,one_mul,neg_mul] at hy
    have xy := (add_neg_eq_zero_iff _ _).mp hy
    have p (m : Nat) : pow x m*y = y := by
      induction m with
      | zero => exact one_mul _
      | succ m ih => rw [pow_succ,mul_assoc,ih,← xy]
    have eq := p (k+1)
    rw [z,zero_mul] at eq
    exact eq.symm
  · exact .inl ⟨pow x k,u⟩

/-- An actual binary product isomorphism at each split, with nontrivial
local leaves. P is an extra property required of every leaf. -/
inductive LocalProduct (P : ∀ (S : Type u) [CommRing S], Prop) :
    ∀ (S : Type u) [CommRing S], Prop where
  | empty {S : Type u} [CommRing S] (z : (0 : S) = 1) : LocalProduct P S
  | leaf {S : Type u} [CommRing S] {m : Nat} (size : HasOrder S m)
      (loc : LocalRing S) (good : P S) : LocalProduct P S
  | node {S A B : Type u} [CommRing S] [CommRing A] [CommRing B]
      (iso : ProductIso S A B) (a : LocalProduct P A) (b : LocalProduct P B) :
      LocalProduct P S

/-- Every finite commutative ring is a finite product of local rings. -/
theorem localCRT (h : HasOrder R n) : LocalProduct (fun _ [_] => True) R := by
  induction n using natStrongInduction generalizing R with
  | ind n ih =>
    rcases h.casesEq 0 1 with z | ne
    · exact .empty z
    let P := fun a : R => a*a = a ∧ a ≠ 0 ∧ a ≠ 1
    have test (x : R) : P x ∨ ¬ P x := by
      rcases h.casesEq (x*x) x with e | e
      · rcases h.casesEq x 0 with a | a
        · exact .inr fun p => p.2.1 a
        rcases h.casesEq x 1 with b | b
        · exact .inr fun p => p.2.2 b
        exact .inl ⟨e,a,b⟩
      · exact .inr fun p => e p.1
    rcases h.all.search (P := P) (fun x _ => test x) with ⟨x,_,e,a,b⟩ | no
    · let p : Projector R := ⟨x,e⟩
      have nc : p.other.val ≠ 1 := by
        intro eq
        have s := p.orthogonal
        rw [eq,mul_one] at s
        exact a s
      obtain ⟨i,l,hi⟩ := smaller h p b
      obtain ⟨j,k,hj⟩ := smaller h p.other nc
      exact .node p.split (ih i l hi) (ih j k hj)
    · refine .leaf h (local_of_trivial h ne ?_) trivial
      intro x e
      rcases h.casesEq x 0 with a | a
      · exact .inl a
      exact .inr ((h.casesEq x 1).resolve_right fun b => no x trivial ⟨e,a,b⟩)

def GoodLocal (R : Type u) [CommRing R] : Prop :=
  (∃ m, HasOrder R m ∧ ¬ 2 ∣ m) ∨ (∀ x : R, x = 0 ∨ x = 1)

theorem local_iff (h : HasOrder R n) (loc : LocalRing R) :
    RealPartRigid R ↔ GoodLocal R := by
  constructor
  · intro rigid
    obtain ⟨k,he⟩ := idempotentPower h (1+1 : R)
    rcases local_idem loc _ he with z | t
    · right
      intro x
      have b := (iff_idempotent h).mp rigid
      exact local_idem loc x (b x (descend b x k (by rw [z,zero_mul])))
    · left
      refine ⟨n,h,(odd_iff_cancel h).mpr (cancelDouble_iff.mpr ?_)⟩
      intro x hx
      have s : pow (1+1 : R) (k+1)*x = 0 := by
        rw [pow_succ,mul_comm (1+1 : R),mul_assoc,add_mul,one_mul,hx,mul_zero]
      rwa [t,one_mul] at s
  · rintro (⟨_,hm,d⟩ | two)
    · exact realPartRigid_of_cancelDouble ((odd_iff_cancel hm).mp d)
    · apply of_idempotent
      intro a _
      rcases two a with rfl | rfl
      · exact zero_mul _
      · exact one_mul _

theorem localClassification (h : HasOrder R n) :
    RealPartRigid R ↔ LocalProduct GoodLocal R := by
  constructor
  · intro rigid
    have p := localCRT h
    clear h
    induction p with
    | empty z => exact .empty z
    | leaf s l _ => exact .leaf s l ((local_iff s l).mp rigid)
    | node iso _ _ ih jh =>
      obtain ⟨a,b⟩ := iso.iff_factors.mp rigid
      exact .node iso (ih a) (jh b)
  · intro p
    clear h
    induction p with
    | empty z =>
      intro a _ _
      exact (mul_one a).symm.trans (by rw [← z,mul_zero])
    | leaf s l g => exact (local_iff s l).mpr g
    | node iso _ _ ih jh => exact iso.of_factors ih jh


/-- Every leaf of a finite Boolean ring has exactly its two distinct
constants. The tree includes the zero-ring case with no leaves. -/
theorem booleanCRT (h : HasOrder R n) (b : BooleanRing R) :
    LocalProduct (fun S [_] => ∀ x : S, x = 0 ∨ x = 1) R := by
  have p := localCRT h
  clear h
  induction p with
  | empty z => exact .empty z
  | leaf s l _ => exact .leaf s l (fun x => local_idem l x (b x))
  | node iso _ _ ih jh =>
    apply LocalProduct.node iso
    · apply ih
      intro x
      have eq := congrArg iso.fst (b (iso.join x 0))
      rwa [iso.fst.map_mul,iso.left] at eq
    · apply jh
      intro y
      have eq := congrArg iso.snd (b (iso.join 0 y))
      rwa [iso.snd.map_mul,iso.right] at eq

theorem ProductIso.order {A B : Type u} [CommRing A] [CommRing B] {m l : Nat}
    (iso : ProductIso R A B) (a : HasOrder A m) (b : HasOrder B l) :
    HasOrder R (m*l) := by
  apply a.all.fibers iso.fst (fun _ _ => trivial)
  intro x _
  have f := b.all.map (iso.join x) (by
    intro y _ z _ eq
    exact (iso.right x y).symm.trans (by rw [eq,iso.right]))
  apply f.congr
  intro r
  constructor
  · rintro ⟨y,_,rfl⟩
    exact ⟨trivial,iso.left x y⟩
  · rintro ⟨_,rfl⟩
    exact ⟨iso.snd r,trivial,iso.recover r⟩

theorem booleanOrder (h : HasOrder R n) (b : BooleanRing R) : ∃ s : Nat, n = 2^s := by
  have p := booleanCRT h b
  clear b
  suffices ∃ s : Nat, HasOrder R (2^s) from
    this.elim fun s hs => ⟨s,h.all.unique hs.all⟩
  clear h
  induction p with
  | @empty S _ z =>
    refine ⟨0,(HasSize.single (0 : S)).congr fun x => ⟨fun _ => trivial,fun _ => ?_⟩⟩
    exact (mul_one x).symm.trans (by rw [← z,mul_zero])
  | @leaf S _ _ _ loc t =>
    have one := (HasSize.single (1 : S)).insert (x := 0) loc.1
    exact ⟨1,one.congr fun x => ⟨fun _ => trivial,fun _ => t x⟩⟩
  | node iso _ _ ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    exact ⟨a+b,by rw [Nat.pow_add];exact iso.order ha hb⟩

theorem sizeClassification (h : HasOrder R n) (rigid : RealPartRigid R) :
    ∃ (A B : Type u) (_ : CommRing A) (_ : CommRing B) (m s : Nat),
      HasOrder A m ∧ (¬ 2 ∣ m) ∧ HasOrder B (2^s) ∧ BooleanRing B ∧
      Nonempty (ProductIso R A B) ∧ n = m * 2^s := by
  obtain ⟨A,B,_,_,m,l,ha,odd,hb,b,⟨iso⟩⟩ := (classification h).mp rigid
  obtain ⟨s,rfl⟩ := booleanOrder hb b
  exact ⟨A,B,_,_,m,s,ha,odd,hb,b,⟨iso⟩,h.all.unique (iso.order ha hb).all⟩

end Tsumugi.RCLike.RealPartRigid
