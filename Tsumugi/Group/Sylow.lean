import Tsumugi.Group.SylowExistence

/-! Sylow containment, conjugacy and counting. The fixed-point argument
is applied first on G/P and then inside the normalizer of P. -/

namespace Tsumugi.Subgroup
open Group
universe u
variable {G : Type u} [Group G] {p n a m : Nat} {H K P Q : Subgroup G}

theorem IsSylow.cosets (h : P.IsSylow p) : ∃ m, HasOrder P.Cosets m ∧ ¬ p ∣ m := by
  obtain ⟨a,m,g,k,t⟩ := h.size
  obtain ⟨i,r,e⟩ := lagrange g k
  rw [Nat.mul_comm i] at e
  exact ⟨m,(Nat.mul_left_cancel (order_pos k) e).symm ▸ r,t⟩

theorem IsPGroup.le_conjugate (h : H.IsPGroup p) (q : Q.IsSylow p) :
    ∃ g, H ≤ conjugate g Q := by
  obtain ⟨a,k⟩ := h.2
  obtain ⟨m,s,t⟩ := q.cosets
  obtain ⟨x,_,hx⟩ := (Action.onCosets Q).fixed_of_not_dvd h.1 k s.all
    (fun _ _ _ _ => trivial) t
  obtain ⟨g,rfl⟩ := Q.coset_surj x
  exact ⟨g,fun x k => (Action.coset_fixed_iff H Q g).mp hx x k⟩

theorem IsPGroup.le_sylow (h : H.IsPGroup p) (g : HasOrder G n) :
    ∃ P : Subgroup G, P.IsSylow p ∧ H ≤ P := by
  obtain ⟨Q,q⟩ := sylow_exists h.1 g
  obtain ⟨x,k⟩ := h.le_conjugate q
  exact ⟨_,q.conjugate x,k⟩

theorem sylow_conjugate (h : P.IsSylow p) (k : Q.IsSylow p) :
    ∃ g, conjugate g P = Q := by
  obtain ⟨a,m,g,u,t⟩ := h.size
  obtain ⟨x,hx⟩ := k.pGroup.le_conjugate h
  exact ⟨x,(eq_of_le (k.order g t) (conjugate_size x u) hx).symm⟩

theorem IsSylow.maximal (h : P.IsSylow p) (k : H.IsPGroup p) (le : P ≤ H) : H = P := by
  obtain ⟨a,m,g,r,t⟩ := h.size
  obtain ⟨Q,q,v⟩ := k.le_sylow g
  have e := eq_of_le r (q.order g t) (fun _ u => v (le u))
  exact antisymm (e.symm ▸ v) le

theorem isSylow_iff_maximal (g : HasOrder G n) :
    P.IsSylow p ↔ P.IsPGroup p ∧ ∀ H : Subgroup G, H.IsPGroup p → P ≤ H → H = P := by
  constructor
  · exact fun h => ⟨h.pGroup,fun _ k => h.maximal k⟩
  · rintro ⟨h,k⟩
    obtain ⟨Q,q,t⟩ := h.le_sylow g
    exact k Q q.pGroup t ▸ q

theorem IsSylow.normal_iff_unique (h : P.IsSylow p) :
    P.Normal ↔ ∀ Q : Subgroup G, Q.IsSylow p → Q = P := by
  constructor
  · intro k Q q
    obtain ⟨g,rfl⟩ := sylow_conjugate h q
    exact normal_iff.mp k g
  · exact fun k => normal_iff.mpr fun g => k _ (h.conjugate g)

/-- The finite index inside the normalizer is a divisor of the cofactor.
This argument does not choose a transversal. -/
theorem IsSylow.relative_index (h : Q.IsSylow p)
    (k : HasSize K.carrier n) (le : Q ≤ K) :
    ∃ i, HasSize (fun c => ∃ x, x ∈ K ∧ Q.coset x = c) i ∧ ¬ p ∣ i := by
  obtain ⟨a,m,g,r,t⟩ := h.size
  obtain ⟨i,c,e⟩ := lagrange_relative r k le
  have d := order_dvd g k
  rw [e,Nat.mul_comm i] at d
  exact ⟨i,c,fun b => t (Nat.dvd_trans b (Nat.dvd_of_mul_dvd_mul_left (order_pos r) d))⟩

theorem IsSylow.normalizer_size (q : Q.IsSylow p) : ∃ b, HasSize Q.normalizer.carrier b := by
  obtain ⟨a,m,g,r,_⟩ := q.size
  exact g.all.filter _ (fun _ _ => trivial)
    (fun x _ => eq_cases g (conjugate_size x r) r)

theorem IsPGroup.le_of_normalizes (h : H.IsPGroup p) (q : Q.IsSylow p)
    (le : H ≤ Q.normalizer) : H ≤ Q := by
  obtain ⟨a,u⟩ := h.2
  obtain ⟨b,r⟩ := q.normalizer_size
  obtain ⟨i,s,t⟩ := q.relative_index r (le_normalizer Q)
  have iv : (Action.onCosets Q).Invariant H (fun c => ∃ x, x ∈ Q.normalizer ∧ Q.coset x = c) := by
    rintro x hx _ ⟨y,hy,rfl⟩
    exact ⟨_,Q.normalizer.mul_mem (le hx) hy,rfl⟩
  obtain ⟨_,⟨g,hg,rfl⟩,v⟩ := (Action.onCosets Q).fixed_of_not_dvd h.1 u s iv t
  have w : H ≤ conjugate g Q := fun x hx => (Action.coset_fixed_iff H Q g).mp v x hx
  exact (show conjugate g Q = Q from hg) ▸ w

theorem sylow_fixed_iff (h : P.IsSylow p) (q : Q.IsSylow p) :
    (Action.onSubgroups G).Fixed P Q ↔ Q = P := by
  constructor
  · intro k
    exact h.maximal q.pGroup (h.pGroup.le_of_normalizes q (fun x hx => k x hx))
  · intro e
    subst Q
    exact fun _ hx => P.le_normalizer hx

theorem IsSylow.orbit_iff (h : P.IsSylow p) (Q : Subgroup G) :
    (Action.onSubgroups G).orbit P Q ↔ Q.IsSylow p :=
  ⟨fun ⟨g,e⟩ => e ▸ h.conjugate g,fun q => sylow_conjugate h q⟩

/-- Simultaneously count *all* Sylow subgroups and identify that number
as the index of the normalizer, a divisor of the p-free part. -/
theorem IsSylow.count (h : P.IsSylow p) (g : HasOrder G (p^a*m)) (t : ¬ p ∣ m) :
    ∃ r b, HasSize (fun Q : Subgroup G => Q.IsSylow p) r ∧
      HasSize P.normalizer.carrier b ∧ HasOrder P.normalizer.Cosets r ∧
      p^a*m = r*b ∧ r ∣ m ∧ r % p = 1 := by
  have k := h.order g t
  let A := Action.onSubgroups G
  obtain ⟨r,u⟩ := g.all.image (fun x => A.act x P) (fun x _ y _ =>
    eq_cases g (conjugate_size x k) (conjugate_size y k))
  have o : HasSize (A.orbit P) r := u.congr fun Q =>
    ⟨fun ⟨x,_,e⟩ => ⟨x,e⟩,fun ⟨x,e⟩ => ⟨x,trivial,e⟩⟩
  have s := o.congr h.orbit_iff
  obtain ⟨b,w⟩ := h.normalizer_size
  have e := A.card_orbit_stabilizer g o w
  obtain ⟨i,j,d⟩ := lagrange g w
  have eq := Nat.mul_right_cancel (order_pos w) (d.symm.trans e)
  have div : r ∣ m := by
    obtain ⟨z,hz⟩ := dvd_of_le k w P.le_normalizer
    rw [hz,Nat.mul_left_comm] at e
    exact ⟨z,Nat.mul_left_cancel (order_pos k) e⟩
  have iv : A.Invariant P (fun Q => Q.IsSylow p) := fun x _ _ y => y.conjugate x
  obtain ⟨c,l,v,f⟩ := A.fixed_count h.prime k s iv
  have c1 : c = 1 := v.unique ((HasSize.single P).congr fun Q =>
    ⟨fun z => by subst Q; exact ⟨h,(sylow_fixed_iff h h).mpr rfl⟩,
      fun z => (sylow_fixed_iff h z.1).mp z.2⟩)
  refine ⟨r,b,s,w,eq ▸ j,e,div,?_⟩
  rw [f,c1,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h.prime.gt]

theorem sylow_count (hp : Prime p) (g : HasOrder G (p^a*m)) (t : ¬ p ∣ m) :
    ∃ r, HasSize (fun Q : Subgroup G => Q.IsSylow p) r ∧ r ∣ m ∧ r % p = 1 := by
  obtain ⟨P,h⟩ := sylow_exists hp g
  obtain ⟨r,_,s,_,_,_,d,e⟩ := h.count g t
  exact ⟨r,s,d,e⟩

end Tsumugi.Subgroup
