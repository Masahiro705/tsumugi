import Tsumugi.Group.Counting

/-! The class equation with an actual finite list of orbit representatives
and orbit sizes under an existential quantifier. -/
namespace Tsumugi.Action
universe u v
variable {G : Type u} [Group G] {X : Type v} {H : Subgroup G}
  {s : X → Prop} {a n p : Nat}
variable (A : Action G X)

/-- Representatives are in the set, their orbits are disjoint and exhaustive,
and each recorded integer is the size of that orbit. -/
structure Decomposition (H : Subgroup G) (s : X → Prop) (l : List (X × Nat)) : Prop where
  sizes : ∀ z, z ∈ l → s z.1 ∧ HasSize (A.orbitOn H z.1) z.2
  apart : l.Pairwise (fun i j => ¬ A.orbitOn H i.1 j.1)
  covers : ∀ x, s x → ∃ z, z ∈ l ∧ A.orbitOn H z.1 x

theorem decompose (h : HasSize H.carrier n) (k : HasSize s a) (iv : A.Invariant H s) :
    ∃ l, A.Decomposition H s l ∧ a = (l.map Prod.snd).sum := by
  induction a using natStrongInduction generalizing s with
  | ind a ih =>
    cases a with
    | zero =>
      exact ⟨[],⟨fun _ e => (List.not_mem_nil e).elim,.nil,
        fun x hx => (k.none x hx).elim⟩,rfl⟩
    | succ a =>
      obtain ⟨x,hx⟩ := k.exists_mem (Nat.succ_pos _)
      obtain ⟨r,b,o,st,e⟩ := A.orbit_count h k iv hx
      obtain ⟨c,d,u,v,t⟩ := k.split (A.orbit_mem_cases h k iv hx)
      have cr : c = r := u.unique (o.congr fun _ => ⟨fun w => by
        obtain ⟨g,hg,rfl⟩ := w; exact ⟨iv hg hx,g,hg,rfl⟩,And.right⟩)
      have pos := o.pos (A.refl H x)
      have rest : A.Invariant H (fun y => s y ∧ ¬ A.orbitOn H x y) := by
        intro g hg y hy
        exact ⟨iv hg hy.1,fun l => hy.2 (A.trans l (A.symm ⟨g,hg,rfl⟩))⟩
      obtain ⟨l,m,q⟩ := ih d (by rw [t,cr]; exact Nat.lt_add_of_pos_left pos) v rest
      refine ⟨(x,r)::l,⟨?_,List.pairwise_cons.mpr ⟨fun z hz => (m.sizes z hz).1.2,m.apart⟩,?_⟩,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | w
        · exact ⟨hx,o⟩
        · exact ⟨(m.sizes _ w).1.1,(m.sizes _ w).2⟩
      · intro y hy
        rcases A.orbit_mem_cases h k iv hx y hy with a | b
        · exact ⟨_,List.mem_cons_self,a⟩
        obtain ⟨z,hz,mz⟩ := m.covers y ⟨hy,b⟩
        exact ⟨z,List.mem_cons_of_mem _ hz,mz⟩
      · rw [List.map_cons,List.sum_cons]
        exact t.trans (congrArg₂' cr q)
where
  congrArg₂' {a b c d : Nat} (e : a = b) (f : c = d) : a+c = b+d := by rw [e,f]

private theorem sum_cases (p : Nat) (l : List (X × Nat)) :
    p ∣ (l.map Prod.snd).sum ∨ ∃ z, z ∈ l ∧ ¬ p ∣ z.2 := by
  induction l with
  | nil => exact .inl (Nat.dvd_zero _)
  | cons x l ih =>
    by_cases hp : p ∣ x.2
    · rcases ih with d | ⟨y,h,k⟩
      · rw [List.map_cons,List.sum_cons]; exact .inl (Nat.dvd_add hp d)
      · exact .inr ⟨y,List.mem_cons_of_mem _ h,k⟩
    · exact .inr ⟨x,List.mem_cons_self,hp⟩

theorem exists_orbit_not_dvd (h : HasSize H.carrier n) (k : HasSize s a)
    (iv : A.Invariant H s) (hn : ¬ p ∣ a) :
    ∃ x, s x ∧ ∃ r b, HasSize (A.orbitOn H x) r ∧
      HasSize (H.inter (A.stabilizer x)).carrier b ∧ n = r*b ∧ ¬ p ∣ r := by
  obtain ⟨l,d,e⟩ := A.decompose h k iv
  obtain ⟨z,hz,t⟩ := (sum_cases p l).resolve_left (fun u => hn (e.symm ▸ u))
  obtain ⟨hx,sz⟩ := d.sizes z hz
  obtain ⟨r,b,o,st,q⟩ := A.orbit_count h k iv hx
  exact ⟨_,hx,r,b,o,st,q,(sz.unique o) ▸ t⟩

theorem fixed_of_not_dvd (hp : Prime p) (h : HasSize H.carrier (p^n))
    (k : HasSize s a) (iv : A.Invariant H s) (hn : ¬ p ∣ a) :
    ∃ x, s x ∧ A.Fixed H x := by
  obtain ⟨x,hx,r,b,o,_,e,t⟩ := A.exists_orbit_not_dvd h k iv hn
  have q : r = 1 := (hp.dvd_pow (n := n) ⟨b,e⟩).resolve_right t
  exact ⟨x,hx,A.orbit_singleton (q ▸ o)⟩

theorem fixed_cases (h : HasSize H.carrier n) (k : HasSize s a)
    (iv : A.Invariant H s) (x : X) (hx : s x) : A.Fixed H x ∨ ¬ A.Fixed H x := by
  rcases h.search (P := fun g => A.act g x ≠ x)
    (fun g hg => (k.eq_cases (iv hg hx) hx).elim
      (fun e => .inr (fun f => f e)) Or.inl) with ⟨g,hg,t⟩ | all
  · exact .inr fun e => t (e g hg)
  · exact .inl fun g hg => (k.eq_cases (iv hg hx) hx).resolve_right (all g hg)

/-- The number of elements equals the number of common fixed points
plus a multiple of p. Empty sets are included. -/
theorem fixed_count (hp : Prime p) (h : HasSize H.carrier (p^n))
    (k : HasSize s a) (iv : A.Invariant H s) :
    ∃ b r, HasSize (fun x => s x ∧ A.Fixed H x) b ∧ a = b + p*r := by
  obtain ⟨b,d,f,t,e⟩ := k.split (A.fixed_cases h k iv)
  have rest : A.Invariant H (fun y => s y ∧ ¬ A.Fixed H y) := by
    intro g hg y hy
    refine ⟨iv hg hy.1,fun eq => hy.2 ?_⟩
    have w : A.act g y = y := (eq g⁻¹ (H.inv_mem hg)).symm.trans (A.cancelAct g y)
    rwa [w] at eq
  by_cases u : p ∣ d
  · obtain ⟨r,rfl⟩ := u
    exact ⟨b,r,f,e⟩
  · obtain ⟨_,hy,l⟩ := A.fixed_of_not_dvd hp h t rest u
    exact (hy.2 l).elim

end Tsumugi.Action

namespace Tsumugi.Subgroup
variable {G : Type _} [Group G] {n p : Nat}

theorem class_equation (h : HasOrder G n) :
    ∃ l, (Action.conjugation G).Decomposition (top G) (fun _ => True) l ∧
      (∀ z, z ∈ l → HasSize (conjClass z.1) z.2) ∧ n = (l.map Prod.snd).sum := by
  obtain ⟨l,k,e⟩ := (Action.conjugation G).decompose (order_top h) h.all
    (fun _ _ _ _ => trivial)
  exact ⟨l,k,fun z hz => (k.sizes z hz).2.congr ((Action.conjugation G).orbit_top z.1),e⟩

theorem center_order (hp : Prime p) (h : HasOrder G (p^(n+1))) :
    ∃ b, HasSize (center G).carrier b ∧ p ∣ b ∧ p ≤ b := by
  obtain ⟨b,r,k,e⟩ := (Action.conjugation G).fixed_count hp (order_top h) h.all
    (fun _ _ _ _ => trivial)
  have s : HasSize (center G).carrier b :=
    k.congr fun _ => ⟨fun u => center_fixed.mpr u.2,fun u => ⟨trivial,center_fixed.mp u⟩⟩
  have d : p ∣ b := (Nat.dvd_add_iff_left (Nat.dvd_mul_right p r)).mpr
    (by rw [← e,Nat.pow_succ]; exact Nat.dvd_mul_left _ _)
  exact ⟨b,s,d,Nat.le_of_dvd (order_pos s) d⟩
end Tsumugi.Subgroup
