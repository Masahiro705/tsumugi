import Tsumugi.Analysis.CalculusBasic
import Tsumugi.Algebra.FiniteSum

/-!
# Rules for the derivative on a specified approach set

The product and chain rules never divide by a change in the inner function.
In particular, the chain rule also covers inner functions locally constant
on part of the approach set.
-/

namespace Tsumugi
universe u

variable {R : Type u} [CommRing R] [Neighborhood R]
  {f g : R → R} {a b x : R} {s t : R → Prop}

theorem HasDerivWithinAt.neg [ContinuousNeg R] (hf : HasDerivWithinAt f a s x) :
    HasDerivWithinAt (fun y => -f y) (-a) s x := by
  intro p hp
  refine ((nhds x).within s).mono ?_ (hf (ContinuousNeg.neg hp))
  rintro y ⟨m,hm,e⟩
  exact ⟨-m,hm, by dsimp only; rw [e, neg_add, mul_neg]⟩

theorem HasDerivWithinAt.add [ContinuousAdd R]
    (hf : HasDerivWithinAt f a s x) (hg : HasDerivWithinAt g b s x) :
    HasDerivWithinAt (fun y => f y + g y) (a+b) s x := by
  intro p hp
  obtain ⟨u,v,hu,hv,h⟩ := ContinuousAdd.add hp
  refine ((nhds x).within s).mono ?_ (((nhds x).within s).inter (hf hu) (hg hv))
  rintro y ⟨⟨m,hm,e⟩,⟨n,hn,k⟩⟩
  exact ⟨m+n,h _ _ hm hn, by dsimp only; rw [e, k, add_add_add_comm, mul_add]⟩

theorem HasDerivWithinAt.fsum [ContinuousAdd R] {n : Nat} {F : Fin n → R → R}
    {d : Fin n → R} (h : ∀ i, HasDerivWithinAt (F i) (d i) s x) :
    HasDerivWithinAt (fun y => Tsumugi.fsum (fun i => F i y)) (Tsumugi.fsum d) s x := by
  induction n with
  | zero => exact hasDerivWithinAt_const 0 s x
  | succ n ih =>
    exact (h 0).add (ih (F := fun i => F i.succ) (d := fun i => d i.succ)
      (fun i => h i.succ))

theorem HasDerivWithinAt.const_mul [ContinuousMul R] (hf : HasDerivWithinAt f a s x)
    (c : R) : HasDerivWithinAt (fun y => c * f y) (c*a) s x := by
  intro p hp
  obtain ⟨u,v,hu,hv,h⟩ := ContinuousMul.mul hp
  refine ((nhds x).within s).mono ?_ (hf hv)
  rintro y ⟨m,hm,e⟩
  exact ⟨c*m,h _ _ (Neighborhood.pure hu) hm, by dsimp only; rw [e, mul_add, mul_left_comm c]⟩

theorem HasDerivWithinAt.mul_const [ContinuousMul R] (hf : HasDerivWithinAt f a s x)
    (c : R) : HasDerivWithinAt (fun y => f y * c) (a*c) s x := by
  intro p hp
  obtain ⟨u,v,hu,hv,h⟩ := ContinuousMul.mul hp
  refine ((nhds x).within s).mono ?_ (hf hu)
  rintro y ⟨m,hm,e⟩
  exact ⟨m*c,h _ _ hm (Neighborhood.pure hv), by dsimp only; rw [e, add_mul, mul_assoc]⟩

section
variable [ContinuousAdd R] [ContinuousMul R]

theorem HasDerivWithinAt.continuousWithinAt (hf : HasDerivWithinAt f a s x) :
    ContinuousWithinAt f s x := by
  intro p hp
  have h : (nhds (f x + (x + -x) * a)).eventually p := by
    rw [add_neg_cancel, zero_mul, add_zero]
    exact hp
  obtain ⟨_,_,hc,hd,hsum⟩ := ContinuousAdd.add h
  obtain ⟨_,_,he,ha,hprod⟩ := ContinuousMul.mul hd
  have ht := (Tendsto.add (tendsto_id (nhds x)) (tendsto_const (nhds x) (-x))) he
  refine (nhds x).mono ?_ ((nhds x).inter ht (Filter.eventually_within.mp (hf ha)))
  intro y k hy
  obtain ⟨m,hm,e⟩ := k.2 hy
  rw [e]
  exact hsum _ _ (Neighborhood.pure hc) (hprod _ _ k.1 hm)

theorem HasDerivAt.continuousAt (hf : HasDerivAt f a x) : ContinuousAt f x :=
  fun {_} hp => (nhds x).mono (fun _ h => h trivial)
    (Filter.eventually_within.mp (hf.continuousWithinAt hp))

theorem HasDerivWithinAt.mul (hf : HasDerivWithinAt f a s x)
    (hg : HasDerivWithinAt g b s x) :
    HasDerivWithinAt (fun y => f y * g y) (a*g x + f x*b) s x := by
  intro p hp
  obtain ⟨_,_,hl,hr,hsum⟩ := ContinuousAdd.add hp
  obtain ⟨_,_,ha,hg₀,hleft⟩ := ContinuousMul.mul hl
  obtain ⟨_,_,hf₀,hb,hright⟩ := ContinuousMul.mul hr
  let F := (nhds x).within s
  refine F.mono ?_ (F.inter (hf ha) (F.inter (hg hb) (hf.continuousWithinAt hf₀)))
  rintro y ⟨⟨m,hm,em⟩,⟨n,hn,en⟩,hy⟩
  refine ⟨m*g x + f y*n, hsum _ _ (hleft _ _ hm (Neighborhood.pure hg₀))
    (hright _ _ hy hn), ?_⟩
  calc
    f y * g y = f y * g x + (y + -x)*(f y*n) := by
      rw [en, mul_add, mul_left_comm (f y)]
    _ = (f x + (y + -x)*m)*g x + (y + -x)*(f y*n) :=
      congrArg (fun z => z*g x + (y + -x)*(f y*n)) em
    _ = _ := by rw [add_mul, mul_assoc, add_assoc, mul_add]

/-- For relative differentiation, only a local mapping condition is needed. -/
theorem HasDerivWithinAt.comp {z : R} (hg : HasDerivWithinAt g b t z)
    (hf : HasDerivWithinAt f a s x)
    (maps : ((nhds x).within s).eventually fun y => t (f y)) (point : z = f x := by rfl) :
    HasDerivWithinAt (fun y => g (f y)) (b*a) s x := by
  subst z
  intro p hp
  obtain ⟨_,_,hb,ha,hprod⟩ := ContinuousMul.mul hp
  let F := (nhds x).within s
  have hk := hf.continuousWithinAt (Filter.eventually_within.mp (hg hb))
  refine F.mono ?_ (F.inter (hf ha) (F.inter maps hk))
  rintro y ⟨⟨m,hm,em⟩,ht,k⟩
  obtain ⟨n,hn,en⟩ := k ht
  refine ⟨n*m, hprod _ _ hn hm, en.trans ?_⟩
  rw [em, add_comm (f x), add_assoc, add_neg_cancel, add_zero, mul_assoc, mul_comm m]

/-- Infer the inner function from its own derivative proof. Checking the
evaluation point afterwards avoids guessing that x*x came from multiplying by a constant. -/
theorem HasDerivAt.comp {z : R} (hg : HasDerivAt g b z) (hf : HasDerivAt f a x)
    (point : z = f x := by rfl) :
    HasDerivAt (fun y => g (f y)) (b*a) x :=
  HasDerivWithinAt.comp hg hf (Filter.univ _) point

theorem hasDerivWithinAt_square (s : R → Prop) (x : R) :
    HasDerivWithinAt (fun y => y*y) (x+x) s x := by
  have h := hasDerivWithinAt_id s x
  have e := h.mul h
  rwa [one_mul, mul_one] at e

theorem hasDerivAt_square (x : R) : HasDerivAt (fun y => y*y) (x+x) x :=
  hasDerivWithinAt_square _ x

end
end Tsumugi
