import Tsumugi.Analysis.Limit

/-! Composition at a point and restriction to an explicitly specified domain. -/

namespace Tsumugi
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w} {s t : α → Prop}
  {f : α → β} {g : β → γ} {a : α}

theorem Tendsto.within {F : Filter α} {G : Filter β}
    (hf : Tendsto f F G) (s : α → Prop) : Tendsto f (F.within s) G :=
  fun {_} h => F.mono (fun _ k _ => k) (hf h)

theorem Tendsto.congr {F : Filter α} {G : Filter β} {k : α → β}
    (hf : Tendsto f F G) (h : F.eventually fun x => f x = k x) : Tendsto k F G :=
  fun {p} hp => F.mono (fun _ t => Eq.mp (congrArg p t.1) t.2) (F.inter h (hf hp))

variable [Neighborhood α] [Neighborhood β] [Neighborhood γ]

def ContinuousOn (f : α → β) (s : α → Prop) : Prop :=
  ∀ x, s x → ContinuousWithinAt f s x

theorem ContinuousOn.mono (hf : ContinuousOn f s) (h : ∀ x, t x → s x) :
    ContinuousOn f t :=
  fun x hx {_} hp => (nhds x).mono (fun y k hy => k (h y hy))
    (hf x (h x hx) hp)

theorem ContinuousAt.within (hf : ContinuousAt f a) (s : α → Prop) :
    ContinuousWithinAt f s a := Tendsto.within hf s

theorem ContinuousAt.comp (hg : ContinuousAt g (f a)) (hf : ContinuousAt f a) :
    ContinuousAt (fun x => g (f x)) a := Tendsto.comp hg hf

theorem ContinuousWithinAt.mono (hf : ContinuousWithinAt f s a) (k : ∀ x, t x → s x) :
    ContinuousWithinAt f t a :=
  fun {_} h => (nhds a).mono (fun x l hx => l (k x hx)) (hf h)

theorem ContinuousWithinAt.comp {r : β → Prop} (hg : ContinuousWithinAt g r (f a))
    (hf : ContinuousWithinAt f s a) (maps : ((nhds a).within s).eventually fun x => r (f x)) :
    ContinuousWithinAt (fun x => g (f x)) s a := by
  intro p h
  let F := (nhds a).within s
  exact F.mono (fun _ k => k.1 k.2) (F.inter (hf (Filter.eventually_within.mp (hg h))) maps)

theorem continuousAt_id (x : α) : ContinuousAt (fun y => y) x := tendsto_id _
theorem continuousAt_const (b : β) (x : α) : ContinuousAt (fun _ => b) x := tendsto_const _ _

theorem ContinuousAt.add [Add β] [ContinuousAdd β] {k : α → β}
    (hf : ContinuousAt f a) (hk : ContinuousAt k a) :
    ContinuousAt (fun x => f x + k x) a := Tendsto.add hf hk

theorem ContinuousAt.neg [Neg β] [ContinuousNeg β] (hf : ContinuousAt f a) :
    ContinuousAt (fun x => -f x) a := Tendsto.neg hf

theorem ContinuousAt.mul [Mul β] [ContinuousMul β] {k : α → β}
    (hf : ContinuousAt f a) (hk : ContinuousAt k a) :
    ContinuousAt (fun x => f x * k x) a := Tendsto.mul hf hk

theorem Converges.unique [Separated β] {s : Nat → β} {x y : β}
    (h : Converges s x) (k : Converges s y) : x = y :=
  Tendsto.unique Filter.atTop_neBot h k

theorem Converges.map {s : Nat → α} (h : Converges s a) (hf : ContinuousAt f a) :
    Converges (fun n => f (s n)) (f a) := Tendsto.comp hf h

end Tsumugi
