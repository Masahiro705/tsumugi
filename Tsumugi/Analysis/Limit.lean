import Tsumugi.Algebra.Basic

/-!
# Limits along a specified family of tests

An improper filter is useful on empty domains. Uniqueness requires a witness
of nontriviality; existence at an isolated point alone proves no uniqueness.
Neighborhoods here need only contain the point. We do not require openness
or idempotence for the pointwise calculus.
-/

namespace Tsumugi
universe u v w

structure Filter (α : Type u) where
  eventually : (α → Prop) → Prop
  univ : eventually (fun _ => True)
  mono : ∀ {p q : α → Prop}, (∀ x, p x → q x) → eventually p → eventually q
  inter : ∀ {p q}, eventually p → eventually q → eventually (fun x => p x ∧ q x)

variable {α : Type u} {β : Type v} {γ : Type w}

namespace Filter

/-- The positive witness form is useful even without double-negation elimination. -/
def NeBot (F : Filter α) : Prop := ∀ ⦃p⦄, F.eventually p → ∃ x, p x

def within (F : Filter α) (s : α → Prop) : Filter α where
  eventually p := F.eventually fun x => s x → p x
  univ := F.mono (fun _ _ _ => trivial) F.univ
  mono h := F.mono fun x k hs => h x (k hs)
  inter h k := F.mono (fun _ t hs => ⟨t.1 hs, t.2 hs⟩) (F.inter h k)

theorem eventually_within {F : Filter α} {s p : α → Prop} :
    (F.within s).eventually p ↔ F.eventually (fun x => s x → p x) := Iff.rfl

theorem eventually_mem (F : Filter α) (s : α → Prop) : (F.within s).eventually s :=
  F.mono (fun _ _ h => h) F.univ

/-- Tail filter, indexed from zero. -/
def atTop : Filter Nat where
  eventually p := ∃ n, ∀ m, n ≤ m → p m
  univ := ⟨0, fun _ _ => trivial⟩
  mono h := fun ⟨n, hn⟩ => ⟨n, fun m hm => h m (hn m hm)⟩
  inter := fun ⟨i, hi⟩ ⟨j, hj⟩ =>
    ⟨max i j, fun m hm => ⟨hi m (Nat.le_trans (Nat.le_max_left _ _) hm),
      hj m (Nat.le_trans (Nat.le_max_right _ _) hm)⟩⟩

theorem atTop_neBot : atTop.NeBot := fun {_} ⟨n, hn⟩ => ⟨n, hn n (Nat.le_refl _)⟩

end Filter

class Neighborhood (α : Type u) where
  nhds : α → Filter α
  pure : ∀ {x : α} {p}, (nhds x).eventually p → p x

export Neighborhood (nhds)

theorem nhds_neBot [Neighborhood α] (x : α) : (nhds x).NeBot :=
  fun {_} h => ⟨x, Neighborhood.pure h⟩

/-- Equality follows from overlap of every pair of neighborhoods. -/
class Separated (α : Type u) [Neighborhood α] : Prop where
  neighborhoods_inter {x y : α} :
    (∀ u v, (nhds x).eventually u → (nhds y).eventually v → ∃ m, u m ∧ v m) → x = y

def Tendsto (f : α → β) (F : Filter α) (G : Filter β) : Prop :=
  ∀ ⦃p : β → Prop⦄, G.eventually p → F.eventually (fun x => p (f x))

theorem tendsto_id (F : Filter α) : Tendsto (fun x => x) F F := fun {_} h => h

theorem tendsto_const [Neighborhood β] (F : Filter α) (b : β) :
    Tendsto (fun _ => b) F (nhds b) :=
  fun {_} h => F.mono (fun _ _ => Neighborhood.pure h) F.univ

theorem Tendsto.comp {f : α → β} {g : β → γ} {F : Filter α} {G : Filter β} {H : Filter γ}
    (hg : Tendsto g G H) (hf : Tendsto f F G) : Tendsto (fun x => g (f x)) F H :=
  fun {_} h => hf (hg h)

theorem Tendsto.unique [Neighborhood β] [Separated β] {f : α → β} {F : Filter α} {a b : β}
    (hF : F.NeBot) (ha : Tendsto f F (nhds a)) (hb : Tendsto f F (nhds b)) : a = b := by
  apply Separated.neighborhoods_inter
  intro u v hu hv
  obtain ⟨x,hx⟩ := hF (F.inter (ha hu) (hb hv))
  exact ⟨f x,hx⟩

namespace Filter

def map (F : Filter α) (f : α → β) : Filter β where
  eventually p := F.eventually fun x => p (f x)
  univ := F.univ
  mono h := F.mono (fun x => h (f x))
  inter h k := F.inter h k

/-- Rectangles form a basis for the product. -/
def prod (F : Filter α) (G : Filter β) : Filter (α × β) where
  eventually p := ∃ u v, F.eventually u ∧ G.eventually v ∧
    ∀ a b, u a → v b → p (a,b)
  univ := ⟨_, _, F.univ, G.univ, fun _ _ _ _ => trivial⟩
  mono := by
    rintro p q h ⟨_,_,hu,hv,k⟩
    exact ⟨_,_,hu,hv,fun a b ha hb => h (a,b) (k a b ha hb)⟩
  inter := by
    rintro p q ⟨_,_,hu,hv,k⟩ ⟨_,_,hr,hs,l⟩
    exact ⟨_,_,F.inter hu hr,G.inter hv hs,
      fun a b ha hb => ⟨k a b ha.1 hb.1, l a b ha.2 hb.2⟩⟩

theorem tendsto_fst (F : Filter α) (G : Filter β) : Tendsto Prod.fst (F.prod G) F :=
  fun {_} hp => ⟨_,_,hp,G.univ,fun _ _ h _ => h⟩

theorem tendsto_snd (F : Filter α) (G : Filter β) : Tendsto Prod.snd (F.prod G) G :=
  fun {_} hp => ⟨_,_,F.univ,hp,fun _ _ _ h => h⟩

end Filter

def ContinuousWithinAt [Neighborhood α] [Neighborhood β] (f : α → β) (s : α → Prop)
    (x : α) : Prop := Tendsto f ((nhds x).within s) (nhds (f x))

def ContinuousAt [Neighborhood α] [Neighborhood β] (f : α → β) (x : α) : Prop :=
  Tendsto f (nhds x) (nhds (f x))

def Converges [Neighborhood β] (f : Nat → β) (b : β) : Prop :=
  Tendsto f Filter.atTop (nhds b)

variable {R : Type v} [Neighborhood R]

class ContinuousNeg (R : Type v) [Neighborhood R] [Neg R] : Prop where
  neg : ∀ {x : R} {p}, (nhds (-x)).eventually p → (nhds x).eventually fun y => p (-y)

theorem Tendsto.neg [Neg R] [ContinuousNeg R] {F : Filter α} {f : α → R} {a : R}
    (hf : Tendsto f F (nhds a)) : Tendsto (fun x => -f x) F (nhds (-a)) :=
  fun {_} h => hf (ContinuousNeg.neg h)

theorem ContinuousWithinAt.neg [Neighborhood α] [Neg R] [ContinuousNeg R] {f : α → R}
    {s : α → Prop} {x : α} (hf : ContinuousWithinAt f s x) :
    ContinuousWithinAt (fun y => -f y) s x := Tendsto.neg hf

class ContinuousAdd (R : Type v) [Neighborhood R] [Add R] : Prop where
  add : ∀ {x y : R} {p}, (nhds (x+y)).eventually p →
    ∃ u v, (nhds x).eventually u ∧ (nhds y).eventually v ∧
      ∀ a b, u a → v b → p (a+b)

theorem Tendsto.add [Add R] [ContinuousAdd R] {F : Filter α} {f g : α → R} {a b : R}
    (hf : Tendsto f F (nhds a)) (hg : Tendsto g F (nhds b)) :
    Tendsto (fun x => f x + g x) F (nhds (a+b)) := by
  intro p hp
  obtain ⟨u,v,hu,hv,h⟩ := ContinuousAdd.add hp
  exact F.mono (fun _ k => h _ _ k.1 k.2) (F.inter (hf hu) (hg hv))

theorem ContinuousWithinAt.add [Neighborhood α] [Add R] [ContinuousAdd R] {f g : α → R}
    {s : α → Prop} {x : α} (hf : ContinuousWithinAt f s x) (hg : ContinuousWithinAt g s x) :
    ContinuousWithinAt (fun y => f y + g y) s x := Tendsto.add hf hg

class ContinuousMul (R : Type v) [Neighborhood R] [Mul R] : Prop where
  mul : ∀ {x y : R} {p}, (nhds (x*y)).eventually p →
    ∃ u v, (nhds x).eventually u ∧ (nhds y).eventually v ∧
      ∀ a b, u a → v b → p (a*b)

theorem Tendsto.mul [Mul R] [ContinuousMul R] {F : Filter α} {f g : α → R} {a b : R}
    (hf : Tendsto f F (nhds a)) (hg : Tendsto g F (nhds b)) :
    Tendsto (fun x => f x * g x) F (nhds (a*b)) := by
  intro p hp
  obtain ⟨u,v,hu,hv,h⟩ := ContinuousMul.mul hp
  exact F.mono (fun _ k => h _ _ k.1 k.2) (F.inter (hf hu) (hg hv))

theorem ContinuousWithinAt.mul [Neighborhood α] [Mul R] [ContinuousMul R] {f g : α → R}
    {s : α → Prop} {x : α} (hf : ContinuousWithinAt f s x) (hg : ContinuousWithinAt g s x) :
    ContinuousWithinAt (fun y => f y * g y) s x := Tendsto.mul hf hg

end Tsumugi
