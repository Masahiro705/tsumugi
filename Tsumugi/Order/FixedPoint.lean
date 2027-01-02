import Tsumugi.Logic.UniqueChoice

/-!
# Fixed points over a specified preorder

Duality reverses the supplied relation, without changing instances on the
carrier. The two inequalities of the fixed point theorem need neither
antisymmetry nor global completeness.
-/
namespace Tsumugi.Order
universe u

/-- Use several orders on the same type without installing any of them. -/
structure Preorder (α : Type u) where
  le : α → α → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z

namespace Preorder
variable {α : Type u} (p : Preorder α)

def dual : Preorder α where
  le x y := p.le y x
  refl := p.refl
  trans h k := p.trans k h

def Antisymmetric : Prop := ∀ ⦃x y⦄, p.le x y → p.le y x → x = y

def Mono (f : α → α) : Prop := ∀ ⦃x y⦄, p.le x y → p.le (f x) (f y)

def Lower (s : α → Prop) (a : α) : Prop := ∀ ⦃x⦄, s x → p.le a x

structure IsInf (s : α → Prop) (a : α) : Prop where
  lower : p.Lower s a
  greatest : ∀ ⦃b⦄, p.Lower s b → p.le b a

def IsSup (s : α → Prop) (a : α) : Prop := p.dual.IsInf s a

/-- Mere existence, including the empty family. Suprema follow by duality. -/
def Complete : Prop := ∀ s, ∃ a, p.IsInf s a

/-- A supplied operation with its certificate. -/
structure Infima where
  inf : (α → Prop) → α
  spec : ∀ s, p.IsInf s (inf s)

def Pre (f : α → α) (x : α) : Prop := p.le (f x) x

def Post (f : α → α) (x : α) : Prop := p.le x (f x)

/-- Least among fixed points. The comparison quantifies over actual equalities. -/
def LeastFixed (f : α → α) (a : α) : Prop := f a = a ∧ p.Lower (fun x => f x = x) a

def GreatestFixed (f : α → α) (a : α) : Prop := p.dual.LeastFixed f a

variable {p} {s : α → Prop} {a b : α} {f : α → α}

theorem Antisymmetric.dual (anti : p.Antisymmetric) : p.dual.Antisymmetric :=
  fun _ _ h k => anti k h

theorem Mono.dual (m : p.Mono f) : p.dual.Mono f := fun _ _ h => m h

theorem IsInf.unique (h : p.IsInf s a) (anti : p.Antisymmetric) (k : p.IsInf s b) :
    a = b := anti (k.greatest h.lower) (h.greatest k.lower)

/-- Take the infimum of all upper bounds. -/
theorem IsInf.toSup (h : p.IsInf (p.dual.Lower s) a) : p.IsSup s a :=
  ⟨fun _ hx => h.greatest fun _ hu => hu hx, fun _ hu => h.lower hu⟩

theorem Complete.dual (c : p.Complete) : p.dual.Complete := by
  intro t
  obtain ⟨a,ha⟩ := c (p.dual.Lower t)
  exact ⟨a,ha.toSup⟩

def Infima.dual (d : p.Infima) : p.dual.Infima where
  inf t := d.inf (p.dual.Lower t)
  spec t := (d.spec (p.dual.Lower t)).toSup

theorem Infima.complete (d : p.Infima) : p.Complete := fun t => ⟨_,d.spec t⟩

theorem Complete.hasUnique (c : p.Complete) (anti : p.Antisymmetric) (t : α → Prop) :
    HasUnique (p.IsInf t) :=
  ⟨c t, fun h k => h.unique anti k⟩

def Complete.infima (c : p.Complete) (anti : p.Antisymmetric) (uc : UniqueChoice.{u}) :
    p.Infima where
  inf := uc.chooseFn (c.hasUnique anti)
  spec := uc.chooseFn_spec (c.hasUnique anti)

theorem Infima.agree (d e : p.Infima) (anti : p.Antisymmetric) (t : α → Prop) :
    d.inf t = e.inf t := (d.spec t).unique anti (e.spec t)

/-- Park induction only asks for the lower-bound half. -/
theorem IsInf.induct (h : p.IsInf (p.Pre f) a) (k : p.le (f b) b) : p.le a b :=
  h.lower k

theorem IsSup.coinduct (h : p.IsSup (p.Post f) a) (k : p.le b (f b)) : p.le b a :=
  h.lower k

theorem IsInf.bounds (h : p.IsInf (p.Pre f) a) (m : p.Mono f) :
    p.le (f a) a ∧ p.le a (f a) := by
  have pre : p.le (f a) a := h.greatest fun _ hx => p.trans (m (h.lower hx)) hx
  exact ⟨pre,h.lower (m pre)⟩

theorem IsSup.bounds (h : p.IsSup (p.Post f) a) (m : p.Mono f) :
    p.le a (f a) ∧ p.le (f a) a :=
  IsInf.bounds (p := p.dual) h m.dual

theorem IsInf.leastFixed (h : p.IsInf (p.Pre f) a) (m : p.Mono f)
    (anti : p.Antisymmetric) : p.LeastFixed f a := by
  have k := h.bounds m
  refine ⟨anti k.1 k.2, fun x hx => h.induct ?_⟩
  rw [hx]
  exact p.refl x

theorem IsSup.greatestFixed (h : p.IsSup (p.Post f) a) (m : p.Mono f)
    (anti : p.Antisymmetric) : p.GreatestFixed f a :=
  IsInf.leastFixed (p := p.dual) h m.dual anti.dual

theorem Complete.leastFixed (c : p.Complete) (m : p.Mono f) (anti : p.Antisymmetric) :
    HasUnique (p.LeastFixed f) := by
  obtain ⟨x,h⟩ := c (p.Pre f)
  exact ⟨⟨x,h.leastFixed m anti⟩, fun l k => anti (l.2 k.1) (k.2 l.1)⟩

theorem Complete.greatestFixed (c : p.Complete) (m : p.Mono f) (anti : p.Antisymmetric) :
    HasUnique (p.GreatestFixed f) :=
  c.dual.leastFixed m.dual anti.dual

end Preorder
end Tsumugi.Order
