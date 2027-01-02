import Tsumugi.Order.FixedPoint

/-!
# The full fixed point theorem

To meet a family of fixed points, join all its post-fixed lower bounds
in the ambient order. The ambient meet alone need not be fixed.
-/
namespace Tsumugi.Order.Preorder
universe u
variable {α : Type u} (p : Preorder α) (f : α → α)

/-- Restrict the original order to genuine solutions of the equation. -/
def fixed : Preorder {x // f x = x} where
  le x y := p.le x.val y.val
  refl _ := p.refl _
  trans h k := p.trans h k

/-- Candidates for the infimum inside the fixed points. -/
def candidates (s : {x // f x = x} → Prop) (z : α) : Prop :=
  p.Post f z ∧ ∀ ⦃x : {x // f x = x}⦄, s x → p.le z x.val

variable {p f} {s : {x // f x = x} → Prop} {a : α}

theorem Antisymmetric.fixed (anti : p.Antisymmetric) (f : α → α) :
    (p.fixed f).Antisymmetric :=
  fun _ _ h k => Subtype.ext (anti h k)

/-- A single ambient supremum suffices, even with no completeness assumption. -/
theorem fixed_bounds (m : p.Mono f) (h : p.IsSup (p.candidates f s) a) :
    p.le a (f a) ∧ p.le (f a) a := by
  have post : p.le a (f a) :=
    h.greatest fun _ hz => p.trans hz.1 (m (h.lower hz))
  have lower : ∀ ⦃x : {x // f x = x}⦄, s x → p.le a x.val :=
    fun _ hx => h.greatest fun _ hz => hz.2 hx
  refine ⟨post,h.lower ⟨m post,?_⟩⟩
  intro x hx
  have k := m (lower hx)
  rwa [x.property] at k

/-- The value is the ambient join. Only its fixed point certificate uses
antisymmetry. -/
def fixedInf (m : p.Mono f) (anti : p.Antisymmetric)
    (h : p.IsSup (p.candidates f s) a) : {x // f x = x} :=
  ⟨a,anti (fixed_bounds m h).2 (fixed_bounds m h).1⟩

theorem isInf_fixedInf (m : p.Mono f) (anti : p.Antisymmetric)
    (h : p.IsSup (p.candidates f s) a) :
    (p.fixed f).IsInf s (fixedInf m anti h) := by
  constructor
  · exact fun _ hx => h.greatest fun _ hz => hz.2 hx
  · intro b hb
    have post : p.le b.val (f b.val) := by rw [b.property]; exact p.refl _
    exact h.lower ⟨post,hb⟩

/-- Knaster–Tarski, in the order induced on all fixed points. No choice of
infima is needed to prove their existence. -/
theorem Complete.fixed (c : p.Complete) (m : p.Mono f) (anti : p.Antisymmetric) :
    (p.fixed f).Complete := by
  intro t
  obtain ⟨_,h⟩ := c.dual (p.candidates f t)
  exact ⟨_,isInf_fixedInf m anti h⟩

/-- A supplied meet operation gives a meet operation on fixed points directly. -/
def Infima.fixed (d : p.Infima) (m : p.Mono f) (anti : p.Antisymmetric) :
    (p.fixed f).Infima where
  inf t := fixedInf m anti (d.dual.spec (p.candidates f t))
  spec t := isInf_fixedInf m anti (d.dual.spec (p.candidates f t))

/-- Uniformly turn existence of all infima into a certified operation. -/
def ChooseInfima :=
  ∀ (X : Type u) (q : Preorder X), q.Antisymmetric → q.Complete → q.Infima

def chooseInfimaOfUniqueChoice (uc : UniqueChoice.{u}) : ChooseInfima.{u} :=
  fun _ _ anti c => c.infima anti uc

/-- The operation on inhabited subsingletons alone recovers unique choice.
Use the indiscrete preorder and take the meet of the empty family. -/
def ChooseInfima.toUniqueChoice (choose : ChooseInfima.{u}) : UniqueChoice.{u} where
  select := fun {X} sub ne =>
    let q : Preorder X := ⟨fun _ _ => True,fun _ => trivial,fun _ _ => trivial⟩
    let anti : q.Antisymmetric := fun x y _ _ => sub.allEq x y
    let c : q.Complete := fun _ => ne.elim fun x =>
      ⟨x,fun _ _ => trivial,fun _ _ => trivial⟩
    (choose X q anti c).inf (fun _ => False)

theorem nonempty_chooseInfima_iff_uniqueChoice :
    Nonempty (ChooseInfima.{u}) ↔ Nonempty (UniqueChoice.{u}) :=
  ⟨fun h => h.elim fun d => ⟨d.toUniqueChoice⟩,
   fun h => h.elim fun uc => ⟨chooseInfimaOfUniqueChoice uc⟩⟩

end Tsumugi.Order.Preorder
