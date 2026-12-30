import Tsumugi.Algebra.Basic

/-!
# Ordering by nonnegative scalar increments

No global order instance is installed.
Pointedness is only needed for antisymmetry.
-/

namespace Tsumugi.RCLike

universe u

structure Cone (A : Type u) [AddCommMonoid A] where
  nonneg : A → Prop
  zero : nonneg 0
  add {a b : A} : nonneg a → nonneg b → nonneg (a+b)

namespace Cone

variable {A : Type u}

section
variable [AddCommMonoid A] (C : Cone A) {x y z : A}

def Pointed : Prop := ∀ ⦃a b : A⦄, C.nonneg a → C.nonneg b → a+b = 0 → a = 0

def le (x y : A) : Prop := ∃ a, C.nonneg a ∧ x+a = y

theorem refl (x : A) : C.le x x := ⟨0, C.zero, add_zero x⟩

theorem trans (h : C.le x y) (k : C.le y z) : C.le x z := by
  obtain ⟨a, ha, e⟩ := h
  obtain ⟨b, hb, d⟩ := k
  exact ⟨a+b, C.add ha hb, by rw [← add_assoc, e, d]⟩

theorem add_left (a : A) (h : C.le x y) : C.le (a+x) (a+y) := by
  obtain ⟨b, hb, e⟩ := h
  exact ⟨b, hb, by rw [add_assoc, e]⟩

end

/-- Only the stabilizer at x inside the cone is tested. -/
theorem antisymm_of_cancel [AddCommMonoid A] {C : Cone A} (p : C.Pointed)
    {x y : A} (cancel : ∀ a, C.nonneg a → x+a = x → a = 0)
    (h : C.le x y) (k : C.le y x) : x = y := by
  obtain ⟨a, ha, e⟩ := h
  obtain ⟨b, hb, d⟩ := k
  have hz := cancel (a+b) (C.add ha hb) (by rw [← add_assoc, e, d])
  rwa [p ha hb hz, add_zero] at e

theorem antisymm [AddCommGroup A] {C : Cone A} (p : C.Pointed)
    {x y : A} (h : C.le x y) (k : C.le y x) : x = y :=
  antisymm_of_cancel p (fun _ _ e => add_left_cancel (e.trans (add_zero _).symm)) h k

end Cone
end Tsumugi.RCLike
