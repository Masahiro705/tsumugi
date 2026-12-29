import Tsumugi.Data.Baire

/-!
# Closure and limits in Baire space

The sets of sequences agreeing with `x` on the first `n` coordinates form a
decreasing neighborhood basis at `x`. This file needs neither games nor a
choice of representatives. Only the forward implication requests a choice
principle, specialized to this one space.
-/

namespace Tsumugi.Baire

/-- Agreement on a finite initial segment, including the empty segment. -/
def Agree (x y : Baire) (n : Nat) : Prop := ∀ i, i < n → x i = y i

instance (x y : Baire) (n : Nat) : Decidable (Agree x y n) := by
  unfold Agree
  infer_instance

theorem Agree.mono {x y : Baire} {m n : Nat} (h : Agree x y n) (le : m ≤ n) :
    Agree x y m :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi le)

/-- Every basic neighborhood meets S. -/
def InClosure (S : Baire → Prop) (x : Baire) : Prop :=
  ∀ n, ∃ y, S y ∧ Agree y x n

/-- Every basic neighborhood eventually contains the sequence. -/
def Converges (f : Nat → Baire) (x : Baire) : Prop :=
  ∀ n, ∃ N, ∀ k, N ≤ k → Agree (f k) x n

def InSequentialClosure (S : Baire → Prop) (x : Baire) : Prop :=
  ∃ f : Nat → Baire, (∀ n, S (f n)) ∧ Converges f x

/-- The Fréchet–Urysohn property for this space. -/
def ClosureBySequences : Prop :=
  ∀ (S : Baire → Prop) (x : Baire), InClosure S x → InSequentialClosure S x

theorem InSequentialClosure.inClosure {S : Baire → Prop} {x : Baire}
    (h : InSequentialClosure S x) : InClosure S x := by
  obtain ⟨f, hf, lim⟩ := h
  intro n
  obtain ⟨N, hN⟩ := lim n
  exact ⟨f N, hf N, hN N (Nat.le_refl _)⟩

/-- Choose a point at accuracy n. The resulting sequence even has a known rate. -/
theorem closureBySequences (cc : CountableChoiceBaire) : ClosureBySequences := by
  intro S x h
  obtain ⟨f, hf⟩ := cc (fun n y => S y ∧ Agree y x n) h
  exact ⟨f, fun n => (hf n).1, fun n => ⟨n, fun k hk => (hf k).2.mono hk⟩⟩

theorem inClosure_iff (cc : CountableChoiceBaire) (S : Baire → Prop) (x : Baire) :
    InClosure S x ↔ InSequentialClosure S x :=
  ⟨closureBySequences cc S x, InSequentialClosure.inClosure⟩

end Tsumugi.Baire
