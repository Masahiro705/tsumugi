import Tsumugi.Algebra.Quadratic
import Tsumugi.RCLike.ResidueRigid
import TsumugiTactic.Audit

/-! Boundary checks for endomorphisms versus automorphisms.
The mathematical module has an empty axiom budget checked by the
existing quadratic declaration audit. Finite model tests use Fin arithmetic. -/
namespace TsumugiTest.QuadraticAutomorphism
open Tsumugi Tsumugi.Quadratic Tsumugi.RCLike
open scoped Tsumugi.RCLike.RealPartRigid

abbrev F4 := Quadratic (1 : Fin 2) 1
abbrev Split := Quadratic (1 : Fin 2) 0

theorem split_roots (a b : Fin 2) : IsRoot (⟨a,b⟩ : Split) := by
  unfold IsRoot
  exact (by decide : ∀ a b : Fin 2,
    (⟨a,b⟩ : Split)*⟨a,b⟩ = scalar (1 : Fin 2) 0 1*⟨a,b⟩ + -scalar (1 : Fin 2) 0 0) a b

theorem f4_roots (a b : Fin 2) :
    IsRoot (⟨a,b⟩ : F4) ↔ b = 1 := by
  unfold IsRoot
  exact (by decide : ∀ a b : Fin 2,
    ((⟨a,b⟩ : F4)*⟨a,b⟩ = scalar (1 : Fin 2) 1 1*⟨a,b⟩ + -scalar (1 : Fin 2) 1 1) ↔ b = 1) a b

theorem split_automorphism (a b : Fin 2) :
    Presents (scalar (1 : Fin 2) 0) ⟨a,b⟩ 1 0 ↔ b = 1 := by
  rw [change_iff]
  unfold IsUnit trace norm
  exact (by decide : ∀ a b : Fin 2,
    ((∃ d : Fin 2, b*d=1) ∧ a+a+b*1=1 ∧ a*a+1*(a*b)+0*(b*b)=0) ↔ b=1) a b

theorem split_search :
    automorphismRoots (1 : Fin 2) 0 (List.finRange 2) =
      [⟨1,1⟩,⟨0,1⟩] := by decide

theorem four_search :
    automorphismRoots (1 : Fin 2) 1 (List.finRange 2) =
      [⟨1,1⟩,⟨0,1⟩] := by decide

theorem odd_composite_search :
    automorphismRoots (0 : Fin 15) 1 (List.finRange 15) =
      [⟨0,14⟩,⟨0,1⟩,⟨0,11⟩,⟨0,4⟩] := by decide

theorem char_four_etale_search :
    automorphismRoots (1 : Fin 4) 1 (List.finRange 4) =
      [⟨1,3⟩,⟨0,1⟩] := by decide

/-- Z/4[i] has four automorphisms, even though its base has no
nontrivial idempotents. The unit assumption is essential. -/
theorem gaussian_mod4 (a b : Fin 4) :
    Presents (scalar (0 : Fin 4) 1) ⟨a,b⟩ 0 1 ↔
      (a = 0 ∨ a = 2) ∧ (b = 1 ∨ b = 3) := by
  rw [change_iff]
  unfold IsUnit trace norm
  exact (by decide : ∀ a b : Fin 4,
    ((∃ d : Fin 4, b*d=1) ∧ a+a+b*0=0 ∧ a*a+0*(a*b)+1*(b*b)=1) ↔
      (a=0∨a=2) ∧ (b=1∨b=3)) a b

theorem gaussian_mod8 (a b : Fin 8) :
    Presents (scalar (0 : Fin 8) 1) ⟨a,b⟩ 0 1 ↔
      (a = 0 ∨ a = 4) ∧ (b = 1 ∨ b = 3 ∨ b = 5 ∨ b = 7) := by
  rw [change_iff]
  unfold IsUnit trace norm
  exact (by decide : ∀ a b : Fin 8,
    ((∃ d : Fin 8, b*d=1) ∧ a+a+b*0=0 ∧ a*a+0*(a*b)+1*(b*b)=1) ↔
      (a=0∨a=4) ∧ (b=1∨b=3∨b=5∨b=7)) a b

theorem mod8_to_mod4 (a b : Fin 8)
    (h : Presents (scalar (0 : Fin 8) 1) ⟨a,b⟩ 0 1) :
    Fin.ofNat 4 a.val = 0 ∧ (Fin.ofNat 4 b.val = 1 ∨ Fin.ofNat 4 b.val = 3) := by
  obtain ⟨ha,hb⟩ := (gaussian_mod8 a b).mp h
  exact (by decide : ∀ a b : Fin 8, (a=0∨a=4) →
    (b=1∨b=3∨b=5∨b=7) → Fin.ofNat 4 a.val=0 ∧
    (Fin.ofNat 4 b.val=1∨Fin.ofNat 4 b.val=3)) a b ha hb

theorem zero_ring_search :
    (automorphismRoots (0 : Fin 1) 0 (List.finRange 1)).length = 1 := by decide

#tsumugi_check root_classification []
#tsumugi_check endomorphism_classification []
#tsumugi_check automorphism_classification []
#tsumugi_check automorphism_involution_of_regular []
#tsumugi_check automorphismOfIdempotent_compose []
#tsumugi_check mem_automorphismRoots_iff []

end TsumugiTest.QuadraticAutomorphism
