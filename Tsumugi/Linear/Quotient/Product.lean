import Tsumugi.Linear.Quotient.Dimension
import Tsumugi.Linear.Basis.Standard

/-!
# Binary products

Split a tuple into its first and last blocks of coordinates. Combining
the two parametrizations proves dimension additivity without invoking
rank-nullity or cancellation.
-/

namespace Tsumugi
universe u v w

variable {K : Type u} {V : Type v} {W : Type w}

section
variable [AddCommMonoid V] [AddCommMonoid W]

instance prodAddCommMonoid : AddCommMonoid (V × W) where
  zero := (0, 0)
  add x y := (x.1 + y.1, x.2 + y.2)
  add_assoc x y z := Prod.ext (add_assoc x.1 y.1 z.1) (add_assoc x.2 y.2 z.2)
  add_comm x y := Prod.ext (add_comm x.1 y.1) (add_comm x.2 y.2)
  zero_add x := Prod.ext (zero_add x.1) (zero_add x.2)

variable [Semiring K] [Module K V] [Module K W]

instance prodModule : Module K (V × W) where
  smul a x := (a • x.1, a • x.2)
  one_smul x := Prod.ext (one_smul (R := K) x.1) (one_smul (R := K) x.2)
  mul_smul a b x := Prod.ext (mul_smul a b x.1) (mul_smul a b x.2)
  smul_add a x y := Prod.ext (smul_add a x.1 y.1) (smul_add a x.2 y.2)
  add_smul a b x := Prod.ext (add_smul a b x.1) (add_smul a b x.2)
  zero_smul x := Prod.ext (zero_smul (R := K) x.1) (zero_smul (R := K) x.2)
  smul_zero a := Prod.ext (smul_zero (V := V) a) (smul_zero (V := W) a)

end

instance prodAddCommGroup [AddCommGroup V] [AddCommGroup W] : AddCommGroup (V × W) where
  neg x := (-x.1, -x.2)
  neg_add_cancel x := Prod.ext (neg_add_cancel x.1) (neg_add_cancel x.2)

namespace LinearMap

section
variable (K : Type u) (V : Type v) (W : Type w)
  [Semiring K] [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]

def inl : LinearMap K V (V × W) where
  toFun x := (x, 0)
  map_add _ _ := Prod.ext rfl (zero_add _).symm
  map_smul a _ := Prod.ext rfl (smul_zero a).symm

def inr : LinearMap K W (V × W) where
  toFun y := (0, y)
  map_add _ _ := Prod.ext (zero_add _).symm rfl
  map_smul a _ := Prod.ext (smul_zero a).symm rfl

def fst : LinearMap K (V × W) V where
  toFun x := x.1
  map_add _ _ := rfl
  map_smul _ _ := rfl

def snd : LinearMap K (V × W) W where
  toFun x := x.2
  map_add _ _ := rfl
  map_smul _ _ := rfl

theorem ker_snd : (snd K V W).ker = (inl K V W).range := by
  apply Subspace.ext
  intro x
  constructor
  · exact fun h => ⟨x.1, Prod.ext rfl (show x.2 = 0 from h).symm⟩
  · rintro ⟨v, rfl⟩
    rfl

end

/-- Apply two parametrizations to disjoint blocks of coordinates. -/
def prodBlocks [Semiring K] [AddCommMonoid V] [AddCommMonoid W] [Module K V] [Module K W]
    {s t : Nat} (p : LinearMap K (Fin s → K) V) (q : LinearMap K (Fin t → K) W) :
    LinearMap K (Fin (s + t) → K) (V × W) where
  toFun x := (p (fun i => x (Fin.castAdd t i)), q (fun j => x (Fin.natAdd s j)))
  map_add _ _ := Prod.ext (p.map_add _ _) (q.map_add _ _)
  map_smul a _ := Prod.ext (p.map_smul a _) (q.map_smul a _)

end LinearMap

theorem Subspace.dimension_prod [Semiring K] [AddCommMonoid V] [AddCommMonoid W]
    [Module K V] [Module K W] {s t : Nat} (hs : (top K V).HasDimension s)
    (ht : (top K W).HasDimension t) : (top K (V × W)).HasDimension (s + t) := by
  obtain ⟨p, hpi, hps⟩ := hs.exists_parametrization
  obtain ⟨q, hqi, hqs⟩ := ht.exists_parametrization
  refine ((p.prodBlocks q).dimension_of_bijective ?_ ?_).mp (hasDimension_fin K _)
  · intro x y e
    have hl : (fun i => x (Fin.castAdd t i)) = (fun i => y (Fin.castAdd t i)) :=
      hpi (congrArg Prod.fst e)
    have hr : (fun j => x (Fin.natAdd s j)) = (fun j => y (Fin.natAdd s j)) :=
      hqi (congrArg Prod.snd e)
    exact funext (Fin.addCases (congrFun hl) (congrFun hr))
  · rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := hps x
    obtain ⟨b, rfl⟩ := hqs y
    refine ⟨Fin.addCases (motive := fun _ => K) a b, ?_⟩
    exact Prod.ext (congrArg p (funext fun i => Fin.addCases_left i))
      (congrArg q (funext fun j => Fin.addCases_right j))

end Tsumugi
