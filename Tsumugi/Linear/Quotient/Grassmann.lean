import Tsumugi.Linear.Quotient.Sum
import Tsumugi.Linear.Quotient.Product

/-!
# Grassmann's identity without excluded middle

When the four dimensions are given, apply rank-nullity to the
addition map S × T → V. A vector in its kernel is uniquely of the
form (x, -x) for x in the intersection. No test of membership, no
basis extension and no selector enter this proof.
-/

namespace Tsumugi.Subspace
universe u v

variable {K : Type u} {V : Type v}

section
variable [Semiring K] [AddCommMonoid V] [Module K V] (S T : Subspace K V)

def addition : LinearMap K (S.Space × T.Space) V where
  toFun p := p.1.val + p.2.val
  map_add p q := add_add_add_comm p.1.val q.1.val p.2.val q.2.val
  map_smul a p := (smul_add a p.1.val p.2.val).symm

theorem range_addition : (S.addition T).range = S.sum T := by
  apply ext
  intro v
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨_, _, p.1.property, p.2.property, rfl⟩
  · rintro ⟨x, y, hx, hy, rfl⟩
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩

end

section
variable [CommRing K] [AddCommGroup V] [Module K V] (S T : Subspace K V)

/-- The embedding of the intersection into the kernel of addition. -/
def antiDiagonal : LinearMap K (S.inter T).Space (S.Space × T.Space) where
  toFun x := (⟨x.val, x.property.1⟩, ⟨-x.val, T.neg_mem x.property.2⟩)
  map_add x y := Prod.ext (Subtype.ext rfl) (Subtype.ext (neg_add x.val y.val))
  map_smul a x := Prod.ext (Subtype.ext rfl) (Subtype.ext (smul_neg a x.val).symm)

theorem antiDiagonal_injective : Function.Injective (S.antiDiagonal T) :=
  fun _ _ e => Subtype.ext (congrArg (fun p : S.Space × T.Space => p.1.val) e)

theorem ker_addition : (S.addition T).ker = (S.antiDiagonal T).range := by
  apply ext
  intro p
  constructor
  · intro hp
    have h : -p.1.val = p.2.val := neg_eq_of_add_eq_zero hp
    have hx : p.1.val ∈ T := by
      have g := T.neg_mem p.2.property
      rwa [← h, neg_neg] at g
    exact ⟨⟨p.1.val, p.1.property, hx⟩, Prod.ext (Subtype.ext rfl) (Subtype.ext h)⟩
  · rintro ⟨x, rfl⟩
    exact add_neg_cancel x.val

/-- A direct sum is characterized by uniqueness of decompositions. -/
theorem addition_injective_iff :
    Function.Injective (S.addition T) ↔ S.inter T = bot K V := by
  rw [(S.addition T).injective_iff_ker_eq_bot, ker_addition]
  constructor
  · intro he
    apply ext
    intro x
    constructor
    · intro hx
      have hp : S.antiDiagonal T ⟨x, hx⟩ ∈ (S.antiDiagonal T).range := ⟨_, rfl⟩
      rw [he] at hp
      exact congrArg (fun p : S.Space × T.Space => p.1.val)
        (show S.antiDiagonal T ⟨x, hx⟩ = 0 from hp)
    · intro hx
      rw [show x = 0 from hx]
      exact (S.inter T).zero_mem
  · intro he
    apply ext
    intro p
    constructor
    · rintro ⟨x, rfl⟩
      have hx := congrArg (fun U : Subspace K V => x.val ∈ U) he
      have hz : x = 0 := Subtype.ext (Eq.mp hx x.property)
      rw [hz]
      exact (S.antiDiagonal T).map_zero
    · intro hp
      rw [show p = 0 from hp]
      exact (S.antiDiagonal T).range.zero_mem

/-- The internal direct sum fills V exactly when every vector admits
one and only one decomposition. -/
theorem complementary_iff_unique :
    S.inter T = bot K V ∧ S.sum T = top K V ↔
      ∀ v : V, HasUnique (fun p : S.Space × T.Space => p.1.val + p.2.val = v) := by
  rw [← S.addition_injective_iff T, ← S.range_addition T,
    ← (S.addition T).surjective_iff_range_eq_top]
  constructor
  · exact fun h v => (S.addition T).unique_preimage_of_bijective h.1 h.2 v
  · intro h
    exact ⟨fun {p q} e => (h (S.addition T q)).unique e rfl,
      fun v => (h v).exists_witness⟩

end

variable [CommRing K] [AddCommGroup V] [Module K V] {S T : Subspace K V}

theorem dimension_sum_inter_eq [NontrivialSemiring K] {s t d i : Nat} (hs : S.HasDimension s) (ht : T.HasDimension t)
    (hd : (S.sum T).HasDimension d) (hi : (S.inter T).HasDimension i) :
    d + i = s + t := by
  have hp := dimension_prod (S.dimension_space_iff.mpr hs) (T.dimension_space_iff.mpr ht)
  have hk : (S.addition T).ker.HasDimension i := by
    rw [ker_addition, (S.antiDiagonal T).dimension_range_of_injective (S.antiDiagonal_injective T)]
    exact (S.inter T).dimension_space_iff.mpr hi
  have hr : (S.addition T).range.HasDimension d := by rw [range_addition]; exact hd
  exact (Nat.add_comm d i).trans ((S.addition T).rank_nullity hp hk hr).symm

end Tsumugi.Subspace
