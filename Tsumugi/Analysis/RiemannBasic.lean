import Tsumugi.Data.UniqueDescription
import Tsumugi.Analysis.Limit
import Tsumugi.Analysis.RiemannPartition

/-!
# Riemann integrals as limits over all fine tagged divisions

The orientation here is [a,b] with a ≤ b. An ordered interval is part of
the proposition, so a reversed interval cannot lead to a vacuous limit.
No value is assigned when sums fail to converge. The codomain may be a
module, and uniqueness only uses separation of the codomain.
-/

namespace Tsumugi
universe u v w

namespace Riemann

variable {K : Type u} [LE K] [AddCommGroup K] [Axis K] {a b : K}

theorem common_mesh {δ ε : Rational} (hd : 0 < δ) (he : 0 < ε) :
    ∃ η : Rational, 0 < η ∧ η ≤ δ ∧ η ≤ ε :=
  (Rational.le_total δ ε).elim
    (fun k => ⟨δ, hd, Rational.le_refl _, k⟩) (fun k => ⟨ε, he, k, Rational.le_refl _⟩)

/-- A test must succeed on every sufficiently fine division, for every
choice of tags. No global sequence of divisions is chosen. -/
def mesh (a b : K) : Filter (Partition a b) where
  eventually p := ∃ δ : Rational, 0 < δ ∧ ∀ r : Partition a b, r.Fine δ → p r
  univ := ⟨1, by decide, fun _ _ => trivial⟩
  mono := by
    rintro p q h ⟨δ, hd, hp⟩
    exact ⟨δ, hd, fun r hr => h r (hp r hr)⟩
  inter := by
    rintro p q ⟨δ, hd, hp⟩ ⟨ε, he, hq⟩
    obtain ⟨η, ht, h₁, h₂⟩ := common_mesh hd he
    exact ⟨η, ht, fun r hr => ⟨hp r (hr.mono h₁), hq r (hr.mono h₂)⟩⟩

theorem mesh_neBot_iff : (mesh a b).NeBot ↔ a ≤ b := by
  constructor
  · intro h
    obtain ⟨r, _⟩ := h (mesh a b).univ
    exact r.ordered
  · rintro hab p ⟨δ, hd, hp⟩
    obtain ⟨r, hr⟩ := Partition.exists_fine hab hd
    exact ⟨r, hp r hr⟩

end Riemann
open Riemann

variable {K : Type u} {V : Type v} [LE K] [CommRing K] [Axis K]
  [AddCommMonoid V] [Module K V] [Neighborhood V]
  {a b c : K} {f g : K → V} {I J L : V}

/-- Ordinary tagged Riemann integration on a closed, ordered interval. -/
def HasRiemannIntegral (f : K → V) (a b : K) (I : V) : Prop :=
  a ≤ b ∧ Tendsto (fun r : Partition a b => r.sum f) (mesh a b) (nhds I)

def RiemannIntegrable (f : K → V) (a b : K) : Prop := ∃ I, HasRiemannIntegral f a b I

theorem HasRiemannIntegral.unique [Separated V] (h : HasRiemannIntegral f a b I)
    (k : HasRiemannIntegral f a b J) : I = J :=
  Tendsto.unique (mesh_neBot_iff.mpr h.1) h.2 k.2

theorem HasRiemannIntegral.congr (h : HasRiemannIntegral f a b I)
    (e : ∀ x, a ≤ x → x ≤ b → f x = g x) : HasRiemannIntegral g a b I := by
  refine ⟨h.1, ?_⟩
  intro p hp
  exact (mesh a b).mono (fun r hr => Eq.mp (congrArg p (r.sum_congr e)) hr) (h.2 hp)

theorem hasRiemannIntegral_const (v : V) (hab : a ≤ b) :
    HasRiemannIntegral (fun _ => v) a b ((b + -a) • v) := by
  refine ⟨hab, ?_⟩
  intro p hp
  exact (mesh a b).mono (fun r _ => Eq.mpr (congrArg p (r.sum_const v)) (Neighborhood.pure hp))
    (mesh a b).univ

theorem hasRiemannIntegral_same (f : K → V) (a : K) : HasRiemannIntegral f a a 0 := by
  refine ⟨Axis.refl a, ?_⟩
  intro p hp
  exact (mesh a a).mono (fun r _ => Eq.mpr (congrArg p (r.sum_same f)) (Neighborhood.pure hp))
    (mesh a a).univ

theorem HasRiemannIntegral.add [ContinuousAdd V] (hf : HasRiemannIntegral f a b I)
    (hg : HasRiemannIntegral g a b J) :
    HasRiemannIntegral (fun t => f t + g t) a b (I+J) := by
  refine ⟨hf.1, ?_⟩
  intro p hp
  exact (mesh a b).mono (fun r hr => Eq.mpr (congrArg p (r.sum_add f g)) hr)
    ((Tendsto.add hf.2 hg.2) hp)

theorem HasRiemannIntegral.map {W : Type w} [AddCommMonoid W] [Module K W] [Neighborhood W]
    (hf : HasRiemannIntegral f a b I) (T : V → W)
    (ha : ∀ v w, T (v+w) = T v + T w) (hs : ∀ (x : K) v, T (x • v) = x • T v)
    (hc : ContinuousAt T I) : HasRiemannIntegral (fun t => T (f t)) a b (T I) := by
  refine ⟨hf.1, ?_⟩
  intro p hp
  exact (mesh a b).mono (fun r hr => Eq.mpr (congrArg p (r.sum_map T ha hs f)) hr)
    (hf.2 (hc hp))

theorem HasRiemannIntegral.smul (hf : HasRiemannIntegral f a b I) (x : K)
    (hc : ContinuousAt (fun v : V => x • v) I) :
    HasRiemannIntegral (fun t => x • f t) a b (x • I) := by
  refine ⟨hf.1, ?_⟩
  intro p hp
  exact (mesh a b).mono (fun r hr => Eq.mpr (congrArg p (r.sum_smul x f)) hr)
    (hf.2 (hc hp))

theorem HasRiemannIntegral.const_mul [Neighborhood K] [ContinuousMul K]
    {f : K → K} {I : K} (hf : HasRiemannIntegral f a b I) (x : K) :
    HasRiemannIntegral (fun t => x * f t) a b (x * I) :=
  hf.smul x (Tendsto.mul (tendsto_const (nhds I) x) (tendsto_id (nhds I)))

/-- If the three integrals exist, the whole is the sum of its parts.
Only divisions containing b are needed to compare the three limits. -/
theorem HasRiemannIntegral.split [Separated V] [ContinuousAdd V]
    (h : HasRiemannIntegral f a c L) (h₁ : HasRiemannIntegral f a b I)
    (h₂ : HasRiemannIntegral f b c J) : L = I + J := by
  apply Separated.neighborhoods_inter
  intro p q hp hq
  obtain ⟨u, v, hu, hv, huv⟩ := ContinuousAdd.add hq
  obtain ⟨δ, hd, ht⟩ := h.2 hp
  obtain ⟨ε, he, hl⟩ := h₁.2 hu
  obtain ⟨η, hn, hr⟩ := h₂.2 hv
  obtain ⟨_, h₁δ, h₁a, h₁b⟩ := common_mesh hd he
  obtain ⟨_, h₂δ, h₂a, h₂b⟩ := common_mesh hd hn
  obtain ⟨r, hfr⟩ := Partition.exists_fine h₁.1 h₁δ
  obtain ⟨s, hfs⟩ := Partition.exists_fine h₂.1 h₂δ
  refine ⟨(r.append s).sum f, ht _ ((hfr.mono h₁a).append (hfs.mono h₂a)), ?_⟩
  rw [Partition.sum_append]
  exact huv _ _ (hl _ (hfr.mono h₁b)) (hr _ (hfs.mono h₂b))

theorem RiemannIntegrable.hasUnique [Separated V] (h : RiemannIntegrable f a b) :
    HasUnique (HasRiemannIntegral f a b) :=
  ⟨h, fun {_ _} p q => HasRiemannIntegral.unique p q⟩

/-- Value extraction needs a description in V. No selection is used for
sums, existence, uniqueness, linearity or adjacent-interval comparison. -/
def riemannIntegral [Separated V] (a b : K) (uc : UniqueDescription V) : PartialMap (K → V) V where
  Defined f := RiemannIntegrable f a b
  eval _ h := uc.choose (RiemannIntegrable.hasUnique h)

theorem riemannIntegral_graph [Separated V] (a b : K) (uc : UniqueDescription V)
    (f : K → V) (I : V) : (riemannIntegral a b uc).Graph f I ↔ HasRiemannIntegral f a b I := by
  constructor
  · rintro ⟨h, rfl⟩
    exact uc.choose_spec (RiemannIntegrable.hasUnique h)
  · intro h
    exact ⟨⟨I, h⟩, uc.choose_eq _ h⟩


/-- Recover the integral over a suffix from the whole and a prefix. Each
fine suffix is paired with one fine prefix at both required tolerances. -/
theorem HasRiemannIntegral.sub_left {W : Type w} [AddCommGroup W] [Module K W]
    [Neighborhood W] [ContinuousAdd W] [ContinuousNeg W]
    {g : K → W} {x y : W} (h : HasRiemannIntegral g a c y)
    (k : HasRiemannIntegral g a b x) (hbc : b ≤ c) :
    HasRiemannIntegral g b c (y + -x) := by
  refine ⟨hbc,?_⟩
  intro p hp
  obtain ⟨_,_,hu,hv,t⟩ := ContinuousAdd.add hp
  obtain ⟨d,hd,h₁⟩ := h.2 hu
  obtain ⟨e,he,h₂⟩ := k.2 (ContinuousNeg.neg hv)
  obtain ⟨r,hr,rd,re⟩ := common_mesh hd he
  obtain ⟨q,hq⟩ := Partition.exists_fine k.1 hr
  refine ⟨d,hd,?_⟩
  intro s hs
  have z := t _ _ (h₁ (q.append s) ((hq.mono rd).append hs)) (h₂ q (hq.mono re))
  dsimp only at z
  rwa [Partition.sum_append,add_comm (q.sum g),add_assoc,add_neg_cancel,add_zero] at z

end Tsumugi
