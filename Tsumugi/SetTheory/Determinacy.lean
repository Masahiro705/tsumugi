import Tsumugi.SetTheory.ZF
import Tsumugi.Game

/-!
# Determinacy over a class of sets

Use a presentation of Baire space by objects `real x` in a set `R`. With the
standard natural numbers, an infinite play and a strategy each have one
real as code. A payoff needs a *set* of such codes. `InternalAD` restricts
all three quantifiers. The bridge to `Game.DetOn` only removes the guards on
plays and strategies, leaving the payoff guard intact.

The representation hypotheses (e.g. injectivity and exhaustiveness of the
codes in `R`) belong to the application. The transfer results here work for
any coding function. `Subset` uses the ambient relation, which gives the
same test on internal objects in a transitive class. For an arbitrary
domain, use `InternalADIn` and `PayoffsIn` to restrict the subset test too.
-/

namespace Tsumugi.SetTheory

open Game

/-! ## Strategies as reals -/

namespace History

/-- The code of `a :: l` is `2^a * (2 * encode l + 1)`. -/
private def push (k : Nat) : Nat → Nat
  | 0 => 2 * k + 1
  | a+1 => 2 * push k a

def encode : List Nat → Nat
  | [] => 0
  | a :: l => push (encode l) a

private def bump : List Nat → List Nat
  | [] => []
  | a :: l => (a+1) :: l

/-- Read one binary digit. An odd number starts a new head, a positive
even number increases the current head. Structural recursion on fuel
keeps the computation independent of any choice operator. -/
private def readBits : Nat → Nat → List Nat
  | 0, _ => []
  | b+1, n =>
    if n = 0 then []
    else
      let l := readBits b (n / 2)
      if n % 2 = 0 then bump l else 0 :: l

def decode (n : Nat) : List Nat := readBits n n

private theorem div_odd (k : Nat) : (2 * k + 1) / 2 = k := by
  have d := Nat.div_add_mod (2 * k + 1) 2
  rw [Nat.mul_add_mod] at d
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.succ.inj d)

private theorem push_pos (k a : Nat) : 0 < push k a := by
  induction a with
  | zero => exact Nat.succ_pos _
  | succ a ih => exact Nat.mul_pos (by decide) ih

private theorem read_encode (l : List Nat) (b : Nat) (h : encode l ≤ b) :
    readBits b (encode l) = l := by
  induction l generalizing b with
  | nil => cases b <;> rfl
  | cons a l ih =>
    change push (encode l) a ≤ b at h
    change readBits b (push (encode l) a) = a :: l
    induction a generalizing b with
    | zero =>
      cases b with
      | zero => exact False.elim (Nat.not_le_of_lt (push_pos _ _) h)
      | succ b =>
        rw [readBits, ite_eq_right (Nat.ne_of_gt (push_pos _ _)), push, div_odd,
          Nat.mul_add_mod, ite_eq_right (by decide : ¬ 1 % 2 = 0)]
        have e : 2 * encode l ≤ b := Nat.le_of_succ_le_succ h
        rw [Nat.two_mul] at e
        rw [ih b (Nat.le_trans (Nat.le_add_right _ _) e)]
    | succ a step =>
      cases b with
      | zero => exact False.elim (Nat.not_le_of_lt (push_pos _ _) h)
      | succ b =>
        rw [readBits, ite_eq_right (Nat.ne_of_gt (push_pos _ _)), push,
          Nat.mul_div_cancel_left _ (by decide), Nat.mul_mod_right, ite_eq_left rfl]
        rw [push, Nat.two_mul] at h
        have e := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (push_pos _ _)) h
        rw [step b (Nat.le_of_lt_succ e)]
        rfl

theorem decode_encode (l : List Nat) : decode (encode l) = l :=
  read_encode l _ (Nat.le_refl _)

private theorem encode_bump (l : List Nat) : encode (bump l) = 2 * encode l := by
  cases l <;> rfl

private theorem encode_read (b n : Nat) (h : n ≤ b) : encode (readBits b n) = n := by
  induction b generalizing n with
  | zero => exact (Nat.eq_zero_of_le_zero h).symm
  | succ b ih =>
    have d := Nat.div_add_mod n 2
    have small : n / 2 ≤ b := by
      have e := Nat.le_trans (Nat.le.intro d) h
      rw [Nat.two_mul] at e
      cases q : n / 2 with
      | zero => exact Nat.zero_le _
      | succ k =>
        rw [q] at e
        exact Nat.le_trans (Nat.le_add_right _ k) (Nat.le_of_succ_le_succ e)
    rw [readBits]
    by_cases hz : n = 0
    · rw [ite_eq_left hz, encode, hz]
    rw [ite_eq_right hz]
    cases Nat.mod_two_eq_zero_or_one n with
    | inl even =>
      rw [ite_eq_left even, encode_bump, ih _ small]
      rw [even, Nat.add_zero] at d
      exact d
    | inr odd =>
      rw [odd, ite_eq_right (by decide : ¬ 1 = 0), encode, push, ih _ small]
      rw [odd] at d
      exact d

theorem encode_decode (n : Nat) : encode (decode n) = n :=
  encode_read n n (Nat.le_refl _)

end History

def encodeStrategy (σ : Strategy) : Play := fun i => σ (History.decode i)

def decodeStrategy (x : Play) : Strategy := fun s => x (History.encode s)

theorem decode_encode_strategy (σ : Strategy) : decodeStrategy (encodeStrategy σ) = σ :=
  funext fun s => congrArg σ (History.decode_encode s)

theorem encode_decode_strategy (x : Play) : encodeStrategy (decodeStrategy x) = x :=
  funext fun i => congrArg x (History.encode_decode i)

/-! ## Relativized games -/

universe u

variable {U : Type u} (E : MembershipRel U) (M : Class U) (real : Play → U) (R : U)

/-- Every play (hence also every strategy code) is present in this class. -/
def AllReals : Prop := ∀ x, M (real x)

/-- Interpret a set as a predicate on plays. -/
def payoff (a : U) : Payoff := fun x => E (real x) a

/-- Payoffs represented by ambient subsets of the real line belonging to the class. -/
def Payoffs (E : MembershipRel U) (M : Class U) (real : Play → U) (R : U)
    (W : Payoff) : Prop :=
  ∃ a, M a ∧ Subset E a R ∧ payoff E real a = W

/-- A winning strategy code must be available in the class, and is
tested against all plays available there. -/
def InternalDetermined (W : Payoff) : Prop :=
  (∃ c, M (real c) ∧ ∀ x, M (real x) → Follows .first (decodeStrategy c) x → W x) ∨
  (∃ c, M (real c) ∧ ∀ x, M (real x) → Follows .second (decodeStrategy c) x → ¬ W x)

/-- Determinacy for the ambient subsets of `R` belonging to the class.
Use `InternalADIn` to interpret subsethood inside a nontransitive domain. -/
def InternalAD (E : MembershipRel U) (M : Class U) (real : Play → U) (R : U) : Prop :=
  ∀ a, M a → Subset E a R → InternalDetermined M real (payoff E real a)

/-- In a general domain, quantify over the elements visible in that domain
when checking subsethood. As before, the coding function is supplied externally. -/
def PayoffsIn (E : MembershipRel U) (M : Class U) (real : Play → U) (R : U)
    (W : Payoff) : Prop :=
  ∃ a, M a ∧ SubsetIn E M a R ∧ payoff E real a = W

/-- All four domains of quantification are guarded, including the elements
of a candidate payoff. This does not require transitivity. -/
def InternalADIn (E : MembershipRel U) (M : Class U) (real : Play → U) (R : U) : Prop :=
  ∀ a, M a → SubsetIn E M a R → InternalDetermined M real (payoff E real a)

variable {E M real R} {N : Class U}

theorem InternalADIn.toInternalAD (ad : InternalADIn E M real R) : InternalAD E M real R :=
  fun a ha sub => ad a ha (fun _ _ hz => sub hz)

theorem internalADIn_iff_of_transitive (tr : Transitive E M) :
    InternalADIn E M real R ↔ InternalAD E M real R :=
  ⟨InternalADIn.toInternalAD, fun ad a ha sub => ad a ha ((subsetIn_iff tr ha).mp sub)⟩

theorem payoffsIn_iff_of_transitive (tr : Transitive E M) (W : Payoff) :
    PayoffsIn E M real R W ↔ Payoffs E M real R W :=
  exists_congr fun _ => and_congr_right fun ha => and_congr (subsetIn_iff tr ha) Iff.rfl

theorem allReals_of_mem (ht : Transitive E M) (hR : M R)
    (codes : ∀ x, E (real x) R) : AllReals M real :=
  fun x => ht (codes x) hR

theorem internalDetermined_iff (h : AllReals M real) (W : Payoff) :
    InternalDetermined M real W ↔ Determined W := by
  constructor
  · intro det
    cases det with
    | inl first =>
      obtain ⟨c, _, wins⟩ := first
      exact .inl ⟨decodeStrategy c, fun x => wins x (h x)⟩
    | inr second =>
      obtain ⟨c, _, wins⟩ := second
      exact .inr ⟨decodeStrategy c, fun x => wins x (h x)⟩
  · intro det
    cases det with
    | inl first =>
      obtain ⟨σ, wins⟩ := first
      refine .inl ⟨encodeStrategy σ, h _, fun x _ => ?_⟩
      rw [decode_encode_strategy]
      exact wins x
    | inr second =>
      obtain ⟨σ, wins⟩ := second
      refine .inr ⟨encodeStrategy σ, h _, fun x _ => ?_⟩
      rw [decode_encode_strategy]
      exact wins x

/-- Sharing all reals removes exactly the guards on plays and strategies. -/
theorem internalAD_iff (h : AllReals M real) :
    InternalAD E M real R ↔ DetOn (Payoffs E M real R) := by
  constructor
  · rintro ad _ ⟨a, ha, sub, rfl⟩
    exact (internalDetermined_iff h _).mp (ad a ha sub)
  · intro det a ha sub
    exact (internalDetermined_iff h _).mpr (det _ ⟨a, ha, sub, rfl⟩)

/-- With all real codes present, the internally computed payoff family
is the only restriction left in the fully guarded statement. -/
theorem internalADIn_iff (h : AllReals M real) :
    InternalADIn E M real R ↔ DetOn (PayoffsIn E M real R) := by
  constructor
  · rintro ad _ ⟨a, ha, sub, rfl⟩
    exact (internalDetermined_iff h _).mp (ad a ha sub)
  · intro det a ha sub
    exact (internalDetermined_iff h _).mpr (det _ ⟨a, ha, sub, rfl⟩)

/-- If no new real codes occur in the larger domain, every strategy
witness there is available in the smaller one. Neither domain needs to
contain every external play. -/
theorem InternalAD.restrict_same (ad : InternalAD E N real R) (sub : Included M N)
    (same : ∀ x, N (real x) → M (real x)) : InternalAD E M real R := by
  intro a ha inc
  rcases ad a (sub ha) inc with ⟨c, hc, win⟩ | ⟨c, hc, win⟩
  · exact .inl ⟨c, same c hc, fun x hx => win x (sub hx)⟩
  · exact .inr ⟨c, same c hc, fun x hx => win x (sub hx)⟩

theorem InternalAD.restrict (ad : InternalAD E N real R) (sub : Included M N)
    (h : AllReals M real) : InternalAD E M real R :=
  ad.restrict_same sub (fun x _ => h x)

theorem InternalAD.excludes (ad : InternalAD E M real R) (h : AllReals M real)
    {a : U} (sub : Subset E a R) (bad : ¬ Determined (payoff E real a)) : ¬ M a :=
  fun ha => bad ((internalDetermined_iff h _).mp (ad a ha sub))

/-- The ambient choice of representatives yields an external payoff. -/
theorem InternalAD.omitsSection (ad : InternalAD E M real R) (h : AllReals M real)
    {s : TailClass → Play} (hs : IsSection s) : ¬ Payoffs E M real R (win s) :=
  outside ((internalAD_iff h).mp ad) s hs

/-- Producing a set in the outer class requires a representation there.
The existence of an ambient Lean predicate alone is insufficient. -/
theorem InternalAD.proper (ad : InternalAD E M real R) (h : AllReals M real)
    {s : TailClass → Play} (hs : IsSection s) (code : Payoffs E N real R (win s)) :
    ∃ a, N a ∧ Subset E a R ∧ ¬ M a := by
  obtain ⟨a, ha, sub, eq⟩ := code
  exact ⟨a, ha, sub, fun mem => ad.omitsSection h hs ⟨a, mem, sub, eq⟩⟩

end Tsumugi.SetTheory
