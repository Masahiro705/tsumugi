/-!
# Rational numbers from integer fractions

Denominators may have either sign. A fraction is introduced only with a
nonzero proof. Every operation descends to the quotient, so no function
chooses a representative. Equality compares cross-products and can be
decided without reducing a fraction to lowest terms.
-/

namespace Tsumugi

private structure Fraction where
  num : Int
  den : Int
  valid : den ≠ 0

private instance fractions : Setoid Fraction where
  r x y := x.num * y.den = y.num * x.den
  iseqv := by
    refine ⟨fun _ => rfl, fun h => h.symm, ?_⟩
    intro x y z h k
    apply Int.eq_of_mul_eq_mul_right y.valid
    calc
      _ = x.num * y.den * z.den := Int.mul_right_comm ..
      _ = y.num * z.den * x.den := by rw [h, Int.mul_right_comm]
      _ = _ := by rw [k, Int.mul_right_comm]

/-- Fractions are equal precisely when their cross products agree. -/
def Rational := Quotient fractions

namespace Rational

universe u

def frac (a b : Int) (hb : b ≠ 0) : Rational := Quotient.mk fractions ⟨a, b, hb⟩

theorem frac_eq_iff {a b c d : Int} {hb : b ≠ 0} {hd : d ≠ 0} :
    frac a b hb = frac c d hd ↔ a*d = c*b :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := fractions) (a := ⟨a, b, hb⟩) (b := ⟨c, d, hd⟩) h⟩

instance : DecidableEq Rational :=
  letI : (a b : Fraction) → Decidable (a ≈ b) := fun a b =>
    inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))
  Quotient.decidableEq

/-- To prove a proposition about a rational number it suffices to prove
it about arbitrary valid fractions. This does not select representatives. -/
@[elab_as_elim]
theorem induction {P : Rational → Prop} (x : Rational)
    (step : ∀ a b (hb : b ≠ 0), P (frac a b hb)) : P x :=
  Quotient.inductionOn x fun f => step f.num f.den f.valid

/-- Define a value on rational numbers by giving a formula on fractions
and proving its invariance under changes of representative. -/
def lift {A : Sort u} (f : (a b : Int) → b ≠ 0 → A)
    (wellDefined : ∀ a b c d hb hd, a*d = c*b → f a b hb = f c d hd)
    (x : Rational) : A :=
  Quotient.liftOn x (fun q => f q.num q.den q.valid)
    (fun _ _ h => wellDefined _ _ _ _ _ _ h)

def ofInt (a : Int) : Rational := frac a 1 Int.one_ne_zero
def ofNat (n : Nat) : Rational := ofInt (Int.ofNat n)

instance : Zero Rational := ⟨ofInt 0⟩
instance : One Rational := ⟨ofInt 1⟩

theorem frac_eq_zero_iff {a b : Int} {hb : b ≠ 0} : frac a b hb = 0 ↔ a = 0 := by
  change frac a b hb = frac 0 1 _ ↔ _
  rw [frac_eq_iff, Int.mul_one, Int.zero_mul]

theorem ofInt_inj {a b : Int} : ofInt a = ofInt b ↔ a = b := by
  unfold ofInt
  rw [frac_eq_iff, Int.mul_one, Int.mul_one]

theorem ofNat_inj {a b : Nat} : ofNat a = ofNat b ↔ a = b :=
  ofInt_inj.trans Int.ofNat_inj

theorem zero_ne_one : (0 : Rational) ≠ 1 :=
  fun h => Int.zero_ne_one (ofInt_inj.mp h)

private theorem mul_compat {a b c d a' b' c' d' : Int} (h : a*b' = a'*b) (k : c*d' = c'*d) :
    a*c*(b'*d') = a'*c'*(b*d) := by
  calc
    _ = a*b'*(c*d') := by simp only [Int.mul_left_comm, Int.mul_comm]
    _ = _ := by rw [h, k]; simp only [Int.mul_left_comm, Int.mul_comm]

private theorem add_compat {a b c d a' b' c' d' : Int} (h : a*b' = a'*b) (k : c*d' = c'*d) :
    (a*d + c*b)*(b'*d') = (a'*d' + c'*b')*(b*d) := by
  rw [Int.add_mul, Int.add_mul]
  congr 1
  · exact mul_compat h (Int.mul_comm d d')
  · calc
      _ = c*d'*(b*b') := by simp only [Int.mul_left_comm, Int.mul_comm]
      _ = _ := by rw [k]; simp only [Int.mul_left_comm, Int.mul_comm]

-- A structural bound on the first argument lets us prove divisibility
-- without importing the classical well-founded induction theorem.
private theorem gcd_divides (m n : Nat) : Nat.gcd m n ∣ m ∧ Nat.gcd m n ∣ n := by
  suffices ∀ k a b : Nat, a < k → Nat.gcd a b ∣ a ∧ Nat.gcd a b ∣ b from
    this (m+1) m n (Nat.lt_succ_self m)
  intro k
  induction k with
  | zero => exact fun a _ h => False.elim (Nat.not_lt_zero a h)
  | succ k ih =>
    intro a b h
    cases a with
    | zero =>
      rw [Nat.gcd_zero_left]
      exact ⟨Nat.dvd_zero _, Nat.dvd_refl _⟩
    | succ a =>
      have smaller := Nat.lt_of_lt_of_le (Nat.mod_lt b (Nat.succ_pos a)) (Nat.lt_succ_iff.mp h)
      have step := ih (b % (a+1)) (a+1) smaller
      rw [Nat.gcd_succ]
      exact ⟨step.2, (Nat.dvd_mod_iff step.2).mp step.1⟩

private theorem commonFactor (a b : Int) :
    (Int.gcd a b : Int) ∣ a ∧ (Int.gcd a b : Int) ∣ b :=
  let h := gcd_divides a.natAbs b.natAbs
  ⟨Int.ofNat_dvd_left.mpr h.1, Int.ofNat_dvd_left.mpr h.2⟩

/-- Cancel the common factor after arithmetic. This keeps denominators
under control without requiring normalized input or exposing representatives. -/
private def reducePair (a b : Int) (hb : b ≠ 0) : Rational :=
  let g : Int := Int.gcd a b
  frac (a / g) (b / g) (by
    intro h
    have e : b / g * g = b := Int.ediv_mul_cancel (commonFactor a b).2
    rw [h, Int.zero_mul] at e
    exact hb e.symm)

private theorem reducePair_eq (a b : Int) (hb : b ≠ 0) :
    reducePair a b hb = frac a b hb := by
  let g : Int := Int.gcd a b
  have hg : g ≠ 0 := by
    intro e
    have h : b / g * g = b := Int.ediv_mul_cancel (commonFactor a b).2
    rw [e, Int.mul_zero] at h
    exact hb h.symm
  apply frac_eq_iff.mpr
  apply Int.eq_of_mul_eq_mul_right hg
  change a / g * b * g = a * (b / g) * g
  rw [Int.mul_right_comm, Int.ediv_mul_cancel (commonFactor a b).1,
      Int.mul_assoc, Int.ediv_mul_cancel (commonFactor a b).2]

instance : Add Rational where
  add x y := Quotient.liftOn₂ x y
    (fun f g => reducePair (f.num * g.den + g.num * f.den) (f.den * g.den)
      (Int.mul_ne_zero f.valid g.valid))
    (by
      intro _ _ _ _ h k
      rw [reducePair_eq, reducePair_eq]
      exact frac_eq_iff.mpr (add_compat h k))

instance : Mul Rational where
  mul x y := Quotient.liftOn₂ x y
    (fun f g => reducePair (f.num * g.num) (f.den * g.den) (Int.mul_ne_zero f.valid g.valid))
    (by
      intro _ _ _ _ h k
      rw [reducePair_eq, reducePair_eq]
      exact frac_eq_iff.mpr (mul_compat h k))

instance : Neg Rational where
  neg x := Quotient.liftOn x (fun f => frac (-f.num) f.den f.valid) (by
    intro f g h
    apply frac_eq_iff.mpr
    rw [Int.neg_mul, Int.neg_mul]
    exact congrArg Neg.neg h)

theorem frac_add (a b c d : Int) (hb : b ≠ 0) (hd : d ≠ 0) :
    frac a b hb + frac c d hd = frac (a*d + c*b) (b*d) (Int.mul_ne_zero hb hd) :=
  reducePair_eq _ _ _

theorem frac_mul (a b c d : Int) (hb : b ≠ 0) (hd : d ≠ 0) :
    frac a b hb * frac c d hd = frac (a*c) (b*d) (Int.mul_ne_zero hb hd) :=
  reducePair_eq _ _ _

theorem neg_frac (a b : Int) (hb : b ≠ 0) : -frac a b hb = frac (-a) b hb := rfl

theorem ofInt_add (a b : Int) : ofInt (a+b) = ofInt a + ofInt b := by
  unfold ofInt
  rw [frac_add, frac_eq_iff]
  simp only [Int.mul_one]

theorem ofInt_mul (a b : Int) : ofInt (a*b) = ofInt a * ofInt b := by
  unfold ofInt
  rw [frac_mul, frac_eq_iff]
  simp only [Int.mul_one]

theorem ofInt_neg (a : Int) : ofInt (-a) = -ofInt a := rfl

theorem ofNat_add (a b : Nat) : ofNat (a+b) = ofNat a + ofNat b :=
  (congrArg ofInt (Int.natCast_add a b)).trans (ofInt_add _ _)

theorem ofNat_mul (a b : Nat) : ofNat (a*b) = ofNat a * ofNat b :=
  (congrArg ofInt (Int.natCast_mul a b)).trans (ofInt_mul _ _)

theorem add_assoc (x y z : Rational) : x + y + z = x + (y + z) := by
  induction x using induction with | step a b hb
  induction y using induction with | step c d hd
  induction z using induction with | step e f hf
  rw [frac_add, frac_add, frac_add, frac_add, frac_eq_iff]
  simp only [Int.add_mul, Int.add_assoc]
  simp only [Int.mul_left_comm, Int.mul_comm]

theorem add_comm (x y : Rational) : x + y = y + x := by
  induction x using induction with | step a b hb
  induction y using induction with | step c d hd
  rw [frac_add, frac_add, frac_eq_iff, Int.add_comm, Int.mul_comm b d]

theorem zero_add (x : Rational) : 0 + x = x := by
  induction x using induction with | step a b hb
  change frac 0 1 Int.one_ne_zero + _ = _
  rw [frac_add, frac_eq_iff, Int.zero_mul, Int.zero_add, Int.mul_one, Int.one_mul]

theorem neg_add_cancel (x : Rational) : -x + x = 0 := by
  induction x using induction with | step a b hb
  rw [neg_frac, frac_add, frac_eq_zero_iff, Int.neg_mul, Int.add_left_neg]

theorem mul_assoc (x y z : Rational) : x*y*z = x*(y*z) := by
  induction x using induction with | step a b hb
  induction y using induction with | step c d hd
  induction z using induction with | step e f hf
  rw [frac_mul, frac_mul, frac_mul, frac_mul, frac_eq_iff, Int.mul_assoc a, Int.mul_assoc b]

theorem mul_comm (x y : Rational) : x*y = y*x := by
  induction x using induction with | step a b hb
  induction y using induction with | step c d hd
  rw [frac_mul, frac_mul, frac_eq_iff, Int.mul_comm a c, Int.mul_comm b d]

theorem one_mul (x : Rational) : 1*x = x := by
  induction x using induction with | step a b hb
  change frac 1 1 Int.one_ne_zero * _ = _
  rw [frac_mul, frac_eq_iff, Int.one_mul, Int.one_mul]

theorem mul_one (x : Rational) : x*1 = x := (mul_comm _ _).trans (one_mul x)

theorem zero_mul (x : Rational) : 0*x = 0 := by
  induction x using induction with | step a b hb
  change frac 0 1 Int.one_ne_zero * _ = _
  rw [frac_mul, frac_eq_zero_iff, Int.zero_mul]

theorem mul_zero (x : Rational) : x*0 = 0 := (mul_comm _ _).trans (zero_mul x)

theorem mul_add (x y z : Rational) : x*(y+z) = x*y + x*z := by
  induction x using induction with | step a b hb
  induction y using induction with | step c d hd
  induction z using induction with | step e f hf
  rw [frac_add, frac_mul, frac_mul, frac_mul, frac_add, frac_eq_iff]
  simp only [Int.add_mul, Int.mul_add]
  simp only [Int.mul_left_comm, Int.mul_comm]

theorem add_mul (x y z : Rational) : (x+y)*z = x*z + y*z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

/-- Uniqueness of a reciprocal ensures the swap descends to the quotient.
This proof uses no extraction from an existence proposition. -/
private instance reciprocalSubsingleton (x : Rational) :
    Subsingleton {y : Rational // x*y = 1} where
  allEq y z := Subtype.ext (by
    calc
      y.val = y.val * 1 := (mul_one _).symm
      _ = y.val * (x * z.val) := by rw [z.property]
      _ = z.val := by rw [← mul_assoc, mul_comm y.val, y.property, one_mul])

private abbrev ReciprocalAt (x : Rational) := x ≠ 0 → {y : Rational // x*y = 1}

def reciprocal (x : Rational) : x ≠ 0 → {y : Rational // x*y = 1} :=
  Quotient.recOnSubsingleton (motive := fun t => ReciprocalAt t)
    (h := fun f => ⟨fun g k => funext fun hn =>
      (reciprocalSubsingleton (frac f.num f.den f.valid)).allEq (g hn) (k hn)⟩) x (by
    rintro ⟨a, b, hb⟩
    change frac a b hb ≠ 0 → {y : Rational // frac a b hb*y = 1}
    intro h
    refine ⟨frac b a (fun ha => h (frac_eq_zero_iff.mpr ha)), ?_⟩
    change _ = frac 1 1 Int.one_ne_zero
    rw [frac_mul, frac_eq_iff, Int.mul_one, Int.one_mul, Int.mul_comm])

theorem reciprocal_frac (a b : Int) (ha : a ≠ 0) (hb : b ≠ 0) :
    (reciprocal (frac a b hb) (fun h => ha (frac_eq_zero_iff.mp h))).val = frac b a ha :=
  rfl

end Rational
end Tsumugi
