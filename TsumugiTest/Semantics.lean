import Tsumugi.Tactic

/-!
# The numeral regressions

The line numbers refer to the BuddenPing examples at
https://gist.github.com/BuddenPing/7c7b3b1f742c360967d621191f1a00c2 .
Keep the original statements testable after section-local overrides expire.
The audit must separate six affected statements from legitimate equalities.
-/

namespace TsumugiTest.Semantics
open Lean TsumugiTactic.Semantics

section
  local instance : OfNat Nat 0 := ⟨1⟩
  local instance : OfNat Nat 1 := ⟨1⟩
  theorem line17 : (1 : Nat) = 0 := rfl
end

section
  local instance : OfNat Nat 0 := ⟨37⟩
  local instance : OfNat Nat 1 := ⟨37⟩
  theorem line23 : (1 : Nat) = 0 := rfl
  example : (1 : Nat) = 0 := by
    fail_if_success ts_guard (rfl)
    fail_if_success ts_guard! (rfl)
    fail_if_success ts_auto
    rfl
end

section
  local instance : OfNat Nat 0 := ⟨0⟩
  local instance : OfNat Nat 1 := ⟨0⟩
  theorem line52 : (1 : Nat) = 0 := rfl
  theorem line53 : (1 : Nat) = 0 := by simp only [line52]
end

section
  local instance : OfNat Int 0 := ⟨5⟩
  local instance : OfNat Int 1 := ⟨5⟩
  theorem line76 : (1 : Int) = 0 := rfl
end

section
  def c : Nat := Nat.rec 1 (fun _ _ => 1) 0
  local instance : OfNat Nat 0 := ⟨c⟩
  local instance : OfNat Nat 1 := ⟨c⟩
  theorem line107 : (1 : Nat) = 0 := rfl
end

#tsumugi_axioms line52 []
#tsumugi_inputs line52 []
example : Nat.zero = Nat.zero := line52
example : (37 : Nat) = 37 := line23

/-- error: TsumugiTest.Semantics.line52 (type) [TS-NUM mismatch] Nat literal 1 denotes 0 -/
#guard_msgs (substring := true) in
#tsumugi_check line52 []

/-- error: TsumugiTest.Semantics.line23 (type) [TS-NUM mismatch] Nat literal 1 denotes 37 -/
#guard_msgs (substring := true) in
#tsumugi_check line23

/-- error: TsumugiTest.Semantics.line53 (type) [TS-NUM mismatch] Nat literal 1 denotes 0 -/
#guard_msgs (substring := true) in
#tsumugi_semantics line53

/-- error: TsumugiTest.Semantics.line52: outside shared axiom bound: [], numeric findings: -/
#guard_msgs (substring := true, drop info, error) in
#tsumugi_audit_full line52

/-- [TS-REFL info] the two sides are definitionally equal (37 = 37) -/
#guard_msgs (substring := true) in
#tsumugi_audit line23

theorem clean : (42 : Nat) = 42 := by ts_guard! (rfl)
theorem fin : (42 : Fin 1) = 0 := rfl
def zero : Nat := 1
def one : Nat := 1
theorem names : one = zero := rfl
#tsumugi_check clean []
#tsumugi_semantics names
#tsumugi_check fin

/-- [TS-SINGLE info] the equality is in Fin 1 -/
#guard_msgs (substring := true) in
#tsumugi_audit_full fin

-- Count the distinct altered subterms in each statement, independently of its proof.
run_cmd Elab.Command.liftTermElabM do
  for (n, count) in #[(``line17, 1), (``line23, 2), (``line52, 1), (``line53, 1),
                      (``line76, 2), (``line107, 1), (``clean, 0), (``fin, 0), (``names, 0)] do
    let results ← inspectExpr (← getConstInfo n).type
    unless results.size == count && results.all (fun f => f.severity == .mismatch) do
      throwError "unexpected numeric audit of {n}: {results.map Finding.render}"

-- A different instance with the same meaning passes.
section
  local instance : OfNat Nat 1 := ⟨Nat.succ Nat.zero⟩
  theorem faithful : (1 : Nat) = Nat.succ Nat.zero := by ts_guard! (rfl)
  #tsumugi_check faithful []
  /-- [TS-INSTANCE info] Nat literal 1 uses another instance with the standard value -/
  #guard_msgs (substring := true) in
  #tsumugi_audit faithful
end

section
  def N := Nat
  local instance : OfNat N 9 := ⟨Nat.zero⟩
  def hidden : N := 9
  def nested : N := hidden
  theorem viaAlias : nested = Nat.zero := rfl
  theorem inside (p : N → Prop) : p 9 → p Nat.zero := fun h => h
  theorem lambda : (fun (_ : N) => (9 : N)) = fun _ => Nat.zero := rfl
  theorem binding : (let x : N := 9; x) = Nat.zero := rfl
end

/-- error: TsumugiTest.Semantics.hidden (body) [TS-NUM mismatch] Nat literal 9 denotes 0 -/
#guard_msgs (substring := true) in
#tsumugi_check viaAlias

run_cmd Elab.Command.liftTermElabM do
  for n in #[``inside, ``lambda, ``binding] do
    let a ← inspectExpr (← getConstInfo n).type
    unless a.any (·.blocks) do throwError "missed a nested literal in {n}"

section
  local instance : OfNat Int 1 := ⟨Int.negSucc 3⟩
  theorem negative : (1 : Int) = -4 := rfl
  /-- Int literal 1 denotes -4 -/
  #guard_msgs (substring := true) in
  #tsumugi_semantics negative
end

section
  opaque hiddenValue : Nat := 0
  local instance : OfNat Nat 1 := ⟨hiddenValue⟩
  theorem unresolved : (1 : Nat) = hiddenValue := rfl
  /-- [TS-NUM unresolved] cannot certify the standard value of Nat literal 1 -/
  #guard_msgs (substring := true) in
  #tsumugi_semantics unresolved
end

section
  local instance : Add Nat := ⟨Nat.mul⟩
  theorem disguised (n : Nat) : n + n = n * n := rfl
  example : (0 : Nat) + 0 = 0 := by
    fail_if_success ts_guard! (rfl)
    rfl
  /-- [TS-OP unresolved] HAdd.hAdd on Nat -/
  #guard_msgs (substring := true) in
  #tsumugi_check disguised
end

theorem divided : (3 : Nat) / 0 = 0 := rfl
theorem empty (x : Fin 0) : False := Fin.elim0 x
theorem impossible (P : Prop) (h : P ∧ ¬ P) : False := h.2 h.1
/-- [TS-DOMAIN info] HDiv.hDiv has a zero divisor -/
#guard_msgs (substring := true) in
#tsumugi_audit divided

run_cmd Elab.Command.liftTermElabM do
  for n in #[``empty, ``impossible] do
    let rows ← inspectDecl n true
    unless rows.any (·.finding.code == "TS-EMPTY") do throwError "expected an empty input at {n}"
    requireClean rows

def signature : Prop := (42 : Nat) = 42
/-- Specification matched by kernel conversion: TsumugiTest.Semantics.signature -/
#guard_msgs (substring := true) in
#tsumugi_audit_full clean : signature

section
  local instance : OfNat Nat 1 := ⟨0⟩
  def forgedSpec : Prop := (1 : Nat) = 0
end

theorem zeroRefl : Nat.zero = Nat.zero := rfl
#tsumugi_matches zeroRefl forgedSpec
/-- error: TsumugiTest.Semantics.forgedSpec (body) [TS-NUM mismatch] Nat literal 1 denotes 0 -/
#guard_msgs (substring := true, drop info, error) in
#tsumugi_audit_full zeroRefl : forgedSpec

-- Standard but potentially unexpected arithmetic: advisory, not a proof error.
theorem fractionalExponent : (-8 : Int) ^ (1 / 3 : Nat) = 1 := rfl
theorem clippedSubtraction : (2 : Nat) - 3 = 0 := rfl
theorem integerQuotient : (-8 : Int) / 3 = -3 := rfl
theorem negativeDivisor : (-8 : Int) / (-3) = 3 := rfl
theorem exactQuotient : (6 : Nat) / 3 = 2 := rfl
theorem zeroQuotient : (0 : Nat) / 3 = 0 := rfl
theorem equalSubtraction : (3 : Nat) - 3 = 0 := rfl
theorem signedSubtraction : (2 : Int) - 3 = -1 := rfl
theorem variableQuotient (n : Nat) : n / 3 = n / 3 := rfl

#tsumugi_check fractionalExponent []
#tsumugi_check clippedSubtraction []
#tsumugi_check integerQuotient []

/-- [TS-LOSS info] Nat division 1 / 3 gives quotient 0, remainder 1 -/
#guard_msgs (substring := true) in
#tsumugi_audit fractionalExponent
/-- [TS-LOSS info] Nat subtraction 2 - 3 truncates to 0; signed difference is -1 -/
#guard_msgs (substring := true) in
#tsumugi_audit clippedSubtraction
/-- [TS-LOSS info] Int division -8 / 3 gives quotient -3, remainder 1 -/
#guard_msgs (substring := true) in
#tsumugi_audit integerQuotient

section
  local instance : Div Nat := ⟨fun _ _ => 0⟩
  theorem changedDivision : (1 : Nat) / 3 = 0 := rfl
end

run_cmd Elab.Command.liftTermElabM do
  -- Inspect the actual findings, not only pretty-printed messages.
  for n in #[``fractionalExponent, ``clippedSubtraction, ``integerQuotient, ``negativeDivisor] do
    let rows ← inspectDecl n true
    unless rows.any (·.finding.code == "TS-LOSS") do throwError "missing TS-LOSS at {n}"
    requireClean rows
  for n in #[``exactQuotient, ``zeroQuotient, ``equalSubtraction, ``signedSubtraction,
      ``variableQuotient, ``divided] do
    let rows ← inspectDecl n true
    if rows.any (·.finding.code == "TS-LOSS") then throwError "unexpected TS-LOSS at {n}"
    requireClean rows
  let rows ← inspectDecl ``changedDivision true
  if rows.any (·.finding.code == "TS-LOSS") then throwError "nonstandard divisor reported as standard"
  unless rows.any (·.finding.code == "TS-OP") do throwError "changed operator must be detected"

end TsumugiTest.Semantics
