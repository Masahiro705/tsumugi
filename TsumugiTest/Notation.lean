import TsumugiTactic.Semantics.Notation

/-!
The source check runs during elaboration, before an example's data disappears.
Check both a single command and the per-file option, with exact diagnostics.
-/

namespace TsumugiTest.Notation

section
  local notation "𝟘" => (1 : Nat)
  local notation "𝟙" => (1 : Nat)

  /-- error: TS-NOTATION: 𝟘 denotes 1 (expected 0) -/
  #guard_msgs in
  #tsumugi_notation in
  example : (𝟙 : Nat) = 𝟘 := rfl

  /-- info: TS-EXPANSION: 𝟘 → (1 : Nat✝) -/
  #guard_msgs (substring := true) in
  #tsumugi_notation? in
  example : 𝟘 = (1 : Nat) := rfl

  -- The proof body has no effect on the finished statement.
  /-- error: TS-NOTATION: 𝟘 denotes 1 (expected 0) -/
  #guard_msgs in
  set_option tsumugi.checkNotation true in
  example : True := by
    have _h : 𝟘 = 1 := rfl
    trivial

  -- Scoped options do not leak.
  #guard_msgs in
  example : (𝟙 : Nat) = 𝟘 := rfl
end

section
  def underlying : Int := -4
  local notation "hiddenValue" => underlying
  local notation "𝟷𝟚" => hiddenValue

  /-- error: TS-NOTATION: 𝟷𝟚 denotes -4 (expected 12) -/
  #guard_msgs in
  #tsumugi_notation in
  example : 𝟷𝟚 = underlying := rfl
end

section
  local instance : OfNat Nat 0 := ⟨37⟩
  local instance : OfNat Nat 1 := ⟨37⟩
  set_option tsumugi.checkNotation true
  /--
  error: TS-NOTATION: 1 denotes 37 (expected 1)
  ---
  error: TS-NOTATION: 0 denotes 37 (expected 0)
  -/
  #guard_msgs (whitespace := lax) in
  example : (1 : Nat) = 0 := rfl
end

/-- error: TS-NOTATION: 1 denotes 3 (expected 1) -/
#guard_msgs in
#tsumugi_notation in
example : True := by
  letI : OfNat Nat 1 := ⟨3⟩
  have _h : (1 : Nat) = 3 := rfl
  trivial

section
  local notation "０" => (1 : Nat)
  /-- error: TS-NOTATION: ０ denotes 1 (expected 0) -/
  #guard_msgs in
  #tsumugi_notation in
  example : ０ = 1 := rfl
end

section
  opaque hidden : Nat := 1
  local notation "𝟏" => hidden
  /-- error: TS-NOTATION: could not confirm the value of 𝟏 (expected 1) -/
  #guard_msgs in
  #tsumugi_notation in
  example : 𝟏 = hidden := rfl
end

section
  set_option tsumugi.checkNotation true
  local notation "𝟘" => Nat.zero
  local notation "𝟙" => Nat.succ 𝟘
  theorem faithful : 𝟙 = (1 : Nat) := rfl
  example : (42 : Fin 1) = 0 := rfl
  example : "𝟙 = 𝟘" = "𝟙 = 𝟘" := rfl
  example : (0x10 : Nat) = 1_6 := rfl
end

end TsumugiTest.Notation
