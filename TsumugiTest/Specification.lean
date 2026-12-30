import TsumugiTactic.Semantics.Specification

/-! Specifications are elaborated once, before any of the local overrides. -/
namespace TsumugiTest.Spec
def standard : Prop := (1 : Nat) = 0
def actual : Prop := Nat.zero = Nat.zero
def truth : Prop := True

section
local instance : OfNat Nat 1 := ⟨0⟩
theorem swapped : (1 : Nat) = 0 := rfl
#tsumugi_matches swapped actual
/-- error: TsumugiTest.Spec.swapped: full statement does not definitionally match
TsumugiTest.Spec.standard -/
#guard_msgs (whitespace := lax) in
#tsumugi_matches swapped standard
end

#tsumugi_matches swapped actual
/-- error: TsumugiTest.Spec.swapped: full statement does not definitionally match
TsumugiTest.Spec.standard -/
#guard_msgs (whitespace := lax) in
#tsumugi_matches swapped standard

theorem extra (_ : True) : True := trivial
/-- error: TsumugiTest.Spec.extra: full statement does not definitionally match
TsumugiTest.Spec.truth -/
#guard_msgs (whitespace := lax) in
#tsumugi_matches extra truth

-- A definition depending even indirectly on the submitted theorem is not a reference.
def dependent : Prop := let _ := swapped; actual
def wrapped : Prop := dependent
/-- error: TsumugiTest.Spec.wrapped: specification depends on TsumugiTest.Spec.swapped -/
#guard_msgs (whitespace := lax) in
#tsumugi_matches swapped wrapped

def badShape (P : Prop) : Prop := P
/-- error: TsumugiTest.Spec.badShape: expected a closed Prop. Put all quantifiers inside the
definition. -/
#guard_msgs (whitespace := lax) in
#tsumugi_matches swapped badShape
/-- error: TsumugiTest.Spec.swapped: expected a safe definition of a proposition -/
#guard_msgs (whitespace := lax) in
#tsumugi_matches swapped swapped

def isRefl.{u} : Prop := ∀ (X : Type u) (x : X), x = x
theorem reflAll.{v} {Y : Type v} (y : Y) : y = y := rfl
#tsumugi_matches reflAll isRefl
theorem reflZero {Y : Type} (y : Y) : y = y := rfl
/-- error: TsumugiTest.Spec.reflZero: expected 1 universe parameters, found 0 -/
#guard_msgs (whitespace := lax) in
#tsumugi_matches reflZero isRefl

def pairSpec.{u,v} : Prop := ∀ (X : Type u) (_Y : Type v) (x : X), x = x
theorem pair.{a,b} (X : Type a) (_Y : Type b) (x : X) : x = x := rfl
#tsumugi_matches pair pairSpec
theorem flip.{a,b} (X : Type b) (_Y : Type a) (x : X) : x = x := rfl
/-- error: TsumugiTest.Spec.flip: full statement does not definitionally match
TsumugiTest.Spec.pairSpec -/
#guard_msgs (whitespace := lax) in
#tsumugi_matches flip pairSpec

-- The bridge direction and the complete endpoints are checked.
theorem good : actual ↔ True := ⟨fun _ => trivial, fun _ => rfl⟩
#tsumugi_equiv swapped truth using good
/-- error: TsumugiTest.Spec.swapped: full statement does not definitionally match
TsumugiTest.Spec.truth -/
#guard_msgs (whitespace := lax) in
#tsumugi_matches swapped truth

theorem reverse : True ↔ actual := good.symm
/-- error: TsumugiTest.Spec.reverse: expected an equivalence from the full statement of
TsumugiTest.Spec.swapped to TsumugiTest.Spec.truth -/
#guard_msgs (whitespace := lax) in
#tsumugi_equiv swapped truth using reverse
theorem wrong : True ↔ True := Iff.rfl
/-- error: TsumugiTest.Spec.wrong: expected an equivalence from the full statement of
TsumugiTest.Spec.swapped to TsumugiTest.Spec.truth -/
#guard_msgs (whitespace := lax) in
#tsumugi_equiv swapped truth using wrong

theorem extraBridge (_ : True) : actual ↔ True := good
/-- error: TsumugiTest.Spec.extraBridge: expected an equivalence from the full statement of
TsumugiTest.Spec.swapped to TsumugiTest.Spec.truth -/
#guard_msgs (whitespace := lax) in
#tsumugi_equiv swapped truth using extraBridge

-- All three inputs must respect the shared budget independently.
theorem classicalBridge : actual ↔ True :=
  (fun (_ : True) => good) (Classical.choice ⟨trivial⟩)
/-- error: TsumugiTest.Spec.classicalBridge: proof exceeds the shared axiom limit:
[Classical.choice] -/
#guard_msgs (whitespace := lax) in
#tsumugi_equiv swapped truth using classicalBridge

theorem classicalProof : actual := Classical.choice ⟨rfl⟩
/-- error: TsumugiTest.Spec.classicalProof: proof exceeds the shared axiom limit:
[Classical.choice] -/
#guard_msgs (whitespace := lax) in
#tsumugi_matches classicalProof actual

noncomputable def classicalSpec : Prop := Classical.choice (show Nonempty Prop from ⟨True⟩)
/-- error: TsumugiTest.Spec.classicalSpec: specification exceeds the shared axiom limit:
[Classical.choice] -/
#guard_msgs (whitespace := lax) in
#tsumugi_matches swapped classicalSpec
end TsumugiTest.Spec
