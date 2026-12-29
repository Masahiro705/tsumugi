import Tsumugi.Tactic

/-! Negative control for Lean issue #15226. Keep the definitions in a
different module from the consumer. Neither file belongs to shared math. -/
namespace TsumugiTest.AuditFixture

mutual
  inductive Parent : Prop where
    | left : Child₁ → Parent
    | right : Child₂ → Parent
    | extra : (Classical.choice (inferInstance : Nonempty Nat) = 0) → Parent
  inductive Child₁ : Prop where
    | mk : Child₁
    | link : Parent → Child₁
  inductive Child₂ : Prop where
    | mk : Child₂
    | link : Parent → Child₂
end

theorem one : Child₁ := by
  fail_if_success ts_guard! (exact Child₁.mk)
  exact Child₁.mk

theorem two : Child₂ := Child₂.mk

#tsumugi_check one [Classical.choice]
#tsumugi_check two [Classical.choice]

end TsumugiTest.AuditFixture
