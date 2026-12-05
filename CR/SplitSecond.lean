/-!
# 702.61 split second: "As long as this spell is on the stack, players can't cast other spells or
activate abilities that aren't mana abilities." (702.61a,b) Triggered abilities still trigger and
resolve; special actions (morph turn-up, 116.2) are still allowed.
-/
namespace CR.SS

inductive Act where | cast | activate (mana : Bool) | special | pass
deriving DecidableEq

/-- `ss` = a split-second spell is on the stack -/
def allowed (ss : Bool) : Act → Bool
  | .cast => !ss
  | .activate m => m || !ss
  | .special => true
  | .pass => true

theorem no_cast (a : Act) (h : allowed true a = true) : a ≠ .cast := by
  intro e; subst e; simp [allowed] at h

theorem mana_ok : allowed true (.activate true) = true := rfl
theorem special_ok : allowed true .special = true := rfl

/-- without split second the filter allows everything -/
theorem free (a : Act) : allowed false a = true := by cases a <;> simp [allowed]

/-- with split second on the stack, the only stack-adding player actions left are none:
every allowed action is a mana ability, a special action, or passing -/
theorem only_safe (a : Act) (h : allowed true a = true) : a = .activate true ∨ a = .special ∨ a = .pass := by
  cases a with
  | cast => simp [allowed] at h
  | activate m => cases m <;> simp_all [allowed]
  | special => simp
  | pass => simp
end CR.SS
