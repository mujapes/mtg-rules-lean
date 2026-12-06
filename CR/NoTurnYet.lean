/-!
# GAP 44 (302.6): "controlled continuously since their most recent turn began" with no turn yet
Engine decision (OWN CALL, no ruling found): mostRecentTurnStart : Option Time; none -> the
condition is NOT satisfied (summoning sick). Matches "it began your most recent turn under your
control" (land-animation rulings): with no such turn, nothing began it.
-/
namespace CR.NoTurnYet

/-- since: time continuous control began; start: player's most recent turn start -/
def canTapOrAttack (since : Nat) (start : Option Nat) : Bool :=
  match start with
  | none => false
  | some s => since ≤ s

theorem no_turn_sick (since : Nat) : canTapOrAttack since none = false := rfl
theorem before_turn_ok : canTapOrAttack 3 (some 5) = true := rfl
theorem gained_mid_turn_sick : canTapOrAttack 6 (some 5) = false := rfl

end CR.NoTurnYet
