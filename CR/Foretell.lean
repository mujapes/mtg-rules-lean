/-!
# 702.143 foretell (+ 702.142 boast, 702.57 forecast: "only at a time, once per turn" family)
* foretell: during YOUR turn with priority, pay {2}: exile it face down (special action, no stack);
  castable for its foretell cost only after the turn it was foretold has ended
* boast: activate only if this creature attacked this turn and only once each turn
* forecast: activate only during your upkeep and only once each turn
-/
namespace CR.Fore

def foretellOK (myTurn hasPriority : Bool) : Bool := myTurn && hasPriority
def castForetoldOK (foretoldTurn now : Nat) : Bool := decide (foretoldTurn < now)

theorem not_same_turn (t : Nat) : castForetoldOK t t = false := by simp [castForetoldOK]
theorem next_turn_ok (t : Nat) : castForetoldOK t (t+1) = true := by simp [castForetoldOK]
theorem not_opp_turn (p : Bool) : foretellOK false p = false := rfl

/-- once-per-turn gate shared by boast and forecast: `used` = activations this turn -/
def oncePerTurn (cond : Bool) (used : Nat) : Bool := cond && used == 0
theorem boast_needs_attack (u : Nat) : oncePerTurn false u = false := rfl
theorem second_blocked (c : Bool) (u : Nat) (h : 0 < u) : oncePerTurn c u = false := by
  simp [oncePerTurn]; omega
end CR.Fore
