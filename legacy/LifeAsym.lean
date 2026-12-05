/-! Can't gain vs can't lose life (HOLES #30). 119.7: a player who can't gain life can't
have a life gain replaced either ("would gain life" replacements don't apply).
119.8: a player who can't lose life — the rule is silent on replacing life loss.
Proved: the literal rules treat the mirror situations differently (a "would lose
life, instead X" replacement still applies under can't-lose; its mirror does not under
can't-gain). Perfected (symmetric): an event that can't happen can't be replaced. -/

/-- does a replacement of the event apply? `cant` = player can't do the event -/
def replGain (cant : Bool) : Bool := !cant   -- 119.7 explicit
def replLose (_cant : Bool) : Bool := true    -- 119.8 silent -> applies

def replP (cant : Bool) : Bool := !cant

theorem asymmetric : replGain true ≠ replLose true := by decide
theorem perfected_gain (c : Bool) : replP c = replGain c := rfl
theorem perfected_lose_differs : replP true ≠ replLose true := by decide
