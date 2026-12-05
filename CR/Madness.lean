/-!
# 702.35 madness / 702.94 miracle: cast at a moment, for an alternative cost, from where it is
* madness: if discarded, it's exiled instead (replacement); a trigger lets you cast it for the
  madness cost; if you don't, it goes to the graveyard (702.35a)
* miracle: if it's the FIRST card you drew this turn, you may reveal it; a trigger lets you cast
  it for the miracle cost (702.94a); not first => nothing
-/
namespace CR.Mad

inductive Z where | gy | exile | stack | hand
deriving DecidableEq

/-- madness: where the card ends (cast? true => stack) -/
def madness (hasMadness cast : Bool) : Z :=
  if hasMadness then (if cast then .stack else .gy) else .gy

theorem madness_never_stuck (m c : Bool) : madness m c ≠ .exile := by
  unfold madness; split <;> (try split) <;> simp

theorem no_cast_gy (m : Bool) : madness m false = .gy := by cases m <;> rfl

/-- miracle eligibility: draws this turn before it -/
def miracleOK (drawnBefore : Nat) (revealed : Bool) : Bool := drawnBefore == 0 && revealed

theorem second_draw_no (r : Bool) (k : Nat) : miracleOK (k+1) r = false := by simp [miracleOK]
theorem first_draw_ok : miracleOK 0 true = true := rfl
end CR.Mad
