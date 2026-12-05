/-!
# 702.127 aftermath (split cards, 709)
* the aftermath half can be cast ONLY from a graveyard
* cast from a graveyard: whenever it would leave the stack (resolve, countered, fizzle) it's exiled
-/
namespace CR.Aft

inductive Z where | hand | gy | exile | stack | lib
deriving DecidableEq

def castOK (aftermathHalf : Bool) (from_ : Z) : Bool := !aftermathHalf || from_ == .gy

def leaveStack (castFrom : Z) (dest : Z) : Z := if castFrom == .gy then .exile else dest

theorem not_from_hand : castOK true .hand = false := rfl
theorem from_gy : castOK true .gy = true := rfl
theorem other_half_free (z : Z) : castOK false z = true := rfl
/-- any destination (graveyard on resolve/counter, library, hand) becomes exile -/
theorem always_exiled (d : Z) : leaveStack .gy d = .exile := rfl
theorem hand_cast_normal (d : Z) : leaveStack .hand d = d := rfl
end CR.Aft
