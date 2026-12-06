/-!
# GAP 23 (110.5d vs 708.2): face-down exists on stack/exile too, but "status" is permanents-only
General rule: faceDown is an object field valid in every zone; the four statuses of 110.5
(tapped, flipped, face up/down, phased) are READ as status only on the battlefield.
A face-down spell resolving keeps the flag; otherwise leaving the battlefield or the stack
reveals it (708.9) unless the moving instruction itself says "face down" (e.g. exile face down).
-/
namespace CR.FaceDownAnyZone

inductive Zone | battlefield | stack | exile | graveyard | hand | library
  deriving DecidableEq

structure Obj where
  zone : Zone
  faceDown : Bool

/-- 708.9: face down survives only stack->battlefield, or an explicit face-down instruction -/
def move (o : Obj) (z : Zone) (instrFaceDown : Bool := false) : Obj :=
  ⟨z, instrFaceDown || (o.faceDown && o.zone == .stack && z == .battlefield)⟩

def isStatus (o : Obj) : Bool := o.zone == .battlefield

theorem spell_to_perm_keeps : (move ⟨.stack, true⟩ .battlefield).faceDown = true := rfl
theorem leaving_reveals (o : Obj) (z : Zone) (h : z ≠ .battlefield) : (move o z).faceDown = false := by
  simp [move, h]
theorem exile_face_down (o : Obj) : (move o .exile true).faceDown = true := by simp [move]
theorem stack_not_status (b : Bool) : isStatus ⟨.stack, b⟩ = false := rfl

end CR.FaceDownAnyZone
