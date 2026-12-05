import CR.Priority
import CR.SplitSecond
/-!
# 702.61 in the priority window: player actions are filtered while a split-second spell is on
the stack. `isSS x` = stack object x is a split-second spell, `kind x` = how x gets on the stack.
Triggered abilities are not player actions: they're put on the stack by the window (603.3), not here.
-/
namespace CR
variable {α : Type}

def actF (isSS : α → Bool) (kind : α → SS.Act) (w : Win α) (x : α) : Win α :=
  if SS.allowed (w.stack.any isSS) (kind x) then act w x else w

/-- no split second on the stack: the old rule -/
theorem actF_free (isSS : α → Bool) (kind : α → SS.Act) (w : Win α) (x : α) (h : w.stack.any isSS = false) :
    actF isSS kind w x = act w x := by
  simp [actF, h, SS.free]

/-- split second on the stack: casting does nothing at all -/
theorem actF_blocks_cast (isSS : α → Bool) (kind : α → SS.Act) (w : Win α) (x : α)
    (h : w.stack.any isSS = true) (hk : kind x = .cast) : actF isSS kind w x = w := by
  simp [actF, h, hk, SS.allowed]

/-- the split-second spell can't be removed from under itself by a player action: the stack only grows -/
theorem actF_keeps_stack (isSS : α → Bool) (kind : α → SS.Act) (w : Win α) (x : α) (y : α) (hy : y ∈ w.stack) :
    y ∈ (actF isSS kind w x).stack := by
  unfold actF; split
  · simp [act, hy]
  · exact hy
end CR
