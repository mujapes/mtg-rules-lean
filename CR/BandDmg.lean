import CR.Combat
import CR.Banding
/-!
# 702.22j: an attacker blocked by a bander — the defending player divides its damage
"as they choose among any number of creatures blocking it": no lethal-first order and, as the
division is among blockers only, nothing to the player (trample unused). HOLE: trample + banding
blocker — see HOLES-FILLED.md.
-/
namespace CR

def legalBanded (a : Attacker) (bs : List Blocker) (blocked : Bool) (x : Assign) : Bool :=
  x.toBlockers.length == bs.length &&
  (if !blocked then x.total == a.power && x.toPlayer == a.power
   else if bs.isEmpty then x.total == 0
   else x.total == a.power && x.toPlayer == 0)

/-- not blocked: banding changes nothing -/
theorem banded_unblocked (a : Attacker) (bs : List Blocker) (x : Assign) : legalBanded a bs false x = legal a bs false x := by
  simp [legalBanded, legal]

/-- every non-trample division the attacker could make, the defending player can make too -/
theorem banded_superset (a : Attacker) (bs : List Blocker) (b : Bool) (x : Assign) (ht : a.trample = false)
    (h : legal a bs b x = true) : legalBanded a bs b x = true := by
  simp only [legal, legalBanded, ht, Bool.false_and, Bool.or_false] at *
  exact h
end CR
