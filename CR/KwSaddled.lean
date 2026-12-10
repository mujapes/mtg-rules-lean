import CR.KwAddLoop
import CR.DamageGame
/-!
# 702.171b saddled and 720.3b/702.169 solved as designations on the loop (R30, GAPS 337 (1), (6))

`SB.Desig` already has `saddled` and `solved`; the loop's `EffI.desig t d true` gives them. R30 hub:
the cleanup step (`clearGO`, 514.2) removes `saddled` from every permanent (702.171b "stays saddled
until the end of the turn or it leaves the battlefield"); leaving the battlefield clears every
designation (new object, `SB.Perm.reborn`, 400.7). `solved` is kept by cleanup (720.3b: a Case stays
solved).
* saddleE: the saddle ability's effect (EffI.desig t .saddled true)
* saddled_cleanup: after cleanup no permanent is saddled (702.171b)
* saddled_leaves: a new object (zone change) has no designation
* solved_cleanup: cleanup keeps solved
-/
namespace CR.KwSaddled
open CR CR.Gm CR.GameValid

def hasD (d : SB.Desig) (p : SB.Perm) : Bool := p.des.contains d

/-- 702.171a: "it becomes saddled until end of turn" -/
def saddleE (t : Nat) : EffI := .desig t .saddled true

/-- THEOREM (702.171b, 514.2): after cleanup no permanent is saddled -/
theorem saddled_cleanup (o : GO) (h : onBf o = true) : hasD .saddled (clearGO o).p = false := by
  simp [clearGO, h, hasD, SB.Perm.clrF, List.contains_eq_any_beq, List.any_filter]

/-- THEOREM (720.3b): cleanup does not end "solved" -/
theorem solved_cleanup (o : GO) (h : onBf o = true) : hasD .solved (clearGO o).p = hasD .solved o.p := by
  simp [clearGO, h, hasD, SB.Perm.clrF, List.contains_eq_any_beq, List.any_filter]

/-- THEOREM (702.171b, 400.7): a permanent that leaves the battlefield is a new object with no designation -/
theorem saddled_leaves (p : SB.Perm) (d : SB.Desig) : hasD d p.reborn = false := by
  simp [hasD, SB.Perm.reborn, SB.Perm.clrF, SB.Perm.setF, SB.Perm.printed]

end CR.KwSaddled
