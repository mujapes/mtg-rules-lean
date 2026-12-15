import CR.GameValidAllP2
import CR.ExtStore

namespace CR.CombatDuration
open CR CR.Gm CR.GameValid CR.GameValidAll

/-- A layer effect ending with the combat is live from the time it
resolves through the end of combat step. -/
def layerUntilEndOfCombat (rank : Int) (target : Nat) (mode value : Int) : EffI :=
  let row (g : Game) : List Int := [target, rank, mode, value, g.fresh, untilEndOfCombat]
  .book (fun g => { Ext.put g lsTag (row g) with fresh := g.fresh + 1 })
    (fun g => ⟨rfl, Nat.le_succ g.fresh, rfl, rfl, rfl⟩)

theorem holds_on_entering_end_step (l : List TurnPos) (n : Nat) (p : TurnPos) (fs : FS)
    (step : p.step = .endCombat) :
    (withXqT l n p fs).g.ext lsTag = fs.ps.s.g.ext lsTag := by
  simp [withXqT, step, lsTag, detainTag, discardReceiptTag, turnResolutionStartTag, PlayerControl.tag]

theorem expires_on_leaving_end_step (l : List TurnPos) (n : Nat) (p : TurnPos) (fs : FS)
    (last : fs.pos.step = .endCombat) (next : p.step ≠ .endCombat) :
    (withXqT l n p fs).g.ext lsTag = (fs.ps.s.g.ext lsTag).filter (fun row => !expiresAtCombatEnd row) := by
  simp [withXqT, last, next, lsTag, detainTag, discardReceiptTag, turnResolutionStartTag, PlayerControl.tag]

end CR.CombatDuration
