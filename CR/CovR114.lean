import CR.CovR95b
import CR.KwFirebendLoop
import CR.CovR94
/-!
# R114: rows whose mechanism R112 called absent but the machine has (no hub edit)

Verified by grep against the machine (GAPS 374/375 corrected in R114): the loop empties the pools
with `emptyPoolsK` (500.4), keeps day/night in `FC.dn` through `dnTurn` (732.1/732.2), and gates
attack declarations by the requirements maximum (`DeclGate.gate`, `DeclGate.GoadRequirement.goadReqsG`, 508.1d).
-/
namespace CR.CovR114
open CR CR.Gm CR.GameValid CR.GameValidAll

/-- THEOREM (500.4): as a step or phase other than a combat step ends, the loop's step advance
empties every mana pool (fcstep: emptyPoolsK keepK; outside combat nothing is kept) -/
theorem pools_empty_after_step (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (hd : s.cc.c.ps.stepDone = true) (hh : holdC R s = false) (hc : inCombatS s.pos.step = false) :
    ∀ m ∈ (fcstep R ctr cpy dest tgt legal X a s i).cc.c.pools, m = {} := by
  have h := Gm.loop_empty s.cc.c
  simp only [fcstep, keepKOnAdvance, hd, hh, hc, Bool.false_and, if_true, Bool.false_eq_true, if_false]
  split <;> simp only [GameValidStack.prune, GameValidAll.settleC] <;> split <;> simpa [GameValidStack.TMove.apply] using h

/-- THEOREM (732.1): once the game has day or night it never returns to neither: the turn-change
check keeps a designation -/
theorem dn_never_none (g : Game) (pl n : Nat) (d : CR.DayNightPrev.DN) :
    dnTurn g pl n (some d) ≠ none := by
  unfold dnTurn; split <;> simp

end CR.CovR114
