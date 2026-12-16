import CR.KwAltLoop
import CR.GameValidAllP5
/-!
# The alternative cost paid, read at resolution; game-state gates on alternative costs (R30, GAPS 336 (1)/(2))

R30 hub: the loop's castC records the chosen alternative cost in the game (`Game.altp`: spell id,
index; `altMark` inside `fdIn`, only when the cast goes through), and refuses an alternative cost
whose card-data condition (`Rules.altOK g pl nm j`) does not hold now (`altGate`, 601.2b).
`Game.tst` marks where the current turn's events begin in the log (set by the cleanup step, 514.2).
* paid_mark / paid_none / paid_other: the record holds exactly the chosen index for the new id
* castC_alt_gate: an alternative cost whose condition fails makes the cast do nothing (601.2b)
* altIf: an effect that reads "if its [alt] cost was paid" at resolution (608.2c, 702.148b cleave
  "remove the bracketed text", 702.137 spectacle riders, 702.185 warp "if its warp cost was paid");
  altIf_paid / altIf_unpaid
* thisTurn / lostThisTurn: the turn's part of the log; spectacleOK: the 702.137a gate as card data
  (an opponent of the caster lost life this turn); spectacle_iff; tst_cleanup: cleanup starts a
  new turn's log
-/
namespace CR.KwAltPaid
open CR CR.Gm CR.GameValid CR.GameValidAll

/-- the alternative cost recorded for spell id (none = its mana cost or no record) -/
def altPaid (g : Game) (id : Nat) : Option Nat := g.altp.lookup id

/-- THEOREM (601.2b): the mark records the chosen index for the id the spell is about to get -/
theorem paid_mark (g : Game) (j : Nat) : altPaid (altMark (some j) g) g.fresh = some j := by
  simp [altPaid, altMark, List.lookup]

theorem paid_none (g : Game) : altMark none g = g := rfl

/-- earlier records stay -/
theorem paid_other (g : Game) (j id : Nat) (h : id ≠ g.fresh) : altPaid (altMark (some j) g) id = altPaid g id := by
  simp only [altPaid, altMark, List.lookup]
  have : (id == g.fresh) = false := by simp [h]
  rw [this]

/-- A slot configured on the selected face keeps its condition.
The inherited Mayhem price occupies a later slot. -/
theorem printed_alt_gate (R : Rules) (g : Game) (pl j : Nat) (o : GO)
    (configured : j < (R.alts o.p.name).length) :
    altGate (ckR R o) g pl o.p.name (some j) = altGate R g pl o.p.name (some j) := by
  have separate : j ≠ (R.alts o.p.name).length + (ckCosts o .alt).length := by omega
  simp [altGate, ckR, separate]

/-- THEOREM (601.2b, 702.137a): an alternative cost whose condition fails now: the cast does nothing -/
theorem castC_alt_gate (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hc : altGate (ckR R o) s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) o.p.name alt = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s := by
  simp only [fcstep, hd, Bool.false_eq_true, ite_false, gyP_of_found R _ _ _ o hf, hf, hc, Bool.and_false, Bool.false_and]

/-- "if its alternative cost j was paid, e1; otherwise e0" read as the spell id resolves -/
def altIf (id j : Nat) (e1 e0 : EffI) : EffI :=
  .look (fun g => if altPaid g id = some j then 1 else 0) (fun n => if n = 1 then e1 else e0)

theorem altIf_paid (id j : Nat) (e1 e0 : EffI) (g : Game) (h : altPaid g id = some j) :
    (altIf id j e1 e0).run g = e1.run g := by
  simp [altIf, EffI.run, h]

theorem altIf_unpaid (id j : Nat) (e1 e0 : EffI) (g : Game) (h : altPaid g id ≠ some j) :
    (altIf id j e1 e0).run g = e0.run g := by
  simp [altIf, EffI.run, h]

/-- the current turn's part of the event log -/
def thisTurn (g : Game) : List Event := g.evs.drop g.tst

/-- THEOREM (514.2, R30): the cleanup step starts a new turn's log: nothing before it counts as this turn -/
theorem tst_cleanup (g : Game) : thisTurn (cleanupG g) = [] := by
  simp [thisTurn, cleanupG]

/-- 702.137a spectacle as card data for Rules.altOK: the alternative cost j of a card with
spectacle is offered when an opponent of the caster lost life this turn -/
def spectacleOK (isSpec : Nat → Nat → Bool) (g : Game) (pl nm j : Nat) : Bool :=
  !isSpec nm j || KwAltLoop.lostLifeThisTurn g.evs g.tst pl

theorem spectacle_iff (isSpec : Nat → Nat → Bool) (g : Game) (pl nm j : Nat) (hs : isSpec nm j = true) :
    spectacleOK isSpec g pl nm j = true ↔ ∃ p d, Event.lifeChg p d ∈ thisTurn g ∧ p ≠ pl ∧ d < 0 := by
  simp only [spectacleOK, hs, Bool.not_true, Bool.false_or]
  exact KwAltLoop.lost_iff g.evs g.tst pl

/-- other alternative costs are not gated -/
theorem spectacle_other (isSpec : Nat → Nat → Bool) (g : Game) (pl nm j : Nat) (hs : isSpec nm j = false) :
    spectacleOK isSpec g pl nm j = true := by
  simp [spectacleOK, hs]

end CR.KwAltPaid
