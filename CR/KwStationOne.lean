import CR.KwStationLoop
/-!
# 702.184a station on the loop, completed (R31, GAPS 338 (1))

R31 hub (GameActivate): `Ab.one` makes a crew-type cost tap exactly ONE other untapped creature
(the loop's activation refuses any other number), and every activation with a crew-type cost records
the creatures it tapped (`crewRec`, Game.crewd: source id -> tapped list, newest first). The station
effect then reads the tapped creature from the game as it resolves (`stationR`) instead of taking
it as a parameter (CR/KwStationLoop.stationE).
* stationAb1: the station ability (crew-type threshold 0, exactly one creature, sorcery timing)
* one_refused: an activation tapping 0 or 2+ creatures changes nothing
* crewRec_rec / crewRec_plain: the record names exactly the tapped list; no crew cost, no record
* stationR_run: 702.184a the charge counters are the recorded creature's power (608.2h: as it resolves)
* stationR_none: no recorded single creature: nothing
-/
namespace CR.KwStationOne
open CR CR.Gm CR.GameValid CR.KwStationLoop

def stationAb1 (m : Cost) : Ab := { stationAb m with one := true }

/-- THEOREM (702.184a "another untapped creature"): tapping any number but one is refused -/
theorem one_refused (abil md) (c : CS) (pl src k : Nat) (cs : List Nat) (o : GO) (m : Cost)
    (hf : findBf c.ps.s.g src = some o) (hc : o.p.ctrl = pl) (ha : (abil o)[k]? = some (stationAb1 m))
    (hl : cs.length ≠ 1) (hh : c.ps.holder = pl) : activate abil md c pl src k cs = c := by
  unfold activate actBf
  rw [if_neg (by simp [hh])]
  rw [hf]; dsimp only; rw [if_neg (show ¬ (o.p.ctrl ≠ pl) from fun h => h hc)]; rw [ha]; dsimp only
  split
  · rfl
  · have : (stationAb1 m).one = true := rfl
    rw [if_pos (by simp [this, hl])]

/-- the record of the crew-type cost -/
theorem crewRec_rec (g : Game) (src : Nat) (a : Ab) (cs : List Nat) (h : a.crew.isSome = true) :
    ((crewRec g src a cs).crewd.lookup src) = some cs := by
  simp [crewRec, h, List.lookup]

theorem crewRec_plain (g : Game) (src : Nat) (a : Ab) (cs : List Nat) (h : a.crew = none) :
    (crewRec g src a cs).crewd = g.crewd := by
  simp [crewRec, h]

/-- the creature tapped for src's latest station activation -/
def tappedFor (g : Game) (src : Nat) : Option Nat :=
  match g.crewd.lookup src with
  | some [t] => some t
  | _ => none

/-- 702.184a: put charge counters (kind ck) equal to the tapped creature's power on src -/
def stationR (src ck : Nat) : EffI :=
  .look (fun g => match tappedFor g src with | some t => powOf g t | none => 0) (fun n => .prims src [.ctr src ck n])

/-- THEOREM (702.184a, 608.2h): the counters are the recorded creature's power as it resolves -/
theorem stationR_run (src ck t : Nat) (g : Game) (h : tappedFor g src = some t) :
    (stationR src ck).run g = prim src g (.ctr src ck (powOf g t)) := by
  simp [stationR, EffI.run, runPrims, h]

/-- no single recorded creature: no counters -/
theorem stationR_none (src ck : Nat) (g : Game) (h : tappedFor g src = none) : (stationR src ck).run g = g := by
  simp [stationR, EffI.run, runPrims, h, prim]

end CR.KwStationOne
