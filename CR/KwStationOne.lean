import CR.KwStationLoop
import CR.CovSweep_Lki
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
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.KwStationLoop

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

/-- 608.2h: after the tapped creature leaves, its last battlefield
power is the value to use for station. -/
def stationPower (g : Game) (creature : Nat) : Nat :=
  match findBf g creature with
  | some o => o.p.power
  | none => ((CovSweep_Lki.lkiOf g creature).map (·.power)).getD 0

/-- Resolution may use the tapped creature recorded on this stack
entry, even if another activation has since used the same permanent. -/
def stationForEntry (s : WG) (entry : Nat × Nat) (charge : Nat)
    (value : Game → Nat → Nat := stationPower) : EffI :=
  match recordedCrewReferences s entry with
  | some [creature] => stationBy value entry.1 creature charge
  | _ => .prims entry.1 []

theorem station_entry_uses_recorded_creature (s : WG) (entry : Nat × Nat)
    (charge creature : Nat) (recorded : recordedCrewReferences s entry = some [creature]) :
    (stationForEntry s entry charge).run s.g =
      prim entry.1 s.g (.ctr entry.1 charge (stationPower s.g creature)) := by
  simp [stationForEntry, recorded, station_by_run]

theorem station_reads_departed_creature_power (g : Game) (creature : Nat) (o : GO)
    (found : findBf g creature = some o)
    (gone : findBf (moveBf g creature .graveyard) creature = none) :
    stationPower (moveBf g creature .graveyard) creature = o.p.power := by
  simp [stationPower, gone, CovSweep_Lki.moveBf_lki g creature .graveyard o found, lastKnownPerm]

/-- 702.184a: put charge counters (kind ck) equal to the tapped creature's power on src -/
def stationR (src ck : Nat) : EffI :=
  .look (fun g => match tappedFor g src with | some t => stationPower g t | none => 0) (fun n => .prims src [.ctr src ck n])

/-- THEOREM (702.184a, 608.2h): the counters are the recorded creature's power as it resolves -/
theorem stationR_run (src ck t : Nat) (g : Game) (h : tappedFor g src = some t) :
    (stationR src ck).run g = prim src g (.ctr src ck (stationPower g t)) := by
  simp [stationR, EffI.run, runPrims, h]

/-- no single recorded creature: no counters -/
theorem stationR_none (src ck : Nat) (g : Game) (h : tappedFor g src = none) : (stationR src ck).run g = g := by
  simp [stationR, EffI.run, runPrims, h, prim]

/-- 722.2a: an ability in a station band exists while the permanent
has at least that many charge counters. An ordinary printed slot
has no counter requirement. -/
def stationSlotOn (charge : Nat) (o : GO) : Option Nat → Bool
  | none => true
  | some threshold => onBf o && decide (threshold ≤ o.p.ctrs.count charge)

/-- Thresholds are keyed by printed ability slots. Suppressing a
trigger preserves its index for the normal target and effect tables. -/
def withStationThresholds (R : Rules) (charge : Nat)
    (triggered activated mana : Nat → Nat → Option Nat) : Rules :=
  { R with
    abil := fun o => (R.abil o).zipIdx.map fun (pattern, slot) =>
      if stationSlotOn charge o (triggered o.p.name slot) then pattern else fun _ _ => false
    actWhen := fun o slot pos g =>
      R.actWhen o slot pos g && stationSlotOn charge o (activated (l1 g o.p).name slot)
    manaAllowed := fun g o slot =>
      R.manaAllowed g o slot && stationSlotOn charge o (mana (l1 g o.p).name slot) }

theorem station_threshold_gates_activation (R : Rules) (charge : Nat)
    (triggered activated mana : Nat → Nat → Option Nat) (g : Game) (o : GO)
    (slot threshold : Nat) (pos : TurnPos)
    (registered : activated (l1 g o.p).name slot = some threshold) :
    (withStationThresholds R charge triggered activated mana).actWhen o slot pos g =
      (R.actWhen o slot pos g && onBf o && decide (threshold ≤ o.p.ctrs.count charge)) := by
  simp [withStationThresholds, stationSlotOn, registered, Bool.and_assoc]

theorem station_unmarked_activation (R : Rules) (charge : Nat)
    (triggered activated mana : Nat → Nat → Option Nat) (g : Game) (o : GO)
    (slot : Nat) (pos : TurnPos) (ordinary : activated (l1 g o.p).name slot = none) :
    (withStationThresholds R charge triggered activated mana).actWhen o slot pos g =
      R.actWhen o slot pos g := by
  simp [withStationThresholds, stationSlotOn, ordinary]

theorem station_threshold_keeps_trigger_slots (R : Rules) (charge : Nat)
    (triggered activated mana : Nat → Nat → Option Nat) (o : GO) :
    ((withStationThresholds R charge triggered activated mana).abil o).length = (R.abil o).length := by
  simp [withStationThresholds]

private def stationThresholdCard (counters : List Nat) : SB.Perm :=
  { id := 1, ctrl := 0, name := 1, tough := 0, damage := 0, dt := false,
    legend := false, creatureOrBattle := false, ctrs := counters }

private def stationThresholdGame (counters : List Nat) : CS :=
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let g : Game :=
    { objs := [{ zone := .battlefield, p := stationThresholdCard counters }]
      pls := [player], fresh := 2 }
  { ps := { s := { g }, active := 0, holder := 0, passes := 0 }, pools := [{}] }

private def stationThresholdRules : Rules :=
  withStationThresholds
    { table := ⟨1, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 []
      cost := fun _ => ⟨{}, 0, 0, {}⟩, sorc := fun _ => false, ab := fun _ => [], main := true
      mab := fun _ => [{ tapC := false, out := { u := 1 } }] }
    8 (fun _ _ => none) (fun _ _ => none) (fun name slot =>
      if name == 1 && slot == 0 then some 2 else none)

theorem station_mana_at_charge_threshold :
    ((Move.mana 0 1 0 false).apply stationThresholdRules (stationThresholdGame [8, 9])).pools = [{}] ∧
      ((Move.mana 0 1 0 false).apply stationThresholdRules (stationThresholdGame [8, 8])).pools = [{ u := 1 }] := by
  have source (counters : List Nat) :
      findBf (stationThresholdGame counters).ps.s.g 1 =
        some { zone := .battlefield, p := stationThresholdCard counters } := rfl
  have abilities (counters : List Nat) :
      abNow stationThresholdRules.mab (stationThresholdGame counters).ps.s.g
        (stationThresholdCard counters) = stationThresholdRules.mab 1 := by
    apply abNow_l1
    all_goals first | rfl | simp [rowsT, stationTypeRows, stationForms, stationThresholdGame]
  simp only [Move.apply, activateMana, source, abilities]
  decide

end CR.KwStationOne
