import CR.ReplGame
import CR.GameValidStack
import CR.GameLand
import CR.GameCastEv
import CR.DayNightPrev
import CR.Divide
import CR.Dig
import CR.GameValidAllP1
import CR.TrigMulti
import CR.EnterTF
import CR.PlayerControl
import CR.ExcessCombat
-- part 2 of CR.GameValidAll (lines 282-550 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.GameValidAll
open CR CR.Gm CR.GameValid CR.GameValidStack

/-- 505.1a (R22): every main phase after the first is postcombat: is the turn past its first main phase -/
def pastMain1 : Step → Bool
  | .untap | .upkeep | .draw | .main1 => false
  | _ => true

/-- 500.8/500.10a, 805.8: an added step or phase must be in the current turn
and belong to the active player or their shared-turn team. -/
def extraOK (g : Game) (cur q : TurnPos) : Bool :=
  q.turn == cur.turn && seatAllowed g cur.active q.active

/-- An extra step keeps the current turn's representative, even if aimed at a teammate. -/
def extraForTurn (g : Game) (n : Nat) (cur q : TurnPos) : Option TurnPos :=
  if q.active < n ∧ extraOK g cur q = true then some { q with active := cur.active } else none

theorem extraForTurn_active (g : Game) (n : Nat) (cur q step : TurnPos)
    (h : extraForTurn g n cur q = some step) : step.active = cur.active := by
  unfold extraForTurn at h
  split at h
  · cases h; rfl
  · contradiction

/-- 505.1a (R22): an added main phase after the first one is a postcombat main phase -/
def extraLabel (cur q : TurnPos) : TurnPos :=
  if q.step = .main1 && pastMain1 cur.step then { q with step := .main2 } else q

theorem extraLabel_active (cur q : TurnPos) : (extraLabel cur q).active = q.active := by
  unfold extraLabel; split <;> rfl

theorem extraLabel_turn (cur q : TurnPos) : (extraLabel cur q).turn = q.turn := by
  unfold extraLabel; split <;> rfl

/-- 500.9 (R26, GAPS 316): the added steps waiting to be taken next: the ones already queued
(Game.xq) or, when none is queued, the steps effects added after the current one (Rules.extras, in
order of creation) taken most recent first, each only if it lies in the current turn (500.10a) -/
def xqueue (R : Rules) (fs : FS) : List TurnPos :=
  (if fs.ps.s.g.xq.isEmpty then (R.extras fs.pos).reverse else fs.ps.s.g.xq).filterMap (extraForTurn fs.ps.s.g R.table.n fs.pos)

/-- the next turn position and the added steps still queued after it -/
def pnextQ (R : Rules) (attacked : Bool) (fs : FS) : TurnPos × List TurnPos :=
  if fs.pos.step = .cleanup && fs.again then (fs.pos, fs.ps.s.g.xq) else
  match xqueue R fs with
  | q :: rest => (extraLabel fs.pos q, rest)
  | [] =>
    (match (R.extra fs.pos).bind (extraForTurn fs.ps.s.g R.table.n fs.pos) with
    | some q => extraLabel fs.pos q
    | none => advanceG R.table.n fs.ps.s.g attacked fs.pos, [])

/-- the next turn position (cleanup repeats if something happened, 514.3a) -/
def pnext (R : Rules) (attacked : Bool) (fs : FS) : TurnPos := (pnextQ R attacked fs).1

/-- the window state with the added-step queue written back -/
def withXq (l : List TurnPos) (s : WG) : WG := { s with g := { s.g with xq := l } }

/-- 500.7 (R31): a new turn that is an extra turn uses it up: the entries before it (players who
left) and it are removed -/
def xtAfter (n : Nat) (p : TurnPos) (g : Game) : List Nat :=
  if p.step = .untap ∧ (xtNext n g).isSome = true then (g.xturns.dropWhile (fun pl => !xtOK n g pl)).drop 1 else g.xturns

def withXT (n : Nat) (p : TurnPos) (s : WG) : WG := { s with g := { s.g with xturns := xtAfter n p s.g } }

-- R12 (310.11): the battles attacked stay recorded during the combat steps only
def atkKeep (p : TurnPos) (g : Game) : List BattleAttack :=
  if p.step = .attackers ∨ p.step = .blockers ∨ p.step = .damage ∨ p.step = .endCombat then g.atkB else []
/-- The deadline is shared with a player's teammates. The normal
turn boundary can cross seats whose players have left the game. -/
def nextTurnDeadline (g : Game) (active : Nat) (missed : List Nat) (player : Nat) : Bool :=
  active == player || (teamTurns g && teamOf g active == teamOf g player) || missed.contains player

/-- A detain effect expires when its controller's next turn begins,
including when the new turn's untap step is skipped. -/
def endDetains (g : Game) (active : Nat) (missed : List Nat := []) : List (List Int) :=
  (g.ext detainTag).filter fun
    | [_, player] => player < 0 || !nextTurnDeadline g active missed player.toNat
    | _ => true

def normalTurnTransition (g : Game) (n : Nat) (previous next : TurnPos) : Bool :=
  next.turn != previous.turn && previous.step == .cleanup && next.step == .untap &&
    (xtNext n g).isNone && g.xq.isEmpty && next.active == nextSeat n g previous.active

def normalTurnBoundary (g : Game) (n : Nat) (previous next : TurnPos) : Bool :=
  normalTurnTransition g n previous next && !teamTurns g

/-- Normal turn order crosses the departures between its old and new
active seats. In shared turns, only an entire departed team misses its
turn. Expire its deadlines together when its first seat is crossed. -/
def crossedDepartures (g : Game) (n : Nat) (previous next : TurnPos) : List Nat :=
  if normalTurnTransition g n previous next then
    let missed := missedTurnSeats g n previous.active next.active
    if teamTurns g then
      let liveTeams := (List.range n).filterMap fun seat =>
        if (g.pls[seat]?).any (fun p => !p.lost) then some (teamOf g seat) else none
      let teams := (missed.map (teamOf g)).filter fun team =>
        team != teamOf g previous.active && !liveTeams.contains team
      (List.range n).filter fun seat => teams.contains (teamOf g seat)
    else missed
  else []

/-- A layer-store deadline for effects that last until the combat ends. -/
def untilEndOfCombat : Int := -3

def expiresAtCombatEnd (row : List Int) : Bool := row[5]? == some untilEndOfCombat

def turnResolutionStartTag : Nat := 163

@[simp] def lastTurnHistoryTag : Nat := 223

private def completedTurnSlice (events : List Event) (player : Nat) : List Int → Option (List Event)
  | [.ofNat seat, .ofNat start, .ofNat finish] =>
    if seat == player then some ((events.drop start).take (finish - start)) else none
  | _ => none

private theorem completedTurnSlice_no_match (events : List Event) (player : Nat) (row : List Int)
    (other : row.head? ≠ some (Int.ofNat player)) : completedTurnSlice events player row = none := by
  unfold completedTurnSlice
  split
  · rename_i _ seat start finish
    have different : seat ≠ player := by
      intro same
      subst seat
      exact other rfl
    simp [different]
  · rfl

/-- Recorded event interval for a completed turn. An eliminated
player's interval is removed when their next turn slot is reached. -/
def lastCompletedTurn (g : Game) (player : Nat) : List Event :=
  ((g.ext lastTurnHistoryTag).findSome? (completedTurnSlice g.evs player)).getD []

def lastTurnCasts (g : Game) (player : Nat) : List Nat :=
  (lastCompletedTurn g player).filterMap fun
    | .cast id _ caster => if caster == player then some id else none
    | _ => none

def turnEventStart (g : Game) : Nat :=
  match g.ext turnResolutionStartTag with
  | [[offset]] => offset.toNat
  | _ => 0

def turnBegan (g : Game) (active : Nat) : Bool :=
  (g.evs.drop (turnEventStart g)).any fun
    | .begin _ player => player == active
    | _ => false

/-- Seats whose completed-turn history expires at this boundary. -/
def turnHistoryExpirations (g : Game) (n active : Nat) (missed : List Nat) : List Nat :=
  missed ++
    (if teamTurns g then (List.range n).filter (fun seat =>
      teamOf g seat == teamOf g active && (g.pls[seat]?).any (·.lost)) else [])

private def closedTurnHistory (g : Game) (n : Nat) (previous next : TurnPos)
    (missed : List Nat) : List (List Int) :=
  let start := turnEventStart g
  let finish := g.evs.length
  let completing := if turnBegan g previous.active then
    (List.range n).filter (seatAllowed g previous.active) else []
  let expired := turnHistoryExpirations g n next.active missed
  let fresh := (completing.filter (fun seat => !expired.contains seat)).map fun seat =>
    [Int.ofNat seat, Int.ofNat start, Int.ofNat finish]
  let replaced := (completing ++ expired).map Int.ofNat
  fresh ++ (g.ext lastTurnHistoryTag).filter fun row =>
    !row.head?.any replaced.contains

/-- 805.8: a skip addressed to a live teammate affects the shared step. -/
def skipTeammates (g : Game) (active : Nat) : List Nat :=
  if teamTurns g then
    (mates g active).filter (fun seat => seat != active && (g.pls[seat]?).any (fun pl => !pl.lost))
  else []

/-- Resolve a shared turn or phase skip before any narrower skip.
Seats with competing replacements of the same scope use seat order. -/
def skipReplacement (g : Game) (p : TurnPos) : Option Nat :=
  if teamTurns g then
    let seats := p.active :: skipTeammates g p.active
    let turn := seats.find? (fun seat => ReplGame.turnMarked g seat || ReplGame.turnSkip g seat p.step)
    let phase := seats.find? (fun seat => ReplGame.phaseMarked g seat p.step || ReplGame.phaseSkip g seat p.step)
    turn.orElse (fun _ => phase.orElse (fun _ => seats.find? (fun seat => ReplGame.skipNow g seat p.step)))
  else if ReplGame.skipNow g p.active p.step then some p.active else none

def skipWriteSeat (g : Game) (p : TurnPos) : Nat :=
  (skipReplacement g p).getD p.active

/-- Only a whole-turn replacement postpones a turn-control grant.
Skipping the untap step or beginning phase still starts the turn. -/
def postponedControl (g : Game) (p : TurnPos) : Bool :=
  ReplGame.turnSkip g (skipWriteSeat g p) p.step

/-- Write the step queues and active seat back. The new turn resets land
plays even when its untap step is skipped (305.2, 805.4c). -/
def withXqT (l : List TurnPos) (n : Nat) (p : TurnPos) (fs : FS) : WG :=
  let s := fs.ps.s
  let newTurn := p.turn != fs.pos.turn
  let endsCombat := fs.pos.step == .endCombat && p.step != .endCombat
  let normalTurn := normalTurnBoundary s.g n fs.pos p
  let missed := crossedDepartures s.g n fs.pos p
  let g := { s.g with
    xq := l
    xturns := if newTurn then xtAfter n p s.g else s.g.xturns
    apl := p.active
    ext := fun tag =>
      if tag == detainTag && newTurn then endDetains s.g p.active missed
      else if tag == discardReceiptTag && newTurn then []
      else if tag == turnResolutionStartTag && newTurn then [[(s.g.evs.length : Int)]]
      else if tag == lastTurnHistoryTag && newTurn then closedTurnHistory s.g n fs.pos p missed
      else if tag == PlayerControl.tag && newTurn then
        if postponedControl s.g p then PlayerControl.waitControl s.g else PlayerControl.advanceControl s.g p.active
      else if tag == lsTag && endsCombat then (s.g.ext tag).filter (fun row => !expiresAtCombatEnd row)
      else if tag == combatRangeTag && newTurn then turnCombatRangeRows s.g
      else if tag == phaseMissedTurnTag && normalTurn then phaseMissedTurnRows s.g n fs.pos.active p.active
      else s.g.ext tag
    atkB := atkKeep p s.g
    goad := if newTurn then s.g.goad.filter (fun e => !nextTurnDeadline s.g p.active missed e.2.1) else s.g.goad
    tlands := if newTurn then 0 else s.g.tlands
    landSeats := if newTurn then [] else s.g.landSeats }
  { s with g := g }

private theorem findCompletedTurn (events : List Event) (player start finish : Nat)
    (seats : List Nat) (member : player ∈ seats) :
    (seats.map fun seat => [Int.ofNat seat, Int.ofNat start, Int.ofNat finish]).findSome?
      (completedTurnSlice events player) = some ((events.drop start).take (finish - start)) := by
  induction seats with
  | nil => contradiction
  | cons seat rest ih =>
    by_cases same : seat = player
    · subst seat
      simp [completedTurnSlice]
    · have inRest : player ∈ rest := (List.mem_cons.mp member).resolve_left (Ne.symm same)
      simpa [List.map_cons, List.findSome?_cons, completedTurnSlice, same] using ih inRest

/-- A completed turn records its event interval for the seats that
shared the turn and whose history is still available. -/
theorem lastCompletedTurn_records (queue : List TurnPos) (n player : Nat) (next : TurnPos) (fs : FS)
    (newTurn : next.turn ≠ fs.pos.turn) (played : turnBegan fs.ps.s.g fs.pos.active = true)
    (seated : player < n) (allowed : seatAllowed fs.ps.s.g fs.pos.active player = true)
    (available : player ∉ turnHistoryExpirations fs.ps.s.g n next.active
      (crossedDepartures fs.ps.s.g n fs.pos next)) :
    lastCompletedTurn (withXqT queue n next fs).g player =
      fs.ps.s.g.evs.drop (turnEventStart fs.ps.s.g) := by
  let g := fs.ps.s.g
  let expired := turnHistoryExpirations g n next.active (crossedDepartures g n fs.pos next)
  let seats := ((List.range n).filter (seatAllowed g fs.pos.active)).filter (fun seat => !expired.contains seat)
  have member : player ∈ seats := by
    simp [seats, seated, allowed, available, expired, g]
  have found := findCompletedTurn g.evs player (turnEventStart g) g.evs.length seats member
  have rows : (withXqT queue n next fs).g.ext lastTurnHistoryTag =
      closedTurnHistory g n fs.pos next (crossedDepartures g n fs.pos next) := by
    simp [withXqT, newTurn, detainTag, discardReceiptTag, turnResolutionStartTag, g]
  unfold lastCompletedTurn
  rw [rows]
  unfold closedTurnHistory
  have begun : turnBegan g fs.pos.active = true := played
  simp only [begun, ite_true, List.findSome?_append]
  change ((seats.map fun seat =>
      [Int.ofNat seat, Int.ofNat (turnEventStart g), Int.ofNat g.evs.length]).findSome?
      (completedTurnSlice g.evs player) |>.or _).getD [] = _
  rw [show g.evs.length - turnEventStart g = (g.evs.drop (turnEventStart g)).length by simp] at found
  simp only [List.take_length] at found
  rw [found]
  rfl

theorem lastCompletedTurn_sameTurn (queue : List TurnPos) (n player : Nat)
    (next : TurnPos) (fs : FS) (sameTurn : next.turn = fs.pos.turn) :
    lastCompletedTurn (withXqT queue n next fs).g player = lastCompletedTurn fs.ps.s.g player := by
  simp [lastCompletedTurn, withXqT, sameTurn, lsTag]

private theorem lastCompletedTurn_expire_for (queue : List TurnPos) (n player : Nat)
    (next : TurnPos) (fs : FS) (newTurn : next.turn ≠ fs.pos.turn)
    (missed : player ∈ turnHistoryExpirations fs.ps.s.g n next.active
      (crossedDepartures fs.ps.s.g n fs.pos next)) :
    lastCompletedTurn (withXqT queue n next fs).g player = [] := by
  let g := fs.ps.s.g
  let crossed := crossedDepartures g n fs.pos next
  let expired := turnHistoryExpirations g n next.active crossed
  have inExpired : player ∈ expired := missed
  have absent : ∀ row ∈ closedTurnHistory g n fs.pos next crossed,
      row.head? ≠ some (Int.ofNat player) := by
    intro row member exactRow
    unfold closedTurnHistory at member
    rcases List.mem_append.mp member with h | h
    · obtain ⟨seat, hseat, rfl⟩ := List.mem_map.mp h
      have same : seat = player := Int.ofNat.inj (Option.some.inj exactRow)
      subst seat
      have kept := (List.mem_filter.mp hseat).2
      simp only [Bool.not_eq_true'] at kept
      exact (Bool.eq_false_iff.mp kept) (List.contains_iff_mem.mpr inExpired)
    · have kept := (List.mem_filter.mp h).2
      simp only [exactRow, Option.any_some, Bool.not_eq_true'] at kept
      apply (Bool.eq_false_iff.mp kept) ∘ List.contains_iff_mem.mpr
      exact List.mem_map_of_mem (List.mem_append_right _ inExpired)
  have empty : (closedTurnHistory g n fs.pos next crossed).findSome?
      (completedTurnSlice (withXqT queue n next fs).g.evs player) = none :=
    List.findSome?_eq_none_iff.mpr fun row h => completedTurnSlice_no_match _ _ _ (absent row h)
  have rows : (withXqT queue n next fs).g.ext lastTurnHistoryTag =
      closedTurnHistory g n fs.pos next crossed := by
    simp [withXqT, newTurn, lastTurnHistoryTag, detainTag, discardReceiptTag, turnResolutionStartTag, g, crossed]
  rw [lastCompletedTurn, rows, empty]
  rfl

/-- 800.4i: the completed turn query stops finding a departed
player's actions when normal turn order reaches their missed turn. -/
theorem lastCompletedTurn_expire (queue : List TurnPos) (n player : Nat) (next : TurnPos) (fs : FS)
    (newTurn : next.turn ≠ fs.pos.turn)
    (missed : player ∈ crossedDepartures fs.ps.s.g n fs.pos next) :
    lastCompletedTurn (withXqT queue n next fs).g player = [] :=
  lastCompletedTurn_expire_for queue n player next fs newTurn (List.mem_append_left _ missed)

/-- A departed seat in a shared turn format reaches the same deadline
when its surviving teammates begin their next turn. -/
theorem lastCompletedTurn_expire_shared (queue : List TurnPos) (n player : Nat) (next : TurnPos) (fs : FS)
    (newTurn : next.turn ≠ fs.pos.turn) (sharedTurn : teamTurns fs.ps.s.g = true)
    (seated : player < n) (team : teamOf fs.ps.s.g player = teamOf fs.ps.s.g next.active)
    (departed : (fs.ps.s.g.pls[player]?).any (·.lost) = true) :
    lastCompletedTurn (withXqT queue n next fs).g player = [] := by
  apply lastCompletedTurn_expire_for queue n player next fs newTurn
  unfold turnHistoryExpirations
  apply List.mem_append_right
  simp [sharedTurn, seated, team, departed]

#guard
  let live : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let g : Game :=
    { objs := [], pls := [live, live, live], fresh := 5,
      evs := [.begin 0 1, .cast 4 19 1, .cast 5 23 0] }
  let first : FS :=
    { pos := ⟨1, 1, .cleanup⟩, ps := { s := { g }, active := 1, holder := 1, passes := 0 } }
  let completed := (withXqT [] 3 ⟨2, 2, .untap⟩ first).g
  let departed := { completed with pls := [live, { live with lost := true }, live] }
  let previous : FS :=
    { pos := ⟨3, 0, .cleanup⟩, ps := { s := { g := departed }, active := 0, holder := 0, passes := 0 } }
  let next := (withXqT [] 3 ⟨4, 2, .untap⟩ previous).g
  let extra := (withXqT [] 3 ⟨4, 2, .untap⟩ { previous with ps.s.g.xturns := [2] }).g
  lastTurnCasts completed 1 == [4] && lastTurnCasts departed 1 == [4] &&
    lastTurnCasts extra 1 == [4] && (lastTurnCasts next 1).isEmpty &&
    next.evs == departed.evs

/-- Range uses the seating order from the start of the turn. -/
theorem withXqT_combat_range_rows (l : List TurnPos) (n : Nat) (p : TurnPos) (fs : FS) :
    (withXqT l n p fs).g.ext combatRangeTag =
      if p.turn = fs.pos.turn then fs.ps.s.g.ext combatRangeTag else turnCombatRangeRows fs.ps.s.g := by
  by_cases same : p.turn = fs.pos.turn <;>
    simp [withXqT, same, detainTag, discardReceiptTag, turnResolutionStartTag, PlayerControl.tag, lsTag]

theorem withXqT_player_control (l : List TurnPos) (n : Nat) (p : TurnPos) (fs : FS)
    (newTurn : p.turn ≠ fs.pos.turn) (takesTurn : postponedControl fs.ps.s.g p = false) :
    (withXqT l n p fs).g.ext PlayerControl.tag = PlayerControl.advanceControl fs.ps.s.g p.active := by
  simp [withXqT, newTurn, takesTurn, PlayerControl.tag, detainTag, discardReceiptTag, turnResolutionStartTag]

theorem withXqT_waits_for_taken_turn (l : List TurnPos) (n : Nat) (p : TurnPos) (fs : FS)
    (newTurn : p.turn ≠ fs.pos.turn) (skipTurn : postponedControl fs.ps.s.g p = true) :
    (withXqT l n p fs).g.ext PlayerControl.tag = PlayerControl.waitControl fs.ps.s.g := by
  simp [withXqT, newTurn, skipTurn, PlayerControl.tag, detainTag, discardReceiptTag, turnResolutionStartTag]

/-- 702.187: receipts expire when the next turn begins, even when that
turn's untap step will be skipped. Additional cleanup steps keep them. -/
theorem withXqT_discard_receipts (l : List TurnPos) (n : Nat) (p : TurnPos) (fs : FS) :
    (withXqT l n p fs).g.ext discardReceiptTag =
      if p.turn = fs.pos.turn then fs.ps.s.g.ext discardReceiptTag else [] := by
  by_cases same : p.turn = fs.pos.turn <;>
    simp [withXqT, same, detainTag, discardReceiptTag, lsTag]

theorem withXqT_keeps_extra_turns (l : List TurnPos) (n : Nat) (p : TurnPos) (fs : FS)
    (h : p.turn = fs.pos.turn) : (withXqT l n p fs).g.xturns = fs.ps.s.g.xturns := by
  simp [withXqT, h]

theorem withXqT_resets_land_plays (l : List TurnPos) (n : Nat) (p : TurnPos) (fs : FS)
    (h : p.turn ≠ fs.pos.turn) :
    (withXqT l n p fs).g.tlands = 0 ∧ (withXqT l n p fs).g.landSeats = [] := by
  simp [withXqT, h]


theorem withXqT_keeps_land_plays (l : List TurnPos) (n : Nat) (p : TurnPos) (fs : FS)
    (h : p.turn = fs.pos.turn) :
    (withXqT l n p fs).g.tlands = fs.ps.s.g.tlands ∧
    (withXqT l n p fs).g.landSeats = fs.ps.s.g.landSeats := by
  simp [withXqT, h]

theorem pnext_active_lt (R : Rules) (att : Bool) (fs : FS) (h : fs.pos.active < R.table.n)
    (hadv : (advanceG R.table.n fs.ps.s.g att fs.pos).active < R.table.n) : (pnext R att fs).active < R.table.n := by
  unfold pnext pnextQ
  split
  · exact h
  · split
    · rename_i q rest hl
      have hm : q ∈ xqueue R fs := by rw [hl]; simp
      unfold xqueue at hm
      obtain ⟨candidate, _, hc⟩ := List.mem_filterMap.mp hm
      rw [extraLabel_active, extraForTurn_active _ _ _ candidate q hc]
      exact h
    · dsimp only
      split
      · rename_i q hq
        obtain ⟨candidate, _, hc⟩ := Option.bind_eq_some_iff.mp hq
        rw [extraLabel_active, extraForTurn_active _ _ _ candidate q hc]
        exact h
      · exact hadv

/-- 614.10 / 500.11 / 805.8: skip when prescribed by the card data or a step
replacement for a player taking this step. -/
def skipsAt (R : Rules) (attacked : Bool) (fs : FS) : Bool :=
  let p := pnext R attacked fs
  let g := (withXqT (pnextQ R attacked fs).2 R.table.n p fs).g
  R.skips p || (skipTeammates g p.active).any (fun seat => R.skips { p with active := seat }) ||
    (skipReplacement g p).isSome

/-- R10 (614.10b): the source of a pending skip-then-act action (row [-1, src] the skip left in the marks) -/
def thenSrc (g : Game) : Option Nat :=
  ((g.ext ReplGame.skTag).find? (fun r => r.head? == some (-1))).map (fun r => (r.getD 1 0).toNat)

/-- R10 (614.10b): the first thing that happens in the step taken next: the action (card data X.skThen) is
taken once, followed by the usual SBA and trigger window. Several pending: the first (OWN CALL) -/
def thenW (R : Rules) (X : RCtx) (p : TurnPos) (src : Option Nat) (s : WG) : WG :=
  match src.bind (X.skThen s.g) with
  | none => s
  | some e => window (wsys R.abil) R.table.n p.active { s with g := e.run s.g }

theorem thenW_ok (R : Rules) (X : RCtx) (p : TurnPos) (src : Option Nat) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv { c with ps := { c.ps with s := thenW R X p src c.ps.s } } ∧ Valid₆ (thenW R X p src c.ps.s) := by
  unfold thenW; split
  · exact ⟨h, h6⟩
  · rename_i e _
    have proof := cmove_ok R (fun _ => none) (fun _ => none) (fun _ => .graveyard)
      (fun _ => []) (fun _ _ => true) { X with drawR := fun _ _ => some e } (.draw p.active) { c := c } h h6
    exact proof

def advStepX (R : Rules) (X : RCtx) (attacked : Bool) (fs : FS) : FS :=
  let p := pnext R attacked fs
  -- 500.9 (R26): the added steps still waiting stay recorded in the game
  let s0 := withXqT (pnextQ R attacked fs).2 R.table.n p fs
  -- 500.11/614.10: a skipped step is passed as though it didn't exist: no turn-based actions,
  -- no "at the beginning of" triggers, no priority
  if skipsAt R attacked fs then
    { pos := p, again := false,
      ps := { s := { s0 with g := ReplGame.skipWb s0.g (skipWriteSeat s0.g p) p.step }, active := p.active, holder := p.active, passes := 0, stepDone := true } }   -- 614.10a: a one-shot skip row is used up
  else
  let s := entW R X p (thenW R X p (thenSrc s0.g) { s0 with g := ReplGame.clrSk s0.g })   -- R9 (614.10): a step taken ends every skip mark; R10 (614.10b): a pending skip-then-act action first
  let act := p.step = .cleanup && cleanupActs s
  { pos := p, again := act,
    ps := { s := s, active := p.active, holder := p.active,
            passes := 0, stepDone := noPrio p.step && !act } }


#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let rules : Rules :=
    { table := ⟨2, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => ⟨{}, 0, 0, {}⟩, sorc := fun _ => false,
      ab := fun _ => [], mab := fun _ => [], main := false, skips := fun p => p.step == .draw }
  let start (skipCode : Nat) : FS :=
    let g : Game := { objs := [], pls := [player, player], fresh := 0, ext := fun tag =>
      if tag == ReplGame.rTag then [[-1, 0, 9, 0, (skipCode : Int), -1, 0, 0, 0, -1, 1]] else [] }
    let queued := (PlayerControl.controlNextTurn 1 0 (some 7)).run g
    { pos := ⟨1, 1, .cleanup⟩, ps := { s := { g := queued }, holder := 1, active := 1, passes := 0 } }
  let step := advStepX rules {} false
  let skipped := step (start ReplGame.turnCode)
  let skippedUntap := step (start (stepCode .untap))
  let after := (List.range 32).foldl
    (fun game _ => if game.pos.turn >= 4 then game else step game) skipped
  skipped.pos.active == 0 && skipped.ps.stepDone &&
    PlayerControl.choiceController skipped.ps.s.g 0 == 0 &&
    skipped.ps.s.g.ext PlayerControl.tag == [[0, 1, 0, 7]] &&
    skippedUntap.ps.stepDone && PlayerControl.choiceController skippedUntap.ps.s.g 0 == 1 &&
    after.pos.turn == 4 && after.pos.active == 0 && PlayerControl.choiceController after.ps.s.g 0 == 1 &&
    PlayerControl.choicePolicy after.ps.s.g 0 == some 7

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let rules : Rules :=
    { table := ⟨4, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 [],
      cost := fun _ => ⟨{}, 0, 0, {}⟩, sorc := fun _ => false,
      ab := fun _ => [], mab := fun _ => [], main := false }
  let untapSkip : List Int := [-1, 0, 9, 0, Int.ofNat (stepCode .untap), -1, 0, 0, 0, -1, 1]
  let turnSkip : List Int := [-1, 0, 9, 1, Int.ofNat ReplGame.turnCode, -1, 0, 0, 0, -1, 1]
  let g : Game :=
    { objs := [], pls := List.replicate 4 player, fresh := 0,
      team := some (· / 2), sharedTurnOption := true,
      ext := fun tag => if tag == ReplGame.rTag then [untapSkip, turnSkip] else [] }
  let previous : FS :=
    { pos := ⟨1, 2, .cleanup⟩, ps := { s := { g := g }, active := 2, holder := 2, passes := 0 } }
  let skipped := advStepX rules {} false previous
  let upkeep := advStepX rules {} false skipped
  skipped.pos.active == 0 && skipped.ps.stepDone && upkeep.ps.stepDone &&
    ReplGame.turnMarked upkeep.ps.s.g 1 && upkeep.ps.s.g.ext ReplGame.rTag == [untapSkip]

/-- 603.2d/603.2h on the loop (R26, GAPS 332): the abilities this batch triggers, once-each-turn ones whose
action was taken this turn removed, then each extra-trigger effect in force adds its copies (TrigMulti) -/
def trigNew (abil : GO → List GPat) (fx : Game → List (Waiting (Nat × Nat) → Nat)) (once : (Nat × Nat) → Bool)
    (pre g : Game) (evs : List Event) : List (Waiting (Nat × Nat)) :=
  TrigMulti.more (fx g) (TrigMulti.onceT once (tdoneG g) (collect abil pre g evs))

theorem trigNew_sub (abil fx once pre g evs) (w : Waiting (Nat × Nat)) (h : w ∈ trigNew abil fx once pre g evs) :
    w ∈ collect abil pre g evs :=
  (List.mem_filter.mp (TrigMulti.more_sub _ _ w h)).1

/-- 603.2h/603.2d: a triggered instance that is not "only once each turn" is kept (copies may be added) -/
theorem trigNew_keeps (abil fx once pre g evs) (w : Waiting (Nat × Nat)) (hw : w ∈ collect abil pre g evs)
    (ho : once w.ab = false) : w ∈ trigNew abil fx once pre g evs :=
  TrigMulti.more_keeps _ _ w (TrigMulti.onceT_keeps _ _ _ w hw (.inl ho))

def combatHitGroupTag : Nat := 137

/-- A controller and recipient pair for each creature that actually dealt
positive combat damage to a player. The damage batch uses the before-state
controller, including for a source lost before triggers are put on the stack. -/
def combatHitPair (before : Game) : Event → Option (Nat × Nat)
  | .dmgPl source recipient (amount + 1) true =>
    ((permOf before source).filter (·.isCreature)).map fun p => (recipient, p.ctrl)
  | _ => none

/-- One event per recipient and controller in this combat damage batch. -/
def combatHitGroups (before : Game) (events : List Event) : List Event :=
  ((events.filterMap (combatHitPair before)).eraseDups).map fun (recipient, controller) =>
    .ext combatHitGroupTag [(recipient : Int), (controller : Int)]

theorem combatHitGroup_mem (before : Game) (events : List Event) (recipient controller : Nat) :
    .ext combatHitGroupTag [(recipient : Int), (controller : Int)] ∈ combatHitGroups before events ↔
      ∃ event ∈ events, combatHitPair before event = some (recipient, controller) := by
  simp only [combatHitGroups, List.mem_map, List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨⟨r, c⟩, ⟨event, mem, hit⟩, equal⟩
    simp at equal
    obtain ⟨er, ec⟩ := equal
    have hr := Int.ofNat.inj er
    have hc := Int.ofNat.inj ec
    subst r
    subst c
    exact ⟨event, mem, hit⟩
  · rintro ⟨event, mem, hit⟩
    exact ⟨(recipient, controller), ⟨event, mem, hit⟩, rfl⟩

/-- The ordinary trigger batch contains the move's events followed by
the grouped combat damage events. Delayed triggers use their own cursor. -/
def triggerEvents (pre post : Game) : List Event :=
  let recent := post.evs.drop pre.evs.length
  recent ++ combatHitGroups pre recent

theorem triggerEvents_of_recent (pre post : Game) (event : Event)
    (recent : event ∈ post.evs.drop pre.evs.length) : event ∈ triggerEvents pre post :=
  List.mem_append_left _ recent

/-- 603.2/603.3a: the events a move produced (outside SBA rounds, whose triggers the window collects
itself) trigger abilities, and waiting delayed triggers (603.7); leaves-the-battlefield abilities
look back to the state before the move -/
def trigC (abil : GO → List GPat) (fx : Game → List (Waiting (Nat × Nat) → Nat)) (once : (Nat × Nat) → Bool) (pre : Game) (cc : CC) : CC :=
  let n0 := pre.evs.length
  -- R33 core pass (d): 708.9 reveal of face-down objects that left, 712.11a entering transformed (CR/EnterTF), before collection
  -- 611.2b (round 4): "for as long as" effects whose condition fails now END here (removed, never revived);
  -- the layer pass never evaluates conditions
  let g := phEnd (EnterTF.postMove cc.c.ps.s.g n0)
  -- 611.2b: a tied trigger sees this move's events only if its object was there before the move
  -- (look-back as for leaving, 603.10a); it is over once the object is gone
  -- 603.7a: delayed triggers this move created join, each with a fresh uid; they see only later events (born)
  let s := cc.c.ps.s
  let nd := numb s.dfresh g.dnew
  let fs := s.dels.filter (DT.alive pre) ++ nd.filter (DT.alive g)
  let nw := (trigNew abil fx once pre g (triggerEvents pre g)).filter (fun w => s.wif w.ab g) ++
    (multT fx once g (fs.flatMap (fun d => dfire d (devs g n0 d))) ++ stateTriggerWaits s g)   -- R31: 603.2d/h for delayed triggers too; R36: 603.4 intervening if (WG.wif, GAPS 348)
  let g' := { g with dnew := [], drefs := g.drefs ++ drefsOf fs (devs g n0) }
  let ds' := (s.dels ++ nd).filter (fun d => dleft d (devs g n0 d) && DT.alive g d)
  { cc with c := { cc.c with ps := { cc.c.ps with s := { s with g := g', pend := s.pend ++ nw, dels := ds', dfresh := s.dfresh + g.dnew.length } } } }

theorem trigC_pt (abil fx once pre) (cc : CC) : (trigC abil fx once pre cc).c.ps.s.pt = cc.c.ps.s.pt := rfl

theorem trigC_T2 (abil fx once pre) (cc : CC) (h : T2 cc.c.ps.s) :
    T2 (trigC abil fx once pre cc).c.ps.s := by
  refine ⟨h.1, ⟨h.2.1, h.2.2.1, ?_⟩⟩
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact h.2.2.2 w hw
  · rcases List.mem_append.mp hw with hw | hw
    · exact collect_not_spell _ _ _ _ w (trigNew_sub _ _ _ _ _ _ w (List.mem_filter.mp hw).1)
    · rcases List.mem_append.mp hw with delays | states
      · obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp (multT_sub _ _ _ _ w delays)
        exact dfire_not_spell d _ w hd
      · exact tab_not_spell _ _ w (List.mem_append_right _ (stateTriggerWaits_member _ _ w states).1)

theorem trigC_ok (abil fx once pre) (cc : CC) (h : Inv cc.c) (h6 : Valid₆ cc.c.ps.s) :
    Inv (trigC abil fx once pre cc).c ∧ Valid₆ (trigC abil fx once pre cc).c.ps.s :=
  let typed := trigC_T2 abil fx once pre cc ⟨h.1, h.2.1⟩
  ⟨⟨typed.1, typed.2, h.2.2⟩, h6⟩

/-- 115.10: the becomes-target event of stack entry x (controlled by ctl) for one chosen target -/
def tgtEv (x : Nat × Nat) (ix ctl : Nat) : Tgt → Event
  | .obj i => .target x.1 i ctl ix
  | .pl p => .targetPl x.1 p ctl ix

/-- 601.2c/602.2b: moves that put a spell or activated ability on the stack with its targets -/
def putsTgt : CMove → Bool
  | .t (.base (.cast _ _)) => true
  | .t (.base (.act _ _ _ _)) => true
  | _ => false

/-- 115.10: when a cast or activation pushed x onto the stack, one becomes-target event per chosen
target of x (tgt x), controlled by the player who cast/activated it (the priority holder, 117.1a);
any other outcome emits nothing -/
def tgtEvs (tgt : (Nat × Nat) → List Tgt) (m : CMove) (pre post : CC) : List Event :=
  if putsTgt m then
    match post.c.ps.s.stack with
    | x :: rest => if rest = pre.c.ps.s.stack then
        (if isSpell x then (tgt x).map (tgtEv x 0 pre.c.ps.holder) else match recOf post.c.ps.s x with
          | some r => r.2.map (tgtEv x (r.1 + 1) pre.c.ps.holder)
          | none => []) else []
    | [] => []
  else []

/-- 601.2i: after costs and cast choices are applied, record the new spell
on the stack. Its layer-one name includes copy and face-down effects. -/
def castCompletionEvents (move : CMove) (before after : CC) : List Event :=
  match move with
  | .t (.base (.cast player _)) => completedSpellEvents before.c after.c player
  | _ => []

theorem castCompletionEvents_success (player card spell : Nat) (before after : CC) (o : GO)
    (pushed : after.c.ps.s.stack = (spell, 0) :: before.c.ps.s.stack)
    (found : after.c.ps.s.g.objs.find? (fun x => x.p.id == spell && x.zone == .stack) = some o) :
    castCompletionEvents (.t (.base (.cast player card))) before after =
      [.cast spell (l1 after.c.ps.s.g o.p).name player] :=
  completedSpellEvents_success _ _ _ _ o pushed found

theorem castCompletionEvents_unchanged (move : CMove) (before after : CC)
    (unchanged : after.c.ps.s.stack = before.c.ps.s.stack) :
    castCompletionEvents move before after = [] := by
  unfold castCompletionEvents
  split
  · exact completedSpellEvents_no_push _ _ _ (congrArg List.length unchanged)
  · rfl

theorem castCompletionEvents_onlyCast (move : CMove) (before after : CC) (event : Event)
    (mem : event ∈ castCompletionEvents move before after) :
    ∃ spell name player, event = .cast spell name player := by
  unfold castCompletionEvents at mem
  split at mem
  · obtain ⟨spell, name, eq⟩ := completedSpellEvents_onlyCast _ _ _ event mem
    exact ⟨spell, name, _, eq⟩
  · simp at mem

def moveExcessEvents (move : CMove) (before after : CC) : List Event :=
  match move with
  | .fight .. =>
    ExcessCombat.excessEvents before.c.ps.s.g (after.c.ps.s.g.evs.drop before.c.ps.s.g.evs.length)
  | _ => []

theorem moveExcessEvents_no_cast_or_activation (move : CMove) (before after : CC)
    (targets : putsTgt move = true) : moveExcessEvents move before after = [] := by
  cases move <;> first | rfl | simp [putsTgt] at targets

def blockCountEventTag : Nat := 177

def blockCountEvent (blocking : Bool) (creature before after : Nat) : Event :=
  .ext blockCountEventTag [if blocking then 0 else 1, creature, before, after]

/-- An exact count can be reached by gaining or losing blocks. An
at-least count triggers only when the new count crosses the threshold. -/
def blockCountMatches (blocking : Bool) (creature count : Nat) (atLeast : Bool) : Event → Bool
  | .ext tag [role, id, before, after] =>
    tag == blockCountEventTag && role == (if blocking then 0 else 1) && id == (creature : Int) &&
      (if atLeast then decide (before < (count : Int) ∧ (count : Int) ≤ after)
       else before != after && after == (count : Int))
  | _ => false

def blockCountOnSelf (blocking : Bool) (count : Nat) (atLeast : Bool) : GPat :=
  fun source => blockCountMatches blocking source.p.id count atLeast

theorem blockCount_exact (blocking : Bool) (creature before after count : Nat) :
    blockCountMatches blocking creature count false (blockCountEvent blocking creature before after) = true ↔
      before ≠ after ∧ after = count := by
  cases blocking <;> simp [blockCountMatches, blockCountEvent, Bool.and_eq_true] <;> omega

theorem blockCount_atLeast (blocking : Bool) (creature before after count : Nat) :
    blockCountMatches blocking creature count true (blockCountEvent blocking creature before after) = true ↔
      before < count ∧ count ≤ after := by
  cases blocking <;> simp [blockCountMatches, blockCountEvent, Bool.and_eq_true] <;> omega

private def blockCount (identify : (Nat × Nat) → Nat) (pairs : List (Nat × Nat))
    (creature : Nat) : Nat :=
  (pairs.filter fun pair => identify pair == creature).length

private def blockRoleCountEvents (blocking : Bool) (identify : (Nat × Nat) → Nat)
    (before after : List (Nat × Nat)) : List Event :=
  ((before ++ after).map identify).eraseDups.filterMap fun creature =>
    let oldCount := blockCount identify before creature
    let newCount := blockCount identify after creature
    if oldCount == newCount then none else some (blockCountEvent blocking creature oldCount newCount)

/-- Observe each creature's count once after the combined declaration
or a later move that adds or removes blocks. -/
def blockCountEvents (before after : CC) : List Event :=
  if after.blocksDeclared && before.blk != after.blk then
    let oldPairs := before.blk.eraseDups
    let newPairs := after.blk.eraseDups
    blockRoleCountEvents true Prod.fst oldPairs newPairs ++
      blockRoleCountEvents false Prod.snd oldPairs newPairs
  else []

theorem blockCountEvents_unchanged (before after : CC) (same : before.blk = after.blk) :
    blockCountEvents before after = [] := by
  simp [blockCountEvents, same]

theorem blockCountEvents_are_count_changes (before after : CC) (event : Event)
    (member : event ∈ blockCountEvents before after) :
    ∃ blocking creature oldCount newCount,
      event = blockCountEvent blocking creature oldCount newCount ∧ oldCount ≠ newCount := by
  unfold blockCountEvents at member
  split at member
  · dsimp only at member
    have changed (blocking) (identify : (Nat × Nat) → Nat)
        (mem : event ∈ blockRoleCountEvents blocking identify before.blk.eraseDups after.blk.eraseDups) :
        ∃ b c old new, event = blockCountEvent b c old new ∧ old ≠ new := by
      unfold blockRoleCountEvents at mem
      obtain ⟨creature, _, entry⟩ := List.mem_filterMap.mp mem
      dsimp only at entry
      split at entry
      · contradiction
      · rename_i differs
        exact ⟨blocking, creature, _, _, (Option.some.inj entry).symm,
          fun same => differs (by simp [same])⟩
    exact (List.mem_append.mp member).elim (changed true Prod.fst) (changed false Prod.snd)
  · simp at member

/-- Report a paid discard only after the activated ability reached the stack. -/
def paidMadnessDiscard (before after : CC) : CMove → Option Nat
  | .t (.base (.act _ source slot _)) =>
      if after.c.ps.s.stack == (source, 2 * slot + 1) :: before.c.ps.s.stack &&
          (ReplGame.discardMadness before.c.ps.s.g source).isSome
      then some source else none
  | _ => none

def activationMadnessEvents (move : CMove) (before after : CC) : List Event :=
  match paidMadnessDiscard before after move with
  | none => []
  | some card =>
    let result := after.c.ps.s.g
    ((ReplGame.recordReplacedDiscardMadness before.c.ps.s.g result card).evs.drop result.evs.length).filter
      fun event => match event with
        | .ext tag _ => tag == madnessExiledEventTag
        | _ => false

theorem activationMadnessEvents_ext (move : CMove) (before after : CC) (event : Event)
    (member : event ∈ activationMadnessEvents move before after) :
    ∃ data, event = .ext madnessExiledEventTag data := by
  unfold activationMadnessEvents at member
  split at member
  · simp at member
  · have tag := (List.mem_filter.mp member).2
    cases event <;> simp_all

/-- The target events precede completion of the cast. -/
def moveEvents (tgt : (Nat × Nat) → List Tgt) (move : CMove) (before after : CC) : List Event :=
  let casts := castCompletionEvents move before after
  tgtEvs tgt move before after ++
    (casts ++ (expenditureEvents casts before.c after.c ++ castDilemmaEvents casts after.c.ps.s.g)) ++
    moveExcessEvents move before after ++ blockCountEvents before after ++
    activationMadnessEvents move before after

/-- append events to the game (nothing else changes) -/
def withEvs (cc : CC) (es : List Event) : CC :=
  { cc with c := setGame { cc.c.ps.s.g with evs := cc.c.ps.s.g.evs ++ es } cc.c }

/-- Block-count changes are part of the same recent event batch read
by the trigger window after the move. -/
theorem blockCount_in_trigger_batch (tgt : (Nat × Nat) → List Tgt)
    (move : CMove) (before after : CC) (event : Event)
    (changed : event ∈ blockCountEvents before after)
    (prior : before.c.ps.s.g.evs.length ≤ after.c.ps.s.g.evs.length) :
    event ∈ (withEvs after (moveEvents tgt move before after)).c.ps.s.g.evs.drop before.c.ps.s.g.evs.length := by
  dsimp only [withEvs, setGame, moveEvents]
  rw [List.drop_append_of_le_length prior]
  exact List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ changed))

/-- The cast event belongs to the event batch read by the first trigger
window, with the marked spell's characteristics already in the post-cast state. -/
theorem completedCast_in_trigger_batch (tgt : (Nat × Nat) → List Tgt)
    (player card spell : Nat) (before after : CC) (o : GO)
    (pushed : after.c.ps.s.stack = (spell, 0) :: before.c.ps.s.stack)
    (found : after.c.ps.s.g.objs.find? (fun x => x.p.id == spell && x.zone == .stack) = some o)
    (prior : before.c.ps.s.g.evs.length ≤ after.c.ps.s.g.evs.length) :
    let move := CMove.t (.base (.cast player card))
    let ready := withEvs after (moveEvents tgt move before after)
    Event.cast spell (l1 after.c.ps.s.g o.p).name player ∈
      ready.c.ps.s.g.evs.drop before.c.ps.s.g.evs.length := by
  dsimp only [withEvs, setGame, moveEvents]
  rw [List.drop_append_of_le_length prior, castCompletionEvents_success _ _ _ _ _ o pushed found]
  simp

theorem withEvs_ok (cc : CC) (es) (h : Inv cc.c) (h6 : Valid₆ cc.c.ps.s) :
    Inv (withEvs cc es).c ∧ Valid₆ (withEvs cc es).c.ps.s :=
  ⟨setGame_inv _ cc.c h rfl rfl rfl, v6_of_back cc.c.ps.s _ (keeps_of_map _ _ rfl) (fun x hx _ => hx) h6⟩

/-- 603.3d: the targets chosen for the trigger w at log index i: its controller's choice input
(WG.tch) if any, otherwise the default choice `tgt` -/
def wch (tgt : (Nat × Nat) → List Tgt) (s : WG) (i : Nat) (w : Waiting (Nat × Nat)) : List Tgt :=
  match s.tch.find? (fun c => c.1 == i && c.2.1 == w.ctrl) with
  | some c => c.2.2
  | none => tgt w.ab

/-- the choice function for that one trigger -/
def wtg (tgt : (Nat × Nat) → List Tgt) (s : WG) (i : Nat) (w : Waiting (Nat × Nat)) : (Nat × Nat) → List Tgt :=
  fun y => if y = w.ab then wch tgt s i w else tgt y

/-- the triggers logged since the last announcement, each with its offset j (log index ann + j,
entry id efresh + j) -/
def newW (s : WG) : List (Waiting (Nat × Nat) × Nat) := (s.plog.drop s.ann).zipIdx

/-- 115.6: per-trigger target ranges, with rows [source, ability, minimum, maximum]. -/
def triggerTargetRangeTag : Nat := 99

def setTriggerTargetRange (g : Game) (key : Nat × Nat) (minimum maximum : Nat) : Game :=
  { g with ext := fun tag => if tag = triggerTargetRangeTag then
      [(key.1 : Int), (key.2 : Int), (minimum : Int), (maximum : Int)] :: g.ext tag
    else g.ext tag }

def triggerTargetCountOK (g : Game) (key : Nat × Nat) (count : Nat) : Bool :=
  let bounds := (g.ext triggerTargetRangeTag).findSome? fun
    | [source, ability, minimum, maximum] =>
      if source == (key.1 : Int) && ability == (key.2 : Int) then some (minimum, maximum) else none
    | _ => none
  bounds.all (fun range => decide (range.1 ≤ (count : Int) ∧ (count : Int) ≤ range.2))

/-- 603.3d / 115.6: check a trigger's chosen count and each target as
the ability is put on the stack. -/
def trigOK (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (g : Game) (w : Waiting (Nat × Nat)) : Bool :=
  let targets := tgt w.ab
  triggerTargetCountOK g w.ab targets.length && targets.all (legalG legal g w.ab.1)

/-- 603.3d + 115.10: the becomes-target events of triggered abilities put on the stack since the
last announcement (plog after ann) whose targets are legal, each with its controller -/
def annEvs (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (s : WG) : List Event :=
  (newW s).flatMap fun wj => if trigOK (wtg tgt s (s.ann + wj.2) wj.1) legal s.g wj.1 then
    (wch tgt s (s.ann + wj.2) wj.1).map (tgtEv wj.1.ab (s.efresh + wj.2 + 1) wj.1.ctrl) else []

/-- 603.3d: the newly logged triggers whose targets are not legal: removed from the stack -/
def annBad (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (s : WG) : List (Nat × Nat) :=
  ((newW s).filter fun wj => !trigOK (wtg tgt s (s.ann + wj.2) wj.1) legal s.g wj.1 && !isSpell wj.1.ab && !isWard wj.1.ab).map (·.1.ab)

/-- 603.3d: the records of the kept new triggers (entry id, key, chosen targets), in log order -/
def annRecs (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (s : WG) : List (Nat × (Nat × Nat) × List Tgt) :=
  (newW s).filterMap fun wj => if trigOK (wtg tgt s (s.ann + wj.2) wj.1) legal s.g wj.1 && !isSpell wj.1.ab then
    some (s.efresh + wj.2, wj.1.ab, wch tgt s (s.ann + wj.2) wj.1) else none

def dropAll (st : List (Nat × Nat)) (bad : List (Nat × Nat)) : List (Nat × Nat) := bad.foldl List.erase st

theorem dropAll_sub (bad : List (Nat × Nat)) : ∀ st y, y ∈ dropAll st bad → y ∈ st := by
  induction bad with
  | nil => intro st y h; exact h
  | cons b bs ih => intro st y h; exact List.mem_of_mem_erase (ih _ y h)

theorem dropAll_keep (bad : List (Nat × Nat)) (y : Nat × Nat) (hy : y ∉ bad) : ∀ st, y ∈ st → y ∈ dropAll st bad := by
  induction bad with
  | nil => intro st h; exact h
  | cons b bs ih =>
    intro st h
    have hb : y ≠ b := fun e => hy (e ▸ List.mem_cons_self ..)
    exact ih (fun m => hy (List.mem_cons_of_mem _ m)) _ ((List.mem_erase_of_ne hb).mpr h)

/-- ward triggers (702.21a: they counter, they don't target) are never purged -/
theorem ward_not_bad (tgt legal) (s : WG) (y : Nat × Nat) (hy : isWard y = true) : y ∉ annBad tgt legal s := by
  intro hm; simp only [annBad, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
  obtain ⟨w, ⟨_, _, hw⟩, e⟩ := hm; rw [e] at hw; rw [hw] at hy; cases hy

/-- The controller is fixed when the trigger goes onto the stack,
using the same log offset as its targets and entry id. -/
def annControllers (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (s : WG) :
    List (Nat × Nat) :=
  (newW s).filterMap fun (waiting, offset) =>
    if trigOK (wtg tgt s (s.ann + offset) waiting) legal s.g waiting && !isSpell waiting.ab then
      some (s.efresh + offset, waiting.ctrl) else none

/-- announce them: illegal ones leave the stack (603.3d), the events of the rest join the game,
and everything logged is now announced -/
def annW (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (cc : CC) : CC :=
  let c := withEvs cc (annEvs tgt legal cc.c.ps.s ++ triggerDilemmaEvents cc.c.ps.s)
  let st := dropAll c.c.ps.s.stack (annBad tgt legal cc.c.ps.s)
  let rs := annRecs tgt legal cc.c.ps.s
  -- older records are synced to the copies below the new triggers (those on top have no record yet)
  let old := syncE (dropAll st (rs.map (·.2.1))) cc.c.ps.s.etg
  let controllers := annControllers tgt legal cc.c.ps.s ++
    cc.c.ps.s.eControllers.filter (fun row => old.any (·.1 == row.1))
  { c with c := { c.c with ps := { c.c.ps with s := { c.c.ps.s with
      ann := cc.c.ps.s.plog.length, stack := st, etg := rs.reverse ++ old,
      eControllers := controllers,
      eAbilityCopies := cc.c.ps.s.eAbilityCopies.filter (fun id => old.any (·.1 == id)),
      efresh := cc.c.ps.s.efresh + (cc.c.ps.s.plog.length - cc.c.ps.s.ann) } } } }

theorem annW_ok (tgt legal) (cc : CC) (h : Inv cc.c) (h6 : Valid₆ cc.c.ps.s) :
    Inv (annW tgt legal cc).c ∧ Valid₆ (annW tgt legal cc).c.ps.s := by
  have r := withEvs_ok cc (annEvs tgt legal cc.c.ps.s ++ triggerDilemmaEvents cc.c.ps.s) h h6
  have hnb : ∀ i, (i, 0) ∉ annBad tgt legal cc.c.ps.s := by
    intro i hm; simp only [annBad, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hm
    obtain ⟨w, ⟨_, ⟨_, hs⟩, _⟩, e⟩ := hm; rw [e] at hs; simp [isSpell] at hs
  refine ⟨⟨r.1.1, ⟨fun y hy hs => r.1.2.1.1 y (dropAll_sub _ _ y hy) hs, r.1.2.1.2.1, r.1.2.1.2.2⟩, r.1.2.2⟩, ?_⟩
  intro o ho hz
  exact dropAll_keep _ _ (hnb _) _ (r.2 o ho hz)

/-- one trigger round: collect what the events since `pre` triggered, then (117.5) SBAs and triggers -/
def fcRound (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (ap : Nat) (pre cc : CC) : CC :=
  (CMove.t (.check R.table.n ap)).apply R ctr cpy dest tgt legal X (trigC R.abil R.tmore R.tonce pre.c.ps.s.g cc)

theorem fcRound_ok (R ctr cpy dest tgt legal X ap) (pre cc : CC) (h : Inv cc.c) (h6 : Valid₆ cc.c.ps.s) :
    Inv (fcRound R ctr cpy dest tgt legal X ap pre cc).c ∧ Valid₆ (fcRound R ctr cpy dest tgt legal X ap pre cc).c.ps.s :=
  have rt := trigC_ok R.abil R.tmore R.tonce pre.c.ps.s.g cc h h6
  cmove_ok R ctr cpy dest tgt legal X (.t (.check R.table.n ap)) _ rt.1 rt.2

/-- 115.3 (R19): the target list cut into consecutive groups of the given sizes (one per instance
of the word "target"); within each group no object or player is chosen twice. Targets past the
listed groups are not constrained. -/
def tgroupsOK : List Nat → List Tgt → Bool
  | [], _ => true
  | k :: ks, tg => decide (tg.take k).Nodup && tgroupsOK ks (tg.drop k)

/-- 603.3d + 115.3 (R22): a controller's target choice for a logged trigger (log index c.1) obeys
that trigger's "target" groups `gr` (Rules.trinst, by the trigger's key); unlogged indices pass -/
def tchOK (gr : (Nat × Nat) → List Nat) (s : WG) (c : Nat × Nat × List Tgt) : Bool :=
  match s.plog[c.1]? with
  | some w => tgroupsOK (gr w.ab) c.2.2
  | none => true

/-- 603.3d (R22): at announcement, choices that break 115.3 are dropped (the trigger then takes the
default choice, wch); nothing else changes -/
def tchPrune (gr : (Nat × Nat) → List Nat) (cc : CC) : CC :=
  { cc with c := { cc.c with ps := { cc.c.ps with s := { cc.c.ps.s with tch := cc.c.ps.s.tch.filter (tchOK gr cc.c.ps.s) } } } }

theorem tchPrune_ok (gr) (cc : CC) (h : Inv cc.c) (h6 : Valid₆ cc.c.ps.s) :
    Inv (tchPrune gr cc).c ∧ Valid₆ (tchPrune gr cc).c.ps.s := ⟨h, h6⟩

/-- 603.3d: the triggered abilities the window just put on the stack announce their targets, and
what that triggers (ward) is collected and put on the stack in a second round -/
def fcAgain (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (ap : Nat) (cc : CC) : CC :=
  fcRound R ctr cpy dest tgt legal X ap cc (annW tgt legal (tchPrune R.trinst cc))

/-- R9 (item F): the cost events of the permanents on the battlefield, as the one replacement step decides them
now (written for the payment only): a tap replaced by nothing; a cost move (sacrifice, event: to the graveyard)
sent elsewhere (not the battlefield, the stack or outside the game: not applied, OWN CALL) or replaced by
nothing -/
def costRows (g : Game) : List (List Int) :=
  (g.objs.filter (fun o => o.zone == .battlefield)).flatMap (fun o =>
    (if (ReplGame.replG g (.tap o.p.id true)).isNone then [[0, (o.p.id : Int)]] else []) ++
    (match ReplGame.replG g (.move o.p.id .battlefield .graveyard {}) with
     | none => [[2, (o.p.id : Int)]]
     | some (.move _ _ z _) => if z = .graveyard ∨ z = .battlefield ∨ z = .stack ∨ z = .outside then [] else [[1, (o.p.id : Int), (ReplGame.zc z : Int)]]
     | some _ => [])) ++
  -- R10 (item 2, cost kinds): discard-the-card (hand -> graveyard) and exile-from-the-graveyard costs, keyed by
  -- the card's id like the sacrifice rows (ids are unique: GameActivate.discSelf / selfCost read costZ)
  (g.objs.filter (fun o => o.zone == .hand || o.zone == .graveyard)).flatMap (fun o =>
    let zt : Zone := if o.zone == .hand then .graveyard else .exile
    let event : ReplOne.REv := .move o.p.id o.zone zt {}
    let madness := o.zone == .hand && (ReplGame.discardMadness g o.p.id).isSome
    let result := if madness then ReplGame.replacedDiscard g o.p.id else ReplGame.replG g event
    match result with
     | none => [[2, (o.p.id : Int)]]
     | some (.move _ _ .battlefield mods) =>
       [[1, Int.ofNat o.p.id, 2, if mods.tap then 1 else 0, Int.ofNat mods.p1,
         Int.ofNat mods.cp, if mods.back then 1 else 0, Int.ofNat mods.ctl]]
     | some (.move _ _ z _) =>
       if z = zt ∨ z = .stack ∨ z = .outside then []
       else
         let trace := if madness then ReplGame.discardTrace g o.p.id else ReplGame.traceG g event
         let reveals := ReplGame.discardRevealDestination g o.p.id result trace
         [[1, Int.ofNat o.p.id, Int.ofNat (ReplGame.zc z)]] ++
           (if reveals == some .library then [[3, Int.ofNat o.p.id]] else [])
     | some _ => [])

/-- the state the move's payment sees: the cost record written -/
def costIn (cc : CC) : CC :=
  { cc with c := { cc.c with ps := { cc.c.ps with s := { cc.c.ps.s with g :=
    { cc.c.ps.s.g with ext := fun k => if k = 93 then costRows cc.c.ps.s.g else cc.c.ps.s.g.ext k } } } } }

/-- A successful hand activation consumes discard replacements only when
the chosen ability actually requires discarding its source. -/
def activationDiscardTrace (R : Rules) (before after : CC) : CMove → Option (List (Nat × Nat × Nat))
  | .t (.base (.act player source slot _)) => do
      let g := before.c.ps.s.g
      let card ← findHand g player source
      let ability ← (abNow R.ab g card.p)[slot]?
      if after.c.ps.s.stack == (source, 2 * slot + 1) :: before.c.ps.s.stack && zoneOK ability card && ability.discC then
        if (ReplGame.discardMadness g source).isSome then some (ReplGame.discardTrace g source)
        else some (ReplGame.traceG g (.move source .hand .graveyard {}))
      else none
  | _ => none

/-- Restore the temporary payment store and commit the rows used by a paid source discard. -/
def costOut (R : Rules) (move : CMove) (before after : CC) : CC :=
  let g := after.c.ps.s.g
  let paid := activationDiscardTrace R before after move
  let ext := fun tag =>
    if tag = 93 then before.c.ps.s.g.ext 93
    else if tag = ReplGame.rTag then
      match paid with
      | none => g.ext tag
      | some trace => (ReplGame.wbG trace g).ext tag
    else g.ext tag
  { after with c := { after.c with ps := { after.c.ps with s := { after.c.ps.s with g := { g with ext } } } } }

/-- R9 (item F): a move of the loop with its costs' events offered to the one replacement step -/
def pays : CMove → Bool
  | .t (.base (.cast ..)) | .t (.base (.act ..)) | .t (.base (.mana ..)) => true
  | _ => false

def capply (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (m : CMove) (cc : CC) : CC :=
  if pays m then costOut R m cc (m.apply R ctr cpy dest tgt legal X (costIn cc)) else m.apply R ctr cpy dest tgt legal X cc

/-- the moves that pay no cost are applied as they are -/
@[simp] theorem capply_pass (R ctr cpy dest tgt legal X) (cc : CC) :
    capply R ctr cpy dest tgt legal X (CMove.t (.base .pass)) cc = (CMove.t (.base .pass)).apply R ctr cpy dest tgt legal X cc := rfl

/-- Collect the events of a completed move, including events from its
costs, before granting the next player priority. -/
def fcAfterMove (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx)
    (ap : Nat) (m : CMove) (before after : CC) : CC :=
  fcAgain R ctr cpy dest tgt legal X ap (fcRound R ctr cpy dest tgt legal X ap before
    (annW tgt legal (tchPrune R.trinst (withEvs after (moveEvents tgt m before after)))))

/-- One accepted input: apply the move and then process the resulting events. -/
def fcAct (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (ap : Nat) (m : CMove) (cc : CC) : CC :=
  fcAfterMove R ctr cpy dest tgt legal X ap m cc (capply R ctr cpy dest tgt legal X m cc)

/-- THEOREM (117.5): after every accepted input no state-based action applies and no
triggered ability is left waiting, so the player who now gets priority sees a settled game -/
theorem fcAct_settled (R ctr cpy dest tgt legal X ap m) (cc : CC) :
    Gm.applies (fcAct R ctr cpy dest tgt legal X ap m cc).c.ps.s.g = false ∧
    (fcAct R ctr cpy dest tgt legal X ap m cc).c.ps.s.pend = [] :=
  siegePriorityWindow_ready R.abil R.table.n ap _

/-- 603.3d + 115.10 + 117.5: announce and collect until nothing new is logged. Each round announces
the triggered abilities logged since the last announcement (annW) and puts what those target events
trigger (ward) on the stack (fcAgain), which may log new triggers in turn. The fuel only cuts a chain
that never ends: a mandatory announce loop (each round logging new targeted triggers, 104.4b);
`CR.AnnRun.annLoop_stable` shows extra fuel changes nothing once a round logs nothing new. -/
def annLoop (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (ap : Nat) : Nat → CC → CC
  | 0, cc => cc
  | k + 1, cc => if cc.c.ps.s.plog.length ≤ cc.c.ps.s.ann then cc
      else annLoop R ctr cpy dest tgt legal X ap k (fcAgain R ctr cpy dest tgt legal X ap cc)

/-- rounds allowed per input before an announce chain counts as a mandatory loop -/
def annFuel : Nat := 1024

/-- any property every announce round keeps holds after the loop -/
theorem annLoop_ind (R ctr cpy dest tgt legal X ap) (P : CC → Prop)
    (h : ∀ cc, P cc → P (fcAgain R ctr cpy dest tgt legal X ap cc)) :
    ∀ (k : Nat) (cc : CC), P cc → P (annLoop R ctr cpy dest tgt legal X ap k cc)
  | 0, _, hp => hp
  | k + 1, cc, hp => by
    unfold annLoop; split
    · exact hp
    · exact annLoop_ind R ctr cpy dest tgt legal X ap P h k _ (h cc hp)

theorem fcAgain_ok (R ctr cpy dest tgt legal X ap) (cc : CC) (h : Inv cc.c) (h6 : Valid₆ cc.c.ps.s) :
    Inv (fcAgain R ctr cpy dest tgt legal X ap cc).c ∧ Valid₆ (fcAgain R ctr cpy dest tgt legal X ap cc).c.ps.s :=
  have rp := tchPrune_ok R.trinst cc h h6
  have ra := annW_ok tgt legal _ rp.1 rp.2
  fcRound_ok R ctr cpy dest tgt legal X ap cc _ ra.1 ra.2

/-- 117.5 on entering a step: if a player is about to get priority, SBAs and triggers first -/
def settleC (R : Rules) (c : CS) : CS :=
  if c.ps.stepDone then c else (TMove.check R.table.n c.ps.active).apply R c

theorem settleC_ok (R : Rules) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (settleC R c) ∧ Valid₆ (settleC R c).ps.s := by
  unfold settleC; split
  · exact ⟨h, h6⟩
  · exact tplayT_ok R (fun _ => none) (fun _ => none) (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
      [.check R.table.n c.ps.active] c h h6

theorem settleC_prio (R : Rules) (c : CS) (h : PrioOK R.table.n c) : PrioOK R.table.n (settleC R c) := by
  unfold settleC; split
  · exact h
  · exact h

theorem settleC_settled (R : Rules) (c : CS) (hd : c.ps.stepDone = false) :
    Gm.applies (settleC R c).ps.s.g = false ∧ (settleC R c).ps.s.pend = [] := by
  unfold settleC; rw [if_neg (by simp [hd])]
  exact siegePriorityWindow_ready R.abil R.table.n c.ps.active _

/-! ## 305 land drops in the whole flow -/

theorem toBf_valid4 (s : WG) (o o0 : GO) (hz : o0.zone ≠ .stack) (hmem : o0 ∈ s.g.objs) (hid0 : o0.p.id = o.p.id)
    (h2 : Valid₂ s.g) (h4 : Valid₄ s) : Valid₄ { s with g := toBf s.g o } := by

  intro x hx hs
  obtain ⟨y, hy, hid, hyz⟩ := h4 x hx hs
  refine ⟨y, ?_, hid, hyz⟩
  show y ∈ (toBf s.g o).objs
  unfold toBf
  apply survive _ _ _ _ hy
  intro e
  have hne : y ≠ o0 := by intro h; rw [h] at hyz; exact hz hyz
  unfold Valid₂ at h2
  exact hne (inj_of_nodup _ h2 y o0 hy hmem (e.trans hid0.symm))

theorem toBf_valid5 (g : Game) (o : GO) (h5 : Valid₅ g) : Valid₅ (toBf g o) := by
  intro x hx
  unfold toBf at hx
  simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨hx, _⟩ | rfl
  · exact h5 x hx
  · exact ⟨fun e => by simp at e, by simp⟩

theorem toBf_tokens (g : Game) (o : GO) (ht : TokensOnBf g) : TokensOnBf (toBf g o) := by
  intro x hx hxt
  unfold toBf at hx
  simp only [List.mem_append, List.mem_filter, List.mem_singleton] at hx
  rcases hx with ⟨hx, _⟩ | rfl
  · exact ht x hx hxt
  · exact .inl rfl

end CR.GameValidAll
