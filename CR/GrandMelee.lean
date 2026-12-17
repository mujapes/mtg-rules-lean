import CR.TeamR105

namespace CR.GrandMelee
open CR CR.Gm CR.MultiR102 CR.GameValid CR.GameValidStack CR.GameValidAll

/-- A numbered turn marker and the state of the turn it represents. -/
structure Marker where
  number : Nat
  holder : Nat
  takingTurn : Bool
  removals : Nat := 0
deriving DecidableEq, Repr

/-- 807.4a–b: number the initial markers from the starting seat,
placing one every four live seats. All marked turns begin together. -/
def initialMarkers (g : Game) (startingPlayer : Nat) : List Marker :=
  let seating := ring g.pls.length g
  let start := seating.idxOf startingPlayer
  (List.range (seating.length / 4)).map fun index =>
    ⟨index + 1, seating[(start + 4 * index) % seating.length]?.getD startingPlayer, true, 0⟩

theorem initial_marker_count (g : Game) (startingPlayer : Nat) :
    (initialMarkers g startingPlayer).length = (ring g.pls.length g).length / 4 := by
  simp [initialMarkers]

theorem initial_marker_position (g : Game) (startingPlayer index : Nat)
    (bound : index < (ring g.pls.length g).length / 4) :
    let seating := ring g.pls.length g
    (initialMarkers g startingPlayer)[index]? =
      some ⟨index + 1,
        seating[(seating.idxOf startingPlayer + 4 * index) % seating.length]?.getD startingPlayer, true, 0⟩ := by
  simp [initialMarkers, bound]

/-- 807.4c: a marker moves to the next live seat and waits for its turn. -/
def passMarker (g : Game) (marker : Marker) : Option Marker :=
  (liveSeatsToLeft g.pls.length g marker.holder).head?.map fun holder =>
    { marker with holder, takingTurn := false }

theorem passed_marker_waits (g : Game) (marker next : Marker)
    (passed : passMarker g marker = some next) :
    next.number = marker.number ∧ next.takingTurn = false := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp passed
  exact ⟨rfl, rfl⟩

/-- A departed player passes a waiting marker immediately. If their
turn is already in progress it keeps its marker until the turn ends. -/
def transferDepartedMarker (g : Game) (marker : Marker) : Option Marker :=
  if liveP g marker.holder || marker.takingTurn then some marker else passMarker g marker

theorem departed_turn_keeps_marker (g : Game) (marker : Marker)
    (playing : marker.takingTurn = true) :
    transferDepartedMarker g marker = some marker := by
  simp [transferDepartedMarker, playing]

theorem departed_waiting_marker_passes (g : Game) (marker : Marker)
    (departed : liveP g marker.holder = false) (waiting : marker.takingTurn = false) :
    transferDepartedMarker g marker = passMarker g marker := by
  simp [transferDepartedMarker, departed, waiting]

/-- 807.4d: these are the three seats immediately to this marker's left. -/
def seatsBlockingStart (g : Game) (marker : Marker) : List Nat :=
  (liveSeatsToLeft g.pls.length g marker.holder).take 3

def mayStart (g : Game) (markers : List Marker) (marker : Marker) : Bool :=
  !marker.takingTurn && liveP g marker.holder && marker.removals == 0 &&
    !(markers.any fun other => (seatsBlockingStart g marker).contains other.holder)

theorem marker_blocks_start (g : Game) (markers : List Marker) (marker other : Marker)
    (present : other ∈ markers) (close : other.holder ∈ seatsBlockingStart g marker) :
    mayStart g markers marker = false := by
  have blocked : (markers.any fun other => (seatsBlockingStart g marker).contains other.holder) = true :=
    List.any_eq_true.mpr ⟨other, present, List.contains_iff_mem.mpr close⟩
  unfold mayStart
  rw [blocked]
  simp

def startReadyMarkers (g : Game) (markers : List Marker) : List Marker :=
  markers.map fun marker =>
    if mayStart g markers marker then { marker with takingTurn := true } else marker

theorem start_ready_marker_state (g : Game) (markers : List Marker) (marker : Marker)
    (present : marker ∈ markers) :
    (if mayStart g markers marker then { marker with takingTurn := true } else marker) ∈
      startReadyMarkers g markers :=
  List.mem_map_of_mem present

private def seatsToRight (seats player : Nat) : List Nat :=
  ((List.range seats).filter (· < player)).reverse ++
    ((List.range seats).filter (player < ·)).reverse

def markerToRight (seats : Nat) (markers : List Marker) (player : Nat) : Option Marker :=
  (seatsToRight seats player).findSome? fun seat => markers.find? (·.holder == seat)

/-- 807.4e–f: already marked removals are excluded from the marker
count. Simultaneous departures use the lowest numbered candidate. -/
def removalCount (g : Game) (markers : List Marker) : Nat :=
  (markers.filter (·.removals == 0)).length - (ring g.pls.length g).length / 4

private def lowestMarker (first : Marker) : List Marker → Marker
  | [] => first
  | candidate :: rest =>
    lowestMarker (if candidate.number < first.number then candidate else first) rest

private theorem lowest_marker_number : ∀ (first : Marker) (rest : List Marker),
    ∀ marker ∈ first :: rest, (lowestMarker first rest).number ≤ marker.number
  | first, [], marker, present => by
    simp_all [lowestMarker]
  | first, candidate :: rest, marker, present => by
    by_cases smaller : candidate.number < first.number
    · simp only [lowestMarker, smaller, if_true]
      rcases List.mem_cons.mp present with rfl | tail
      · exact Nat.le_trans (lowest_marker_number candidate rest candidate (by simp)) (Nat.le_of_lt smaller)
      · exact lowest_marker_number candidate rest marker tail
    · simp only [lowestMarker, smaller, if_false]
      rcases List.mem_cons.mp present with rfl | tail
      · exact lowest_marker_number marker rest marker (List.mem_cons_self ..)
      · rcases List.mem_cons.mp tail with rfl | tail
        · exact Nat.le_trans (lowest_marker_number first rest first (by simp)) (Nat.le_of_not_gt smaller)
        · exact lowest_marker_number first rest marker (List.mem_cons_of_mem _ tail)

def departureRemovalCandidate (g : Game) (markers : List Marker) (departed : List Nat) : Option Marker :=
  match departed.filterMap (markerToRight g.pls.length markers) with
  | [] => none
  | first :: rest => some (lowestMarker first rest)

theorem departure_candidate_lowest (g : Game) (markers : List Marker) (departed : List Nat)
    (chosen candidate : Marker)
    (selected : departureRemovalCandidate g markers departed = some chosen)
    (eligible : candidate ∈ departed.filterMap (markerToRight g.pls.length markers)) :
    chosen.number ≤ candidate.number := by
  unfold departureRemovalCandidate at selected
  split at selected
  · cases selected
  · rename_i first rest found
    cases selected
    rw [found] at eligible
    exact lowest_marker_number first rest candidate eligible

def designateRemoval (markers : List Marker) (number count : Nat) : List Marker :=
  markers.map fun marker =>
    if marker.number == number then { marker with removals := marker.removals + count } else marker

def designateDepartures (g : Game) (markers : List Marker) (departed : List Nat) : List Marker :=
  match departureRemovalCandidate g markers departed with
  | none => markers
  | some marker => designateRemoval markers marker.number (removalCount g markers)

theorem designating_keeps_numbers (markers : List Marker) (number count : Nat) :
    (designateRemoval markers number count).map (·.number) = markers.map (·.number) := by
  simp only [designateRemoval, List.map_map]
  apply List.map_congr_left
  intro marker _
  simp [apply_ite]

/-- 807.4g: a removed marker passes any additional removal
designations to the nearest surviving marker on its right. -/
def removeMarker (seats : Nat) (markers : List Marker) (marker : Marker) : List Marker :=
  let surviving := markers.filter (·.number != marker.number)
  match markerToRight seats surviving marker.holder with
  | none => surviving
  | some right => designateRemoval surviving right.number (marker.removals - 1)

theorem remove_marker_numbers (seats : Nat) (markers : List Marker) (marker : Marker) :
    (removeMarker seats markers marker).map (·.number) =
      (markers.filter (·.number != marker.number)).map (·.number) := by
  dsimp only [removeMarker]
  split
  · rfl
  · exact designating_keeps_numbers _ _ _

def settleWaitingRemovals (seats : Nat) : Nat → List Marker → List Marker
  | 0, markers => markers
  | fuel + 1, markers =>
    match markers.find? (fun marker => !marker.takingTurn && 0 < marker.removals) with
    | none => markers
    | some marker => settleWaitingRemovals seats fuel (removeMarker seats markers marker)

def applyDepartures (g : Game) (markers : List Marker) (departed : List Nat) : List Marker :=
  (settleWaitingRemovals g.pls.length markers.length
    (designateDepartures g markers departed)).filterMap (transferDepartedMarker g)

def finishTurn (g : Game) (markers : List Marker) (marker : Marker) : List Marker :=
  if marker.removals = 0 then
    markers.filterMap fun current =>
      if current.number == marker.number then passMarker g marker else some current
  else
    let surviving := removeMarker g.pls.length markers marker
    settleWaitingRemovals g.pls.length surviving.length surviving

example :
    let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
    let lost := { player with lost := true }
    let players := List.replicate 4 player ++ [lost] ++ List.replicate 6 player ++ [lost]
    let game : Game := { objs := [], pls := players, fresh := 0 }
    let markers : List Marker := [⟨1, 0, true, 0⟩, ⟨2, 4, true, 0⟩, ⟨3, 8, false, 0⟩]
    let marked := applyDepartures game markers [4, 11]
    marked = [⟨1, 0, true, 1⟩, ⟨2, 4, true, 0⟩, ⟨3, 8, false, 0⟩] ∧
      (finishTurn game marked ⟨1, 0, true, 1⟩).map (·.number) = [2, 3] ∧
      (finishTurn game markers ⟨2, 4, true, 0⟩).map (·.holder) = [0, 5, 8] := by
  decide

inductive ExtraTurnTiming where
  | immediate
  | waitsWithMarker
  | beforeNextTurn
  | playerDeparted
deriving DecidableEq, Repr

/-- 807.4i–j: nearby markers determine whether this player can keep a
marker for the requested extra turn. -/
def extraTurnTiming (g : Game) (markers : List Marker) (current : Marker) (player : Nat) : ExtraTurnTiming :=
  if !liveP g player then .playerDeparted
  else if current.holder != player || current.removals != 0 then .beforeNextTurn
  else
    let right := (liveSeatsToLeft g.pls.length g player).reverse.take 3
    if markers.any (fun marker => right.contains marker.holder) then .beforeNextTurn
    else if markers.any (fun marker => (seatsBlockingStart g current).contains marker.holder) then .waitsWithMarker
    else .immediate

theorem extra_turn_without_marker (g : Game) (markers : List Marker) (current : Marker) (player : Nat)
    (live : liveP g player = true) (different : current.holder ≠ player) :
    extraTurnTiming g markers current player = .beforeNextTurn := by
  simp [extraTurnTiming, live, different]

theorem extra_turn_after_removal (g : Game) (markers : List Marker) (current : Marker) (player : Nat)
    (live : liveP g player = true) (removed : current.removals ≠ 0) :
    extraTurnTiming g markers current player = .beforeNextTurn := by
  simp [extraTurnTiming, live, removed]

/-- Finish the marked turn with one extra turn requested. The second
component names a player whose extra turn is queued before their next turn. -/
def finishWithExtraTurn (g : Game) (markers : List Marker) (current : Marker) (player : Nat) :
    List Marker × Option Nat :=
  match extraTurnTiming g markers current player with
  | .immediate => (markers, none)
  | .waitsWithMarker =>
    (markers.map (fun marker => if marker.number == current.number then
      { marker with takingTurn := false } else marker), none)
  | .beforeNextTurn => (finishTurn g markers current, some player)
  | .playerDeparted => (finishTurn g markers current, none)

example :
    let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
    let game : Game := { objs := [], pls := List.replicate 12 player, fresh := 0 }
    let turn : Marker := ⟨1, 0, true, 0⟩
    extraTurnTiming game [turn, ⟨2, 2, true, 0⟩] turn 0 = .waitsWithMarker ∧
      extraTurnTiming game [turn, ⟨2, 10, true, 0⟩] turn 0 = .beforeNextTurn ∧
      extraTurnTiming game [turn, ⟨2, 6, true, 0⟩] turn 0 = .immediate ∧
      (finishWithExtraTurn game [turn] turn 5).2 = some 5 := by
  decide

/-- 807.5a: a player can use a stack if the turn or an entry on
that stack is controlled by a player in range. -/
def mayUseStack (g : Game) (player : Nat) (marker : Marker) (entryControllers : List Nat) : Bool :=
  liveP g player &&
    (combatSeatInRange g player marker.holder || entryControllers.any (combatSeatInRange g player))

theorem nearby_entry_allows_stack (g : Game) (player controller : Nat) (marker : Marker)
    (entries : List Nat) (live : liveP g player = true)
    (present : controller ∈ entries) (nearby : combatSeatInRange g player controller = true) :
    mayUseStack g player marker entries = true := by
  have seen : entries.any (combatSeatInRange g player) = true := List.any_eq_true.mpr ⟨controller, present, nearby⟩
  simp [mayUseStack, live, seen]

/-- 807.5b: stack requirements from targets and the instruction's
origin must all agree with the selected stack. -/
def legalStackChoice (available required : List Nat) (selected : Nat) : Bool :=
  available.contains selected && required.all (· == selected)

theorem legal_stack_choice (available required : List Nat) (selected : Nat) :
    legalStackChoice available required selected = true ↔
      selected ∈ available ∧ ∀ marker ∈ required, marker = selected := by
  simp [legalStackChoice, Bool.and_eq_true, List.all_eq_true]

theorem conflicting_stack_requirements (available required : List Nat) (selected first second : Nat)
    (a : first ∈ required) (b : second ∈ required) (different : first ≠ second) :
    legalStackChoice available required selected = false := by
  apply Bool.eq_false_iff.mpr
  intro valid
  have requirements := (legal_stack_choice available required selected).mp valid
  exact different ((requirements.2 first a).trans (requirements.2 second b).symm)

/-- Each numbered stack has its own window and announcement records. -/
structure StackWindow where
  marker : Marker
  state : FC
  passed : List Nat := []
  resumesOrdinaryTurn : Bool := false

private def gameInWindow (shared : Game) (window : StackWindow) : Game :=
  let previous := window.state.cc.c.ps.s.g
  { shared with
    apl := window.state.pos.active
    tst := previous.tst
    xq := previous.xq
    xturns := previous.xturns
    tlands := previous.tlands
    landSeats := previous.landSeats
    atkB := previous.atkB
    ext := fun tag =>
      if tag == concurrentBattleAttacksTag || tag == concurrentSiegeTriggersTag ||
          tag == concurrentSectorAbilityTag then previous.ext tag else shared.ext tag }

private def liveAbilityRecords (window : StackWindow) : List (Nat × (Nat × Nat) × List Tgt) :=
  let state := window.state.cc.c.ps.s
  syncE state.stack state.etg

def stackControllers (g : Game) (window : StackWindow) : List Nat :=
  let state := window.state.cc.c.ps.s
  let spells := state.stack.filterMap fun entry =>
    if isSpell entry then ((objById g entry.1).filter (·.zone == .stack)).map (·.p.ctrl) else none
  spells ++ (liveAbilityRecords window).filterMap (fun record => state.eControllers.lookup record.1)

private def updateStackWindow (window : StackWindow) (priority : PS) (passed : List Nat) : StackWindow :=
  { window with state.cc.c := ManaCast.syncManaEffects window.state.cc.c priority, passed }

private def nextStackPriority (g : Game) (window : StackWindow) (previousSeat : Nat) : Option Nat :=
  let controllers := stackControllers g window
  (liveSeatsToLeft g.pls.length g previousSeat).find? fun player =>
    !window.passed.contains player && mayUseStack g player window.marker controllers

/-- Other stack windows can change who is eligible. Resume with the
next eligible seat if the previous holder no longer has priority here. -/
def stackHolder (g : Game) (window : StackWindow) : Option Nat :=
  let holder := window.state.cc.c.ps.holder
  if !window.passed.contains holder && mayUseStack g holder window.marker (stackControllers g window) then
    some holder
  else nextStackPriority g window holder

def availableStacks (g : Game) (player : Nat) (windows : List StackWindow) : List Nat :=
  (windows.filter fun window =>
    window.marker.takingTurn && !window.state.cc.c.ps.stepDone &&
      stackHolder g window == some player).map (·.marker.number)

/-- Pass in one stack window. Only eligible seats vote in that window,
and each seat is counted once even if another stack changes eligibility. -/
def passStack (table : Table) (abil : GO → List GPat)
    (resolve : (Nat × Nat) → WG → WG) (g : Game) (player : Nat) (window : StackWindow)
    (prepareResolution : CS → CS := id) : Option StackWindow :=
  let priority := window.state.cc.c.ps
  let controllers := stackControllers g window
  if priority.stepDone || !window.marker.takingTurn || !mayUseStack g player window.marker controllers ||
      stackHolder g window != some player then none
  else
    let priority := { priority with holder := player, s.g := gameInWindow g window }
    let window := { window with state.cc.c.ps := priority }
    let passed := player :: window.passed
    let waiting := updateStackWindow window priority passed
    match nextStackPriority g waiting player with
    | some next => some (updateStackWindow window { priority with holder := next, passes := passed.length } passed)
    | none =>
      match priority.s.stack with
      | [] => some (updateStackWindow window { priority with passes := 0, stepDone := true } [])
      | _ :: _ =>
        let prepared := prepareResolution { window.state.cc.c with ps := priority }
        let settled := resolveTopPrepared abil resolve table.n priority.active prepared.ps.s
        let fresh := updateStackWindow { window with state.cc.c := prepared }
          { priority with s := settled, passes := 0 } []
        let holder := if mayUseStack settled.g priority.active window.marker (stackControllers settled.g fresh) then
          priority.active else (nextStackPriority settled.g fresh priority.active).getD priority.active
        some { fresh with state.cc.c.ps.holder := holder }

theorem pass_stack_outside (table : Table) (abil : GO → List GPat)
    (resolve : (Nat × Nat) → WG → WG) (g : Game) (player : Nat) (window : StackWindow)
    (outside : mayUseStack g player window.marker (stackControllers g window) = false) :
    passStack table abil resolve g player window = none := by
  simp [passStack, outside]

/-- Concurrent stack windows share the battlefield, players, and
object identities. Each window retains its own stack and pass history. -/
structure ConcurrentGame where
  game : Game
  windows : List StackWindow
  pools : List Mana := []
  snow : Nat → Nat := fun _ => 0
  nextAbilityEntry : Nat := 0
  permittedCastOrigins : List ((Nat × Nat) × Nat) := []
  deferredExtraTurns : List Nat := []

private def castPermissionKey (permission : Nat × Nat × Option Zone) : Nat × Nat :=
  (permission.1, permission.2.1)

private def storeWindow (state : ConcurrentGame) (marker : Nat) (next : StackWindow) : ConcurrentGame :=
  let current := next.state.cc.c.ps.s.g
  let live := current.fcast.map castPermissionKey
  let previous := state.game.fcast.map castPermissionKey
  let origins := (live.filter fun key => !previous.contains key).map fun key => (key, marker)
  { game := setConcurrentSectorAbility (setConcurrentSiegeTriggers current []) false
    windows := state.windows.map fun window =>
      if window.marker.number == marker then next else
        { window with state.cc.c.ps.s.g.atkB := retainBattleAttacks current window.state.cc.c.ps.s.g.atkB }
    pools := next.state.cc.c.pools
    snow := next.state.cc.c.snow
    nextAbilityEntry := max state.nextAbilityEntry next.state.cc.c.ps.s.efresh
    permittedCastOrigins := origins ++ state.permittedCastOrigins.filter (fun entry => live.contains entry.1)
    deferredExtraTurns := state.deferredExtraTurns }

private def loadWindow (state : ConcurrentGame) (window : StackWindow) : StackWindow :=
  let otherWindows := state.windows.filter fun other =>
    other.marker.number != window.marker.number && other.marker.takingTurn
  let otherCombats := otherWindows.flatMap fun other =>
    retainBattleAttacks state.game other.state.cc.c.ps.s.g.atkB
  let otherSources := state.game.objs.filterMap fun o =>
    if onBf o && sbaTriggerSource o && otherWindows.any (fun other =>
      sbaHasLocalPendingTrigger { other.state.cc.c.ps.s with g := gameInWindow state.game other } o) then
      some o.p.id else none
  let otherSectorAbility := otherWindows.any fun other =>
    let s := other.state.cc.c.ps.s
    let game := gameInWindow state.game other
    sectorAbilityPending (lay s.tyOf s.ty s.pt game) s
  let g := setConcurrentSiegeTriggers
    (setOtherBattleAttacks window.state.cc.c.ps.s.g otherCombats) otherSources
  { window with
    state.cc.c.ps.s.g := setConcurrentSectorAbility g otherSectorAbility
    state.cc.c.pools := state.pools
    state.cc.c.snow := state.snow
    state.cc.c.ps.s.efresh := max state.nextAbilityEntry window.state.cc.c.ps.s.efresh
    state.cc.prot := fun battle => (recordedBattleProtector state.game battle).or (window.state.cc.prot battle) }

def applyStackPass (table : Table) (abil : GO → List GPat)
    (resolve : (Nat × Nat) → WG → WG) (marker player : Nat) (state : ConcurrentGame)
    (prepareResolution : CS → CS := id) : ConcurrentGame :=
  match (state.windows.find? (·.marker.number == marker)).bind
      (fun window => passStack table abil resolve state.game player (loadWindow state window) prepareResolution) with
  | none => state
  | some next => storeWindow state marker next

/-- The last eligible pass uses ordinary target rechecking, ward
payment, replacement effects, and mana write-back on the selected stack. -/
def passCanonicalStack (rules : Rules) (ctr cpy : (Nat × Nat) → Option Nat)
    (dest : Nat → Zone) (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool)
    (marker player : Nat) (state : ConcurrentGame) (context : RCtx := {}) : ConcurrentGame :=
  match state.windows.find? (·.marker.number == marker) with
  | none => state
  | some window =>
    let loaded := loadWindow state window
    let localState := { loaded.state with cc.c.ps.s.g := gameInWindow state.game loaded }
    let configured := rulesC localState rules
    let resolve (entry : Nat × Nat) (before : WG) : WG :=
      let after := effT (fun key => (configured.eff key, ctr key, cpy key)) dest (tgtC localState tgt) legal entry before
      let next : CC := { localState.cc with c.ps.s := after }
      let waiting := trigC configured.abil configured.tmore configured.tonce before.g next
      syncSiegePending waiting.c.ps.s
    let prepare := fun (c : CS) =>
      wardPay configured { c with ps.passes := passLimit configured.table.n c.ps.s.g - 1 }
    match passStack rules.table rules.abil resolve state.game player loaded prepare with
    | none => state
    | some next =>
      let announced := GameLeaveAll.annFC rules ctr cpy dest tgt legal context next.state
      storeWindow state marker { next with state := announced }

/-- The contents of the other turn markers' stacks, in marker order. -/
def otherMarkerStacks (state : ConcurrentGame) (selected : Nat) :
    List (Nat × List (Nat × Nat)) :=
  state.windows.filterMap fun w =>
    if w.marker.number = selected then none else some (w.marker.number, w.state.cc.c.ps.s.stack)

private theorem storeWindow_keeps_other_stacks (state : ConcurrentGame) (marker : Nat)
    (window : StackWindow) (same : window.marker.number = marker) :
    otherMarkerStacks (storeWindow state marker window) marker = otherMarkerStacks state marker := by
  unfold otherMarkerStacks storeWindow
  simp only [List.filterMap_map]
  congr 1
  funext w
  by_cases selected : w.marker.number = marker <;> simp [selected, same]

private theorem passStack_keeps_marker (table : Table) (abil : GO → List GPat)
    (resolve : (Nat × Nat) → WG → WG) (g : Game) (player : Nat) (window next : StackWindow)
    (returned : passStack table abil resolve g player window = some next) :
    next.marker.number = window.marker.number := by
  unfold passStack at returned
  dsimp only at returned
  split at returned
  · contradiction
  · split at returned
    · cases returned
      rfl
    · split at returned <;> cases returned <;> rfl

/-- 807.5: passing on one marker's priority window cannot pop, add,
or reorder entries on the other markers' stacks. -/
theorem applyStackPass_keeps_other_stacks (table : Table) (abil : GO → List GPat)
    (resolve : (Nat × Nat) → WG → WG) (marker player : Nat) (state : ConcurrentGame) :
    otherMarkerStacks (applyStackPass table abil resolve marker player state) marker =
      otherMarkerStacks state marker := by
  unfold applyStackPass
  cases found : state.windows.find? (fun window => window.marker.number == marker) with
  | none => rfl
  | some window =>
    have same : window.marker.number = marker := by simpa using List.find?_some found
    simp only [Option.bind_some]
    cases result : passStack table abil resolve state.game player (loadWindow state window) id with
    | none => rfl
    | some next =>
      exact storeWindow_keeps_other_stacks state marker next
        ((passStack_keeps_marker table abil resolve state.game player (loadWindow state window) next result).trans same)

theorem apply_stack_pass_missing (table : Table) (abil : GO → List GPat)
    (resolve : (Nat × Nat) → WG → WG) (marker player : Nat) (state : ConcurrentGame)
    (absent : state.windows.find? (·.marker.number == marker) = none) :
    applyStackPass table abil resolve marker player state = state := by
  simp [applyStackPass, absent]

example :
    let live : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
    let game := withCombatRanges { objs := [], pls := List.replicate 5 live, fresh := 0 }
      (fun _ => some 1)
    let table : Table := ⟨5, by decide⟩
    let window : StackWindow :=
      { marker := ⟨1, 0, true, 0⟩
        state := { pos := ⟨1, 0, .main1⟩
                   cc := { c := { ps := { s := { g := game }, active := 0, holder := 0, passes := 0 }
                                  pools := [] } } } }
    let pass := fun seat => passStack table (fun _ => []) (fun _ s => s) game seat
    let first := pass 0 window
    let second := first.bind (pass 1)
    let last := second.bind (pass 4)
    first.map (·.state.cc.c.ps.holder) = some 1 ∧
      second.map (·.state.cc.c.ps.holder) = some 4 ∧
      (first.bind (pass 2)).isNone = true ∧
      last.map (·.state.cc.c.ps.stepDone) = some true := by
  decide

#guard
    let live : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
    let spell : GO := {
      owner := 2, zone := .stack
      p := { id := 10, ctrl := 2, name := 10, tough := 0, damage := 0, dt := false, legend := false } }
    let game := withCombatRanges { objs := [spell], pls := List.replicate 5 live, fresh := 11 }
      (fun _ => some 1)
    let table : Table := ⟨5, by decide⟩
    let priority : PS := { s := { g := game, stack := [(10, 0)] }, active := 0, holder := 3, passes := 4 }
    let window : StackWindow :=
      { marker := ⟨1, 0, true, 0⟩, passed := [0, 1, 2, 4]
        state := { pos := ⟨1, 0, .main1⟩, cc := { c := { ps := priority, pools := [] } } } }
    let other : StackWindow :=
      { marker := ⟨2, 4, true, 0⟩
        state := { window.state with cc.c.ps := { priority with s.stack := [(99, 1)] } } }
    let shared : ConcurrentGame := { game, windows := [window, other] }
    let rules : Rules :=
      { table, abil := fun _ => [], eff := fun _ => .prims 0 []
        cost := fun _ => ⟨{}, 0, 0, {}⟩, sorc := fun _ => false
        ab := fun _ => [], mab := fun _ => [], main := true }
    let result := passCanonicalStack rules (fun _ => none) (fun _ => none)
      (fun _ => .graveyard) (fun _ => []) (fun _ _ => true) 1 3 shared
    ((objById result.game 11).map (·.zone) == some .graveyard) &&
      (result.windows.map (·.state.cc.c.ps.s.stack) == [[], [(99, 1)]]) &&
      (result.windows.map (·.state.cc.c.ps.holder) == [0, 3])

#guard
    let live : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
    let battlePerm : SB.Perm :=
      { id := 9, ctrl := 1, name := 9, tough := 0, damage := 0, dt := false, legend := false,
        creatureOrBattle := true, siege := true, defense := 4, ctype := 2 ^ SB.CT.battle }
    let battle : GO := { owner := 1, zone := .battlefield, p := battlePerm }
    let spellPerm : SB.Perm :=
      { id := 10, ctrl := 2, name := 10, tough := 0, damage := 0, dt := false, legend := false }
    let spell : GO := { owner := 2, zone := .stack, p := spellPerm }
    let game := withCombatRanges { objs := [spell, battle], pls := List.replicate 5 live, fresh := 11 }
      (fun _ => some 1)
    let priority : PS :=
      { s := { g := game, stack := [(10, 0)] }, active := 0, holder := 3, passes := 4 }
    let window : StackWindow :=
      { marker := ⟨1, 0, true, 0⟩, passed := [0, 1, 2, 4]
        state := { pos := ⟨1, 0, .main1⟩, cc := { c := { ps := priority, pools := [] } } } }
    let other : StackWindow :=
      { marker := ⟨2, 4, true, 0⟩
        state := { window.state with cc.c.ps := { priority with s.stack := [] } } }
    let rules : Rules :=
      { table := ⟨5, by decide⟩
        abil := fun o => if o.p.id == 9 then [fun _ event => match event with
          | .ext tag [9, kind, 4, 0] => tag == counterPlacementEventTag && kind == SpecialCounterKind.defense.key
          | _ => false] else []
        eff := fun key => if key = (10, 0) then EffI.prims 10 [Prim.dmg 9 4] else .prims 0 []
        cost := fun _ => ⟨{}, 0, 0, {}⟩, sorc := fun _ => false
        ab := fun _ => [], mab := fun _ => [], main := true }
    let result := passCanonicalStack rules (fun _ => none) (fun _ => none)
      (fun _ => .graveyard) (fun _ => []) (fun _ _ => true) 1 3 { game, windows := [window, other] }
    let otherTrigger := { other with state.cc.c.ps.s.stack := [(9, 2)] }
    let passWithOther (otherWindow : StackWindow) :=
      passCanonicalStack { rules with abil := fun _ => [] } (fun _ => none) (fun _ => none)
        (fun _ => .graveyard) (fun _ => []) (fun _ _ => true) 1 3 { game, windows := [window, otherWindow] }
    let protectedResult := passWithOther otherTrigger
    let copiedTrigger := { otherTrigger with
      state.cc.c.ps.s.etg := [(0, (9, 2), [])],
      state.cc.c.ps.s.eAbilityCopies := [0],
      state.cc.c.ps.s.efresh := 1 }
    let unprotectedResult := passWithOther copiedTrigger
    (findBf result.game 9).any (fun o => o.p.defense == 0) &&
      (result.windows.map (·.state.cc.c.ps.s.stack) == [[(9, 2)], []]) &&
      (findBf protectedResult.game 9).any (fun o => o.p.defense == 0) &&
      (protectedResult.windows.map (·.state.cc.c.ps.s.stack) == [[], [(9, 2)]]) &&
      (protectedResult.game.ext concurrentSiegeTriggersTag).isEmpty &&
      (findBf unprotectedResult.game 9).isNone

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let creature : SB.Perm :=
    { id := 2, ctrl := 0, name := 10, tough := 2, damage := 0, dt := false,
      legend := false, creatureOrBattle := true, ctype := 2 ^ SB.CT.creature }
  let source := { creature with id := 9, ctrl := 4, kwp := [(KwSector.kwSpaceSculptor, 0)] }
  let ext := fun tag => if tag == KwSector.secTag then [[2, 1]] else []
  let game : Game :=
    { objs := [{ zone := .battlefield, p := creature }], pls := List.replicate 5 player,
      fresh := 10, lki := [source], ext }
  let priority : PS := { s := { g := game }, active := 0, holder := 0, passes := 0 }
  let window : StackWindow :=
    { marker := ⟨1, 0, true, 0⟩
      state := { pos := ⟨1, 0, .main1⟩, cc := { c := { ps := priority, pools := [] } } } }
  let other : StackWindow :=
    { marker := ⟨2, 4, true, 0⟩
      state := { window.state with cc.c.ps.s.stack := [(9, 1)] } }
  let concurrent : ConcurrentGame := { game, windows := [window, other] }
  let prepared := loadWindow concurrent window
  let check (w : StackWindow) := siegePriorityWindow (fun _ => []) 5 0 w.state.cc.c.ps.s
  let retained := check prepared
  let cleared := check (loadWindow { concurrent with windows := [window] } window)
  KwSector.sectorOf retained.g 2 == some 1 && (KwSector.sectorOf cleared.g 2).isNone &&
    ((storeWindow concurrent 1 prepared).game.ext concurrentSectorAbilityTag).isEmpty

/-- As in ward’s target address, a spell reference uses its object ID
and an ability reference uses its specific announcement ID. -/
def entryOnStack (window : StackWindow) (reference : Nat × Nat) : Bool :=
  if isSpell reference then window.state.cc.c.ps.s.stack.contains reference
  else (liveAbilityRecords window).any (·.1 == reference.1)

/-- A stack target identifies the window in which that entry was placed. -/
def targetStackNumbers (windows : List StackWindow) (stackTargets : List (Nat × Nat)) : List Nat :=
  stackTargets.flatMap fun entry =>
    (windows.filter fun window => entryOnStack window entry).map (·.marker.number)

def chooseStack (g : Game) (player : Nat) (windows : List StackWindow) (selected : Nat)
    (origin : Option Nat) (stackTargets : List (Nat × Nat)) : Bool :=
  legalStackChoice (availableStacks g player windows)
    (origin.toList ++ targetStackNumbers windows stackTargets) selected

theorem selected_stack_matches_origin (g : Game) (player selected origin : Nat)
    (windows : List StackWindow) (targets : List (Nat × Nat))
    (selectedAllowed : chooseStack g player windows selected (some origin) targets = true) :
    selected = origin :=
  ((legal_stack_choice _ _ _).mp selectedAllowed).2 origin (by simp) |>.symm

theorem selected_stack_matches_target (g : Game) (player selected : Nat)
    (windows : List StackWindow) (origin : Option Nat) (targets : List (Nat × Nat))
    (window : StackWindow) (entry : Nat × Nat)
    (present : window ∈ windows) (targeted : entry ∈ targets)
    (onStack : entryOnStack window entry = true)
    (selectedAllowed : chooseStack g player windows selected origin targets = true) :
    selected = window.marker.number := by
  have named : window.marker.number ∈ targetStackNumbers windows targets :=
    List.mem_flatMap.mpr ⟨entry, targeted, List.mem_map.mpr
      ⟨window, List.mem_filter.mpr ⟨present, onStack⟩, rfl⟩⟩
  exact (((legal_stack_choice _ _ _).mp selectedAllowed).2 _ (List.mem_append_right _ named)).symm

/-- The default individual multiplayer options used in Grand Melee. -/
def defaultOptions : MP := { rng := fun _ => some 1 }

private def announcementTargets (player : Nat) : FIn → Option (List Tgt)
  | .castC _ _ _ targets _ _ _ _ => some targets
  | .m (.act caster _ _ _) (some targets) =>
    if caster = player then some targets else none
  | _ => none

private def spellTargets (targets : List Tgt) : List (Nat × Nat) :=
  targets.filterMap fun target => match target with
    | .obj id => some (id, 0)
    | .pl _ => none

/-- A permission obtained as a stack entry resolves fixes the stack
for that cast, even when the cast is made in a later input. -/
def announcementOrigin (state : ConcurrentGame) (player : Nat) (origin : Option Nat) : FIn → Option Nat
  | .castC card _ _ _ _ _ _ _ => (state.permittedCastOrigins.lookup (player, card)).or origin
  | _ => origin

theorem permitted_cast_origin (state : ConcurrentGame) (player card mode value marker : Nat)
    (targets : List Tgt) (explicit : Option Nat)
    (recorded : state.permittedCastOrigins.lookup (player, card) = some marker) :
    announcementOrigin state player explicit (.castC card mode value targets) = some marker := by
  simp [announcementOrigin, recorded]

/-- Route a cast or activation with announced targets to one window,
then run the ordinary legality, payment and announcement steps there. -/
def announceOnStack (options : MP) (rules : Rules) (ctr cpy : (Nat × Nat) → Option Nat)
    (dest : Nat → Zone) (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool)
    (context : RCtx) (advance : Bool) (state : ConcurrentGame) (player marker : Nat)
    (origin : Option Nat) (abilityTargets : List (Nat × Nat)) (input : FIn) : ConcurrentGame :=
  match announcementTargets player input with
  | none => state
  | some targets =>
    if chooseStack state.game player state.windows marker (announcementOrigin state player origin input)
        (spellTargets targets ++ abilityTargets) then
      match state.windows.find? (·.marker.number == marker) with
      | none => state
      | some window =>
        let localWindow := loadWindow state window
        let localState := localWindow.state
        let board := gameInWindow state.game localWindow
        let positioned := withMultiplayerCombatRanges options
          { localState with cc.c.ps.s.g := board, cc.c.ps.holder := player }
        let result := mstep options rules ctr cpy dest tgt legal context advance positioned input
        let passed := if result.cc.c.ps.passes = 0 then [] else window.passed
        storeWindow state marker { window with state := result, passed }
    else state

/-- Enter the marked player's untap step using the ordinary turn-entry
actions and a new seating snapshot. -/
def beginMarkedTurn (rules : Rules) (context : RCtx) (state : ConcurrentGame)
    (window : StackWindow) : StackWindow :=
  let loaded := loadWindow state window
  let original := loaded.state
  let position : TurnPos := ⟨original.pos.turn + 1, window.marker.holder, .untap⟩
  let board := gameInWindow state.game loaded
  let before := { original with cc.c.ps.s.g := board }
  let waiting := withXqT [] rules.table.n position (fsOf before)
  let waiting := { waiting with g.xturns := board.xturns }
  let skipped := rules.skips position || (skipReplacement waiting.g position).isSome
  let entered := if skipped then
      { waiting with g := ReplGame.skipWb waiting.g (skipWriteSeat waiting.g position) .untap }
    else entW rules context position
      (thenW rules context position (thenSrc waiting.g) { waiting with g := ReplGame.clrSk waiting.g })
  let priority : PS := { s := entered, active := position.active, holder := position.active,
                          passes := 0, stepDone := true }
  { window with
    state := { pos := position, dn := original.dn, turnNo := original.turnNo + 1
               cc := { c := { original.cc.c with ps := priority, pools := emptyPools original.cc.c.pools }
                       prot := original.cc.prot, joined := entered.g.joinAtk.length
                       joinedB := entered.g.joinBlk.length, joinedR := entered.g.reatk.length } }
    passed := [] }

theorem begun_marker_has_untap (rules : Rules) (context : RCtx) (state : ConcurrentGame)
    (window : StackWindow) :
    (beginMarkedTurn rules context state window).state.pos.step = .untap ∧
      (beginMarkedTurn rules context state window).state.pos.active = window.marker.holder ∧
      (beginMarkedTurn rules context state window).passed = [] := ⟨rfl, rfl, rfl⟩

def initialGame (options : MP) (rules : Rules) (context : RCtx) (startingPlayer : Nat) (base : FC) :
    ConcurrentGame :=
  let game := withCombatRanges (setGrandMelee base.cc.c.ps.s.g) options.rng
  let windows := (initialMarkers game startingPlayer).map fun marker =>
    { marker, state := { base with pos.turn := 0, turnNo := 0 } }
  windows.foldl (fun shared window =>
    storeWindow shared window.marker.number (beginMarkedTurn rules context shared window))
      { game, windows, pools := base.cc.c.pools, snow := base.cc.c.snow }

def synchronizeMarkers (state : ConcurrentGame) (markers : List Marker) : ConcurrentGame :=
  { state with windows := markers.filterMap fun marker =>
      (state.windows.find? (·.marker.number == marker.number)).map fun window => { window with marker } }

private def startWaitingWindow (rules : Rules) (context : RCtx) (state : ConcurrentGame)
    (window : StackWindow) : ConcurrentGame :=
  let player := window.marker.holder
  let extra := state.deferredExtraTurns.contains player
  let state := { state with deferredExtraTurns := state.deferredExtraTurns.erase player }
  let active := { window with
    marker.takingTurn := true
    resumesOrdinaryTurn := window.resumesOrdinaryTurn || extra }
  storeWindow state active.marker.number (beginMarkedTurn rules context state active)

def beginReadyTurns (rules : Rules) (context : RCtx) (state : ConcurrentGame) : ConcurrentGame :=
  let ready := state.windows.filter (fun window =>
    mayStart state.game (state.windows.map (·.marker)) window.marker)
  ready.foldl (startWaitingWindow rules context) state

/-- Finish one active marker turn and begin the waiting turns that
are now far enough apart. -/
def closeMarkedTurn (rules : Rules) (context : RCtx) (state : ConcurrentGame) (marker : Marker) : ConcurrentGame :=
  beginReadyTurns rules context (synchronizeMarkers state
    (finishTurn state.game (state.windows.map (·.marker)) marker))

private def closeOrResumeNormal (rules : Rules) (context : RCtx) (state : ConcurrentGame)
    (window : StackWindow) : ConcurrentGame :=
  if window.resumesOrdinaryTurn then
    startWaitingWindow rules context state { window with resumesOrdinaryTurn := false }
  else closeMarkedTurn rules context state window.marker

/-- Extra turns created in one window stay with that window until
handoff, when spacing determines whether they begin or are deferred. -/
def closeMarkedWindow (rules : Rules) (context : RCtx) (state : ConcurrentGame)
    (window : StackWindow) : ConcurrentGame :=
  let g := gameInWindow state.game window
  match (xtNext rules.table.n g).bind (extraTurnSeat rules.table.n g) with
  | none => closeOrResumeNormal rules context state window
  | some player =>
    let rest := (g.xturns.dropWhile (fun seat => !xtOK rules.table.n g seat)).drop 1
    let updated := { window with state.cc.c.ps.s.g := { g with xturns := rest } }
    let state := storeWindow state window.marker.number updated
    match extraTurnTiming g (state.windows.map (·.marker)) window.marker player with
    | .immediate =>
      storeWindow state window.marker.number (beginMarkedTurn rules context state updated)
    | .waitsWithMarker =>
      storeWindow state window.marker.number { updated with marker.takingTurn := false }
    | .beforeNextTurn =>
      let postponed := { state with deferredExtraTurns := player :: state.deferredExtraTurns }
      if player = window.marker.holder then closeMarkedTurn rules context postponed window.marker
      else closeOrResumeNormal rules context postponed updated
    | .playerDeparted => closeOrResumeNormal rules context state updated

/-- Advance inside the selected marker's turn. At a turn boundary,
hand off the marker before entering anybody else's next turn. -/
def advanceMarkedStep (options : MP) (rules : Rules) (ctr cpy : (Nat × Nat) → Option Nat)
    (dest : Nat → Zone) (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool)
    (context : RCtx) (attacked : Bool) (state : ConcurrentGame) (marker : Nat) (input : FIn) :
    ConcurrentGame :=
  match state.windows.find? (·.marker.number == marker) with
  | none => state
  | some window =>
    let loaded := loadWindow state window
    let base := loaded.state
    let board := gameInWindow state.game loaded
    let localState := { base with cc.c.ps.s.g := board }
    if !window.marker.takingTurn || !localState.cc.c.ps.stepDone then state
    else if !holdC rules localState && (pnext rules attacked (fsOf localState)).turn != localState.pos.turn then
      closeMarkedWindow rules context state { window with state := localState }
    else
      let next := mstep options rules ctr cpy dest tgt legal context attacked localState input
      storeWindow state marker { window with state := next, passed := [] }

/-- Reconcile simultaneous losses with every stack window and the
marker schedule before allowing another marked turn to start. -/
def refreshDepartures (rules : Rules) (context : RCtx) (previous : Game)
    (state : ConcurrentGame) : ConcurrentGame :=
  let departed := (ring previous.pls.length previous).filter fun player => !liveP state.game player
  if departed.isEmpty then state
  else
    let purged := (GameLeaveAll.ctlW (GameLeaveAll.purgeAll { g := state.game })).g
    let game := repairBattleRecords purged (recordedBattleProtector purged)
    let localWindows := state.windows.map fun window =>
      let waiting := { window.state.cc.c.ps.s with g := gameInWindow state.game (loadWindow state window) }
      let updated := GameLeaveAll.ctlW (GameLeaveAll.purgeAll waiting)
      { window with state.cc.c.ps.s := updated, passed := window.passed.filter (liveP game) }
    let updated := { state with
      game
      windows := localWindows
      deferredExtraTurns := state.deferredExtraTurns.filter (liveP game) }
    let scheduled := synchronizeMarkers updated
      (applyDepartures game (localWindows.map (·.marker)) departed)
    if (ring game.pls.length game).length ≤ 1 then scheduled
    else beginReadyTurns rules context scheduled

theorem refresh_no_departures (rules : Rules) (context : RCtx) (previous : Game)
    (state : ConcurrentGame)
    (unchanged : (ring previous.pls.length previous).filter (fun player => !liveP state.game player) = []) :
    refreshDepartures rules context previous state = state := by
  simp [refreshDepartures, unchanged]

def concedeConcurrent (rules : Rules) (context : RCtx) (player : Nat) (state : ConcurrentGame) :
    ConcurrentGame :=
  refreshDepartures rules context state.game { state with game := concedeG state.game player }

private def isMarkedAction : FIn → Bool
  | .m (.mana ..) _ | .attack _ | .block _ | .fight _ | .land _ | .band _ | .discard _
  | .order .. | .protect .. | .up .. | .exileSA .. | .sa .. => true
  | _ => false

/-- Combat and special actions use the ordinary loop within the
selected marked turn, with Grand Melee's attack-left policy. -/
def applyMarkedAction (options : MP) (rules : Rules) (ctr cpy : (Nat × Nat) → Option Nat)
    (dest : Nat → Zone) (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool)
    (context : RCtx) (attacked : Bool) (state : ConcurrentGame) (marker : Nat) (input : FIn) :
    ConcurrentGame :=
  match state.windows.find? (·.marker.number == marker) with
  | none => state
  | some window =>
    if !window.marker.takingTurn || window.state.cc.c.ps.stepDone || !isMarkedAction input then state
    else
      let loaded := loadWindow state window
      let base := loaded.state
      let localState := { base with cc.c.ps.s.g := gameInWindow state.game loaded }
      let next := TeamR105.sstep true options rules ctr cpy dest tgt legal context attacked localState input
      let passed := if next.cc.c.ps.passes = 0 then [] else window.passed
      storeWindow state marker { window with state := next, passed }

inductive Input where
  | pass (marker player : Nat)
  | announce (marker player : Nat) (origin : Option Nat) (abilityTargets : List (Nat × Nat)) (move : FIn)
  | advance (marker : Nat) (attacked : Bool) (move : FIn := .m .pass)
  | action (marker : Nat) (attacked : Bool) (move : FIn)
  | concede (player : Nat)

/-- A Grand Melee input advances one numbered window and publishes
its changes to the shared game before reconciling departures. -/
def step (options : MP) (rules : Rules) (ctr cpy : (Nat × Nat) → Option Nat)
    (dest : Nat → Zone) (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool)
    (context : RCtx) (state : ConcurrentGame) (input : Input) : ConcurrentGame :=
  if (ring state.game.pls.length state.game).length ≤ 1 then state
  else
    let next := match input with
      | .pass marker player => passCanonicalStack rules ctr cpy dest tgt legal marker player state context
      | .announce marker player origin targets move =>
        announceOnStack options rules ctr cpy dest tgt legal context false state player marker origin targets move
      | .advance marker attacked move =>
        advanceMarkedStep options rules ctr cpy dest tgt legal context attacked state marker move
      | .action marker attacked move =>
        applyMarkedAction options rules ctr cpy dest tgt legal context attacked state marker move
      | .concede player => { state with game := concedeG state.game player }
    refreshDepartures rules context state.game next

def run (options : MP) (rules : Rules) (ctr cpy : (Nat × Nat) → Option Nat)
    (dest : Nat → Zone) (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool)
    (context : RCtx) (state : ConcurrentGame) (inputs : List Input) : ConcurrentGame :=
  inputs.foldl (step options rules ctr cpy dest tgt legal context) state

theorem step_after_game (options : MP) (rules : Rules) ctr cpy dest tgt legal context state input
    (finished : (ring state.game.pls.length state.game).length ≤ 1) :
    step options rules ctr cpy dest tgt legal context state input = state := by
  simp [step, finished]

theorem announcement_outside_selected_stack (options : MP) (rules : Rules)
    (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone) (tgt : (Nat × Nat) → List Tgt)
    (legal : Game → Tgt → Bool) (context : RCtx) (advance : Bool)
    (state : ConcurrentGame) (player marker : Nat) (origin : Option Nat)
    (abilityTargets : List (Nat × Nat)) (input : FIn) (targets : List Tgt)
    (announced : announcementTargets player input = some targets)
    (outside : chooseStack state.game player state.windows marker (announcementOrigin state player origin input)
      (spellTargets targets ++ abilityTargets) = false) :
    announceOnStack options rules ctr cpy dest tgt legal context advance state player marker origin
      abilityTargets input = state := by
  simp [announceOnStack, announced, outside]

example :
    let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
    let game : Game := { objs := [], pls := List.replicate 12 player, fresh := 0 }
    let markers := initialMarkers game 10
    markers.map (·.holder) = [10, 2, 6] ∧
      let waiting : Marker := ⟨1, 11, false, 0⟩
      mayStart game [waiting, ⟨2, 2, true, 0⟩, ⟨3, 6, true, 0⟩] waiting = false ∧
      mayStart game [waiting, ⟨2, 3, true, 0⟩, ⟨3, 6, true, 0⟩] waiting = true := by
  decide

#guard
  let live : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let card (id player : Nat) (zone : Zone) : GO :=
    { owner := player, zone
      p := { id, ctrl := player, name := id, tough := 0, damage := 0, dt := false,
             legend := false, ctype := 2 ^ SB.CT.instant } }
  let game := withCombatRanges
    { objs := [card 10 0 .hand, card 15 4 .stack], pls := List.replicate 5 live, fresh := 20 }
    defaultOptions.rng
  let window (number active : Nat) (stack : List (Nat × Nat)) : StackWindow :=
    { marker := ⟨number, active, true, 0⟩
      state := { pos := ⟨1, active, .main1⟩
                 cc := { c := { pools := List.replicate 5 {}
                                ps := { s := { g := game, stack }, active, holder := 0, passes := 0 } } } } }
  let shared : ConcurrentGame :=
    { game, windows := [window 1 0 [], window 2 4 [(15, 0)]], pools := List.replicate 5 {} }
  let rules : Rules :=
    { table := ⟨5, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 []
      cost := fun _ => ⟨{}, 0, 0, {}⟩, sorc := fun _ => false
      ab := fun _ => [], mab := fun _ => [], main := true, ntg := fun _ _ => 1 }
  let cast := fun stack => announceOnStack defaultOptions rules (fun _ => none) (fun _ => none)
    (fun _ => .graveyard) (fun _ => []) (fun _ _ => true) {} false shared 0 stack
    none [] (.castC 10 0 0 [.obj 15])
  let wrong := cast 1
  let right := cast 2
  (wrong.windows.map (·.state.cc.c.ps.s.stack) == [[], [(15, 0)]]) &&
    (right.windows.map (·.state.cc.c.ps.s.stack) == [[], [(20, 0), (15, 0)]])

#guard
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let game : Game := { objs := [], pls := List.replicate 12 player, fresh := 0 }
  let rules : Rules :=
    { table := ⟨12, by decide⟩, abil := fun _ => [], eff := fun _ => .prims 0 []
      cost := fun _ => ⟨{}, 0, 0, {}⟩, sorc := fun _ => false
      ab := fun _ => [], mab := fun _ => [], main := true }
  let base : FC := { pos := ⟨1, 0, .untap⟩
                     cc := { c := { pools := List.replicate 12 {}
                                    ps := { s := { g := game }, active := 0, holder := 0, passes := 0 } } } }
  let first := initialGame defaultOptions rules {} 0 base
  let clean := fun (state : ConcurrentGame) marker =>
    { state with windows := state.windows.map fun window =>
      if window.marker.number == marker then
        { window with state.pos.step := .cleanup, state.cc.c.ps.stepDone := true }
      else window }
  let advance := fun marker state =>
    advanceMarkedStep defaultOptions rules (fun _ => none) (fun _ => none)
      (fun _ => .graveyard) (fun _ => []) (fun _ _ => true) {} false (clean state marker) marker (.m .pass)
  let blocked := advance 1 first
  let reopened := advance 2 blocked
  let grant := fun player => { first with windows := first.windows.map fun window =>
    if window.marker.number == 1 then { window with state.cc.c.ps.s.g.xturns := [player] } else window }
  let immediate := advance 1 (grant 0)
  let deferred := advance 1 (grant 1)
  let extra := advance 2 deferred
  let normal := advance 1 extra
  let conceded := step defaultOptions rules (fun _ => none) (fun _ => none) (fun _ => .graveyard)
    (fun _ => []) (fun _ _ => true) {} first (.concede 4)
  let removed := advance 1 conceded
  (first.windows.map (·.marker.holder) == [0, 4, 8]) &&
    (blocked.windows.map (·.marker.takingTurn) == [false, true, true]) &&
    (reopened.windows.map (·.marker.holder) == [1, 5, 8]) &&
    (reopened.windows.map (·.marker.takingTurn) == [true, false, true]) &&
    (reopened.windows.head?.map (·.state.pos.step) == some .untap) &&
    (immediate.windows.head?.map (fun w => (w.marker.holder, w.state.turnNo)) == some (0, 2)) &&
    (deferred.deferredExtraTurns == [1]) &&
    (extra.windows.head?.map (fun w => (w.marker.holder, w.resumesOrdinaryTurn)) == some (1, true)) &&
    (normal.windows.head?.map (fun w => (w.marker.holder, w.resumesOrdinaryTurn)) == some (1, false)) &&
    (conceded.windows.map (fun w => (w.marker.holder, w.marker.removals)) == [(0, 1), (4, 0), (8, 0)]) &&
    (removed.windows.map (·.marker.number) == [2, 3])

example :
    let live : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
    let permanent (id player kind : Nat) : GO :=
      { owner := player, zone := .battlefield
        p := { id, ctrl := player, name := id, tough := 3, damage := 0, dt := false,
               legend := false, ctype := 2 ^ kind, creatureOrBattle := true, siege := kind == SB.CT.battle } }
    let game : Game :=
      { objs := [permanent 20 0 SB.CT.creature, permanent 21 6 SB.CT.creature,
                 permanent 22 1 SB.CT.battle, permanent 23 7 SB.CT.battle]
        pls := List.replicate 12 live, fresh := 24 }
    let window (number player : Nat) (attack : BattleAttack) : StackWindow :=
      { marker := ⟨number, player, true, 0⟩
        state := { pos := ⟨1, player, .damage⟩
                   cc := { c := { pools := [],
                                  ps := { s := { g := { game with atkB := [attack] } },
                                          active := player, holder := player, passes := 0 } } } } }
    let first := window 1 0 ⟨20, 0, 22, 1⟩
    let second := window 2 6 ⟨21, 6, 23, 7⟩
    let shared : ConcurrentGame := { game, windows := [first, second] }
    let board := gameInWindow game (loadWindow shared first)
    allAttackedBattleIds board = [22, 23] ∧
      allAttackedBattleIds { board with atkB := [] } = [23] := by
  decide

end CR.GrandMelee
