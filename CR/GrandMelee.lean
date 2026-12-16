import CR.MultiR102

namespace CR.GrandMelee
open CR CR.Gm CR.MultiR102 CR.GameValidStack CR.GameValidAll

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

def stackControllers (g : Game) (window : StackWindow) : List Nat :=
  let state := window.state.cc.c.ps.s
  state.stack.filterMap fun entry =>
    if isSpell entry then
      ((objById g entry.1).filter (·.zone == .stack)).map (·.p.ctrl)
    else recordedAbilityController state entry

def availableStacks (g : Game) (player : Nat) (windows : List StackWindow) : List Nat :=
  (windows.filter fun window =>
    window.marker.takingTurn && !window.state.cc.c.ps.stepDone &&
      window.state.cc.c.ps.holder == player &&
        mayUseStack g player window.marker (stackControllers g window)).map (·.marker.number)

private def updateStackWindow (window : StackWindow) (priority : PS) (passed : List Nat) : StackWindow :=
  { window with state.cc.c.ps := priority, passed }

private def nextStackPriority (g : Game) (window : StackWindow) (previousSeat : Nat) : Option Nat :=
  let controllers := stackControllers g window
  (liveSeatsToLeft g.pls.length g previousSeat).find? fun player =>
    !window.passed.contains player && mayUseStack g player window.marker controllers

/-- Pass in one stack window. Only eligible seats vote in that window,
and each seat is counted once even if another stack changes eligibility. -/
def passStack (table : Table) (abil : GO → List GPat)
    (resolve : (Nat × Nat) → WG → WG) (g : Game) (player : Nat) (window : StackWindow) :
    Option StackWindow :=
  let priority := window.state.cc.c.ps
  let controllers := stackControllers g window
  if priority.stepDone || !window.marker.takingTurn || priority.holder != player ||
      !mayUseStack g player window.marker controllers then none
  else
    let priority := { priority with s.g := { g with apl := priority.active } }
    let passed := player :: window.passed
    let waiting := updateStackWindow window priority passed
    match nextStackPriority g waiting player with
    | some next => some (updateStackWindow window { priority with holder := next, passes := passed.length } passed)
    | none =>
      match priority.s.stack with
      | [] => some (updateStackWindow window { priority with passes := 0, stepDone := true } [])
      | _ :: _ =>
        let settled := resolveTop abil resolve table.n priority.active priority.s
        let fresh := updateStackWindow window { priority with s := settled, passes := 0 } []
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

def applyStackPass (table : Table) (abil : GO → List GPat)
    (resolve : (Nat × Nat) → WG → WG) (marker player : Nat) (state : ConcurrentGame) : ConcurrentGame :=
  match (state.windows.find? (·.marker.number == marker)).bind (passStack table abil resolve state.game player) with
  | none => state
  | some next =>
    { game := next.state.cc.c.ps.s.g
      windows := state.windows.map fun window =>
        if window.marker.number == marker then next else window }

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
    let result := applyStackPass table (fun _ => []) (fun entry s => leaveStack s entry.1 .graveyard) 1 3 shared
    ((objById result.game 11).map (·.zone) == some .graveyard) &&
      (result.windows.map (·.state.cc.c.ps.s.stack) == [[], [(99, 1)]]) &&
      (result.windows.map (·.state.cc.c.ps.holder) == [0, 3])

/-- A stack target identifies the exact window in which its spell or
ability was placed. A target outside the stacks imposes no stack constraint. -/
def targetStackNumbers (windows : List StackWindow) (stackTargets : List (Nat × Nat)) : List Nat :=
  stackTargets.flatMap fun entry =>
    (windows.filter fun window => window.state.cc.c.ps.s.stack.contains entry).map (·.marker.number)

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
    (onStack : entry ∈ window.state.cc.c.ps.s.stack)
    (selectedAllowed : chooseStack g player windows selected origin targets = true) :
    selected = window.marker.number := by
  have named : window.marker.number ∈ targetStackNumbers windows targets :=
    List.mem_flatMap.mpr ⟨entry, targeted, List.mem_map.mpr
      ⟨window, List.mem_filter.mpr ⟨present, List.contains_iff_mem.mpr onStack⟩, rfl⟩⟩
  exact (((legal_stack_choice _ _ _).mp selectedAllowed).2 _ (List.mem_append_right _ named)).symm

example :
    let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
    let game : Game := { objs := [], pls := List.replicate 12 player, fresh := 0 }
    let markers := initialMarkers game 10
    markers.map (·.holder) = [10, 2, 6] ∧
      let waiting : Marker := ⟨1, 11, false, 0⟩
      mayStart game [waiting, ⟨2, 2, true, 0⟩, ⟨3, 6, true, 0⟩] waiting = false ∧
      mayStart game [waiting, ⟨2, 3, true, 0⟩, ⟨3, 6, true, 0⟩] waiting = true := by
  decide

end CR.GrandMelee
