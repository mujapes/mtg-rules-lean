import CR.ExtStore
import CR.KwTrigGen
import CR.Venture
import CR.DungeonSba
import CR.GameLeaveAll
/-!
# 309 dungeons on the real loop (R107, GAPS 311 (a)) — a LEAF module

The venture state of each player lives in the game (Game.ext tag 24, rows [player, dungeon, room,
completed, optional command identity]; dungeon -1 = no dungeon card in the command zone). "Venture into the dungeon" (701.49)
is a generic effect of the loop (`ventureE`). A legal marker entry also logs the room event.
Reading the state back (`stOf`) gives exactly CR.Dng.venture (Venture.lean) for the venturing
player and leaves every other player's state alone.

* 309.2a/309.4a no dungeon in the command zone: choose one, marker on its topmost room
* 309.3   one dungeon per player in the command zone: the state is one (dungeon, room) or none;
          a venture that does not complete keeps the same dungeon
* 309.5/309.5a not on the bottommost room: the marker moves along one arrow
* 309.5b  on the bottommost room: that dungeon is removed (completed), then a new one starts
-/
namespace CR.DungeonLoop
open CR CR.Gm CR.GameValid CR.Ext CR.Dng

def dngTag : Nat := 24

def enc (pl : Nat) (s : Dng.St) : List Int :=
  match s.cur with
  | none => [(pl : Int), -1, 0, (s.completed : Int)]
  | some (d, r) => [(pl : Int), (d : Int), (r : Int), (s.completed : Int)]

def dec : List Int → Dng.St
  | _ :: d :: r :: c :: _ => { cur := if d < 0 then none else some (d.toNat, r.toNat), completed := c.toNat }
  | _ => { cur := none }

theorem dec_enc (pl : Nat) (s : Dng.St) : dec (enc pl s) = s := by
  cases s with
  | mk cur c =>
    cases cur with
    | none => simp [enc, dec]
    | some x => obtain ⟨d, r⟩ := x; simp [enc, dec]

private def withSource (pl : Nat) (s : Dng.St) (source : Nat) : List Int :=
  enc pl s ++ [(source : Int)]

private theorem withSource_head (pl : Nat) (s : Dng.St) (source : Nat) :
    (withSource pl s source).head? = some (pl : Int) := by
  unfold withSource enc
  split <;> rfl

private theorem dec_withSource (pl : Nat) (s : Dng.St) (source : Nat) :
    dec (withSource pl s source) = s := by
  obtain ⟨current, completed⟩ := s
  cases current with
  | none => simp [withSource, enc, dec]
  | some card => obtain ⟨d, r⟩ := card; simp [withSource, enc, dec]

def rowsOf (g : Game) (pl : Nat) : List (List Int) := (get g dngTag).filter (·.head? == some (pl : Int))

theorem rowsOf_put_self (g : Game) (pl : Nat) (row : List Int) (h : row.head? = some (pl : Int)) :
    rowsOf (put g dngTag row) pl = rowsOf g pl ++ [row] := by
  simp only [rowsOf, get_put, List.filter_append]; simp [h]

theorem rowsOf_put_other (g : Game) (q : Nat) (row : List Int) (h : (row.head? == some (q : Int)) = false) :
    rowsOf (put g dngTag row) q = rowsOf g q := by
  simp only [rowsOf, get_put, List.filter_append]; simp [h]

/-- a player's venture state in the game: the last record for that player -/
def stOf (g : Game) (pl : Nat) : Dng.St := match (rowsOf g pl).getLast? with
  | some row => dec row
  | none => { cur := none }

def dungeonRoomTag : Nat := 112

def roomEvent (player dungeon room : Nat) : Event :=
  .ext dungeonRoomTag [player, dungeon, room]

/-- The current command-zone identity. Older records use their dungeon key. -/
def dungeonSource (g : Game) (player dungeon : Nat) : Nat :=
  (((rowsOf g player).getLast?).bind (fun row => row[4]?)).map Int.toNat |>.getD dungeon

def opensDungeon (ds : Nat → Dungeon) (s : Dng.St) : Bool :=
  match s.cur with
  | none => true
  | some (d, r) => (ds d).exits r == []

def ventureSource (ds : Nat → Dungeon) (g : Game) (player pick : Nat) : Nat :=
  let current := stOf g player
  if opensDungeon ds current then g.fresh
  else dungeonSource g player ((current.cur.map Prod.fst).getD pick)

def roomEntryEvent (player dungeon room source : Nat) : Event :=
  .ext dungeonRoomTag [player, dungeon, room, source]

/-- 701.49: the player ventures (pick = chosen dungeon if one is needed, nxt = chosen room). -/
def ventureB (ds : Nat → Dungeon) (pl pick nxt : Nat) (g : Game) : Game :=
  let before := stOf g pl
  let after := venture ds pick nxt before
  let source := ventureSource ds g pl pick
  let recorded := put g dngTag (withSource pl after source)
  let events := if ventureOK ds nxt before then
    (after.cur.map (fun (d, r) => roomEntryEvent pl d r source)).toList
    else []
  { recorded with
    evs := g.evs ++ events
    fresh := g.fresh + (if opensDungeon ds before then 1 else 0) }

theorem ventureB_book (ds pl pick nxt) : BookOnly (ventureB ds pl pick nxt) :=
  fun _ => ⟨rfl, Nat.le_add_right _ _, rfl, rfl, rfl⟩

def ventureE (ds : Nat → Dungeon) (pl pick nxt : Nat) : EffI :=
  .gen (fun _ o => o) (ventureB ds pl pick nxt) (fun _ => kept_id) (ventureB_book ds pl pick nxt)

private def dungeonEntryAuthorization (player card : Nat) (install : Bool) : EffI :=
  let row : List Int := [(player : Int), (card : Int)]
  let update (g : Game) (tag : Nat) :=
    if tag = dungeonOutsideTag then
      if install then row :: g.ext tag else (g.ext tag).erase row
    else g.ext tag
  .book (fun g => { g with ext := update g }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

private def selectedDungeon (player dungeon : Nat) (zone : Zone) (o : GO) : Bool :=
  o.owner == player && o.p.name == dungeon && o.zone == zone &&
    o.p.ctype.testBit SB.CT.dungeon && !o.token && !o.copy && !o.emblem

private def recordDungeonOpening (ds : Nat → Dungeon) (player dungeon source : Nat) : EffI :=
  .book (fun g =>
    let before := stOf g player
    if before.cur.isNone && (objById g source).any (selectedDungeon player dungeon .command) then
      let after := venture ds dungeon 0 before
      let entered := put g dngTag (withSource player after source)
      { entered with evs := g.evs ++
          (after.cur.map (fun (d, r) => roomEntryEvent player d r source)).toList }
    else g) (fun g => by
      dsimp only
      split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- 309.2a: the selected dungeon moves from outside the game to command.
The first room trigger refers to that card's new identity. -/
def openDungeonCard (ds : Nat → Dungeon) (player dungeon card : Nat) : EffI :=
  .look (fun g => if liveP g player && (stOf g player).cur.isNone then 1 else 0) fun openRoom =>
    if openRoom = 1 then
      .seq (dungeonEntryAuthorization player card true)
        (.seq (.bind (.fromOut player
          (fun candidate => candidate.p.id == card && selectedDungeon player dungeon .outside candidate)
          .command) (recordDungeonOpening ds player dungeon))
          (dungeonEntryAuthorization player card false))
    else .prims 0 []

theorem openDungeonCard_already_inside (ds : Nat → Dungeon) (g : Game) (player dungeon card d room : Nat)
    (inside : (stOf g player).cur = some (d, room)) :
    (openDungeonCard ds player dungeon card).run g = g := by
  simp [openDungeonCard, inside, EffI.run, runPrims]

private def physicalDungeonExample : Game :=
  let dungeon : SB.Perm :=
    { id := 1, ctrl := 0, name := 5, tough := 0, damage := 0, dt := false,
      legend := false, ctype := 2 ^ SB.CT.dungeon }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  { objs := [], pls := [player], fresh := 2, outside := [{ zone := .outside, p := dungeon }] }

#guard
  let after := (EffI.fromOut 0 (fun _ => true) .command).run physicalDungeonExample
  after.objs.isEmpty && after.outside.length == 1

#guard
  let ds : Nat → Dungeon := fun _ => ⟨fun _ => []⟩
  let after := (openDungeonCard ds 0 5 1).run physicalDungeonExample
  after.outside.isEmpty && (objById after 2).any (selectedDungeon 0 5 .command) &&
    dungeonSource after 0 5 == 2 && after.evs.contains (roomEntryEvent 0 5 0 2) &&
    (after.ext dungeonOutsideTag).isEmpty &&
    (objById ((EffI.move 2 .hand).run after) 2).any (·.zone == .command) &&
    (findCast { after with fcast := [(0, 2, none)] } 0 2).isNone

theorem venture_source (ds : Nat → Dungeon) (player pick nxt dungeon : Nat) (g : Game) :
    dungeonSource ((ventureE ds player pick nxt).run g) player dungeon =
      ventureSource ds g player pick := by
  let source := ventureSource ds g player pick
  change dungeonSource (put g dngTag
    (withSource player (venture ds pick nxt (stOf g player)) source)) player dungeon = source
  generalize venture ds pick nxt (stOf g player) = after
  unfold dungeonSource
  rw [rowsOf_put_self _ _ _ (withSource_head _ _ _), List.getLast?_concat]
  obtain ⟨current, completed⟩ := after
  cases current with
  | none => simp [withSource, enc]
  | some card => obtain ⟨d, r⟩ := card; simp [withSource, enc]

theorem new_dungeon_source (ds : Nat → Dungeon) (player pick nxt : Nat) (g : Game)
    (opening : opensDungeon ds (stOf g player) = true) :
    let entered := (ventureE ds player pick nxt).run g
    dungeonSource entered player pick = g.fresh ∧ entered.fresh = g.fresh + 1 := by
  refine ⟨?_, ?_⟩
  · rw [venture_source]
    simp [ventureSource, opening]
  · simp [ventureE, EffI.run, genRun, ventureB, opening]

theorem continuing_dungeon_source (ds : Nat → Dungeon) (player pick nxt dungeon room : Nat)
    (g : Game) (inside : (stOf g player).cur = some (dungeon, room))
    (exits : (ds dungeon).exits room ≠ []) :
    dungeonSource ((ventureE ds player pick nxt).run g) player dungeon =
      dungeonSource g player dungeon := by
  rw [venture_source]
  simp [ventureSource, opensDungeon, inside, exits]

/-- THEOREM (701.49 on the loop): after the effect the player's state is exactly one venture step -/
theorem run_st (ds pl pick nxt) (g : Game) :
    stOf ((ventureE ds pl pick nxt).run g) pl = venture ds pick nxt (stOf g pl) := by
  show stOf { ventureB ds pl pick nxt g with objs := g.objs.map (fun o => o) } pl = _
  let source := ventureSource ds g pl pick
  change stOf (put g dngTag (withSource pl (venture ds pick nxt (stOf g pl)) source)) _ = _
  generalize venture ds pick nxt (stOf g pl) = after
  unfold stOf
  rw [rowsOf_put_self _ _ _ (withSource_head _ _ _), List.getLast?_concat]
  exact dec_withSource _ _ _

/-- THEOREM: venturing changes no other player's dungeon state -/
theorem run_other (ds pl pick nxt) (g : Game) (q : Nat) (hq : q ≠ pl) :
    stOf ((ventureE ds pl pick nxt).run g) q = stOf g q := by
  show stOf { ventureB ds pl pick nxt g with objs := g.objs.map (fun o => o) } q = _
  let source := ventureSource ds g pl pick
  have seat : ((withSource pl (venture ds pick nxt (stOf g pl)) source).head? == some (q : Int)) =
      false := by rw [withSource_head]; simp; omega
  change stOf (put g dngTag (withSource pl (venture ds pick nxt (stOf g pl)) source)) _ = _
  generalize venture ds pick nxt (stOf g pl) = after at seat ⊢
  unfold stOf
  rw [rowsOf_put_other _ _ _ seat]

/-- THEOREM: venturing is knowledge of the game only: no object changes -/
theorem run_objs (ds pl pick nxt) (g : Game) : ((ventureE ds pl pick nxt).run g).objs = g.objs := by
  show g.objs.map (fun o => o) = g.objs; simp

/-- THEOREM (309.2a, 309.4a): a player without a dungeon in the command zone who ventures puts the
chosen dungeon there with the venture marker on its topmost room -/
theorem run_start (ds pl pick nxt) (g : Game) (h : (stOf g pl).cur = none) :
    (stOf ((ventureE ds pl pick nxt).run g) pl).cur = some (pick, 0) := by
  rw [run_st]; exact start_top ds pick nxt _ h

/-- THEOREM (309.5, 309.5a): not on the bottommost room: the marker moves along an arrow to the
chosen room of the same dungeon -/
theorem run_arrow (ds pl pick nxt) (g : Game) (d r : Nat) (h : (stOf g pl).cur = some (d, r))
    (hx : (ds d).exits r ≠ []) (ok : ventureOK ds nxt (stOf g pl) = true) :
    (stOf ((ventureE ds pl pick nxt).run g) pl).cur = some (d, nxt) ∧ nxt ∈ (ds d).exits r := by
  rw [run_st]; exact follows_arrow ds pick nxt d r _ h hx ok

/-- THEOREM (309.5b): on the bottommost room: the dungeon is removed from the game (counted as
completed) and the chosen new dungeon starts at its topmost room -/
theorem run_bottom (ds pl pick nxt) (g : Game) (d r : Nat) (h : (stOf g pl).cur = some (d, r))
    (hx : (ds d).exits r = []) :
    (stOf ((ventureE ds pl pick nxt).run g) pl).completed = (stOf g pl).completed + 1 ∧
    (stOf ((ventureE ds pl pick nxt).run g) pl).cur = some (pick, 0) := by
  rw [run_st]; exact bottom_completes ds pick nxt d r _ h hx

/-- THEOREM (309.3): a player never has a second dungeon: while the marker is not on the bottommost
room, venturing keeps the same dungeon card whatever dungeon the player would choose -/
theorem run_one_dungeon (ds pl pick nxt) (g : Game) (d r : Nat) (h : (stOf g pl).cur = some (d, r))
    (hx : (ds d).exits r ≠ []) :
    ∃ r', (stOf ((ventureE ds pl pick nxt).run g) pl).cur = some (d, r') := by
  rw [run_st]
  by_cases edge : nxt ∈ (ds d).exits r
  · exact ⟨nxt, by simp [venture, h, hx, edge]⟩
  · exact ⟨r, by simp [venture, h, hx, edge]⟩

/-- An invalid room choice leaves the marker and room-event history alone. -/
theorem illegal_venture_room (ds : Nat → Dungeon) (player pick nxt : Nat) (g : Game)
    (illegal : ventureOK ds nxt (stOf g player) = false) :
    let entered := (ventureE ds player pick nxt).run g
    stOf entered player = stOf g player ∧ entered.evs = g.evs := by
  refine ⟨?_, by simp [ventureE, EffI.run, genRun, ventureB, illegal]⟩
  rw [run_st]
  cases room : (stOf g player).cur with
  | none => simp [ventureOK, room] at illegal
  | some pair =>
    obtain ⟨d, r⟩ := pair
    by_cases exit : (ds d).exits r = []
    · simp [ventureOK, room, exit] at illegal
    · have edge : nxt ∉ (ds d).exits r := by
        simpa [ventureOK, room, exit] using illegal
      simp [venture, room, exit, edge]

/-- 701.49d: ownership and quality are checked when the player starts a dungeon.
With a dungeon already in command, the marker follows the normal procedure.
At its bottom room, any owned dungeon may be chosen after completing the current one. -/
def ventureIntoLegal (ds : Nat → Dungeon) (owns : Nat → List Nat)
    (quality : Nat → Bool) (player pick : Nat) (g : Game) : Bool :=
  match (stOf g player).cur with
  | none => (owns player).contains pick && quality pick
  | some (d, r) => if (ds d).exits r = [] then (owns player).contains pick else true

/-- The dungeon catalogue lists the physical dungeons each player owns.
The current marker record determines which of those dungeons is in command. -/
def ventureInto (ds : Nat → Dungeon) (owns : Nat → List Nat) (quality : Nat → Bool)
    (player pick nxt : Nat) : EffI :=
  .look (fun g => if ventureIntoLegal ds owns quality player pick g then 1 else 0) fun legal =>
    if legal = 1 then ventureE ds player pick nxt else .prims 0 []

theorem ventureInto_start (ds : Nat → Dungeon) (owns : Nat → List Nat)
    (quality : Nat → Bool) (player pick nxt : Nat) (g : Game)
    (outside : (stOf g player).cur = none) :
    let entered := (ventureInto ds owns quality player pick nxt).run g
    if pick ∈ owns player ∧ quality pick = true then (stOf entered player).cur = some (pick, 0)
    else entered = g := by
  by_cases chosen : pick ∈ owns player ∧ quality pick = true
  · have opened := run_start ds player pick nxt g outside
    simpa [ventureInto, EffI.run, ventureIntoLegal, outside, chosen] using opened
  · simp [ventureInto, EffI.run, ventureIntoLegal, outside, chosen, runPrims]

theorem ventureInto_continue (ds : Nat → Dungeon) (owns : Nat → List Nat)
    (quality : Nat → Bool) (player pick nxt : Nat) (g : Game) (d r : Nat)
    (inside : (stOf g player).cur = some (d, r))
    (available : (ds d).exits r = [] → pick ∈ owns player) :
    (ventureInto ds owns quality player pick nxt).run g = (ventureE ds player pick nxt).run g := by
  by_cases bottom : (ds d).exits r = []
  · simp [ventureInto, EffI.run, ventureIntoLegal, inside, available bottom]
  · simp [ventureInto, EffI.run, ventureIntoLegal, inside, bottom]

/-! ## 309.4c: room abilities on the game loop -/

theorem venture_room_event (ds : Nat → Dungeon) (player pick nxt : Nat) (g : Game)
    (legal : ventureOK ds nxt (stOf g player) = true) (d r : Nat)
    (room : (venture ds pick nxt (stOf g player)).cur = some (d, r)) :
    ((ventureE ds player pick nxt).run g).evs = g.evs ++
      [roomEntryEvent player d r (ventureSource ds g player pick)] := by
  simp [ventureE, EffI.run, genRun, ventureB, legal, room]

/-- Each row matches the printed dungeon and room, with the current command-zone
identity as the source key. Historical events use the dungeon key. -/
def roomRow (dungeon room : Nat) : GV → Event → List (Nat × Nat) := fun _ event =>
  let accepts := fun tag player d r =>
    tag = dungeonRoomTag ∧ 0 ≤ (player : Int) ∧ d = (dungeon : Int) ∧ r = (room : Int)
  match event with
  | .ext tag [player, d, r, source] =>
    if accepts tag player d r ∧ 0 ≤ source then [(player.toNat, source.toNat)] else []
  | .ext tag [player, d, r] =>
    if accepts tag player d r then [(player.toNat, dungeon)] else []
  | _ => []

theorem roomRow_event (v : GV) (player dungeon room d r source : Nat) :
    roomRow d r v (roomEntryEvent player dungeon room source) =
      if d = dungeon ∧ r = room then [(player, source)] else [] := by
  by_cases hd : dungeon = d
  · subst d
    by_cases hr : room = r
    · subst r
      simp [roomRow, roomEntryEvent]
    · have hr' : r ≠ room := Ne.symm hr
      simp [roomRow, roomEntryEvent, Int.ofNat_inj, hr, hr']
  · have hd' : d ≠ dungeon := Ne.symm hd
    simp [roomRow, roomEntryEvent, Int.ofNat_inj, hd, hd']

/-- A successful entry is collected under the dungeon owner's control. -/
theorem room_trigger_waiting (ds : Nat → Dungeon) (player pick nxt : Nat) (g : Game)
    (legal : ventureOK ds nxt (stOf g player) = true) (d r j : Nat)
    (room : (venture ds pick nxt (stOf g player)).cur = some (d, r))
    (row : g.gT[j]? = some (roomRow d r)) :
    let entered := (ventureE ds player pick nxt).run g
    let source := ventureSource ds g player pick
    entered.evs = g.evs ++ [roomEntryEvent player d r source] ∧
      (⟨player, (source, gtKey j player source)⟩ : Waiting (Nat × Nat)) ∈
        gtFires entered (roomEntryEvent player d r source) := by
  refine ⟨venture_room_event ds player pick nxt g legal d r room, ?_⟩
  apply (KwTrigGen.gt_fires_iff _ _ _).mpr
  refine ⟨j, roomRow d r, row, (player, ventureSource ds g player pick), ?_, rfl⟩
  simp [roomRow_event]

def dungeonRoomRowsTag : Nat := 113

/-- Install the printed room effects in the same trigger table used by other
game events. Each table entry identifies the dungeon, room and printed effect. -/
def configureRooms (rules : Rules) (g : Game) (rooms : List (Nat × Nat × (Nat → EffI))) :
    Option (Rules × Game) :=
  let base := g.gT.length
  let roomEffect := fun key : Nat × Nat =>
    if isGT key && decide (base ≤ ktJ key) then
      match rooms[ktJ key - base]? with
      | some (_, _, effect) => effect (ktC key)
      | none => rules.eff key
    else rules.eff key
  if base + rooms.length ≤ 64 && rules.table.n ≤ 64 &&
      decide (rooms.map (fun (d, r, _) => (d, r))).Nodup then
    some ({ rules with eff := roomEffect },
      { g with
        gT := g.gT ++ rooms.map (fun (d, r, _) => roomRow d r)
        ext := fun tag => if tag = dungeonRoomRowsTag then
          g.ext tag ++ rooms.zipIdx.map (fun ((d, _, _), i) => [(base + i : Nat), d])
          else g.ext tag })
  else none

/-- A room ability with this dungeon as its source is waiting or on the stack. -/
def isDungeonRoomAbility (g : Game) (owner dungeon : Nat) (entry : Nat × Nat) : Bool :=
  isGT entry && ktC entry == owner && entry.1 == dungeonSource g owner dungeon &&
    (g.ext dungeonRoomRowsTag).contains [(ktJ entry : Int), dungeon]

def roomAbilityOutstanding (s : WG) (owner dungeon : Nat) : Bool :=
  s.stack.any (isDungeonRoomAbility s.g owner dungeon) ||
    s.pend.any (fun w => isDungeonRoomAbility s.g owner dungeon w.ab)

private def playerDungeonSba (ds : Nat → Dungeon) (s : WG) (g : Game) (player : Nat) : Game :=
  let before := stOf g player
  match before.cur with
  | some (d, _) =>
    let pending := roomAbilityOutstanding s player d
    if Dng.sbaApplies ds pending before then put g dngTag (enc player (Dng.sba ds pending before))
    else g
  | none => g

private theorem playerDungeonSba_frame (ds : Nat → Dungeon) (s : WG) (g : Game) (player : Nat) :
    (playerDungeonSba ds s g player).objs = g.objs ∧
      (playerDungeonSba ds s g player).fresh = g.fresh := by
  unfold playerDungeonSba
  dsimp only
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem playerDungeonSba_waits (ds : Nat → Dungeon) (s : WG) (g : Game) (player d r : Nat)
    (inside : (stOf g player).cur = some (d, r)) (pending : roomAbilityOutstanding s player d = true) :
    playerDungeonSba ds s g player = g := by
  simp [playerDungeonSba, Dng.sbaApplies, inside, pending]

theorem playerDungeonSba_completes (ds : Nat → Dungeon) (s : WG) (g : Game) (player d r : Nat)
    (inside : (stOf g player).cur = some (d, r)) (bottom : (ds d).exits r = [])
    (done : roomAbilityOutstanding s player d = false) :
    (stOf (playerDungeonSba ds s g player) player).cur = none ∧
      (stOf (playerDungeonSba ds s g player) player).completed = (stOf g player).completed + 1 := by
  simp only [playerDungeonSba, inside, done, Dng.sbaApplies, bottom, eq_self, decide_true,
    Bool.not_false, Bool.and_self, ite_true]
  have tailRow : (enc player (Dng.sba ds false (stOf g player))).head? = some (player : Int) := by
    unfold enc
    split <;> rfl
  have state : stOf (put g dngTag (enc player (Dng.sba ds false (stOf g player)))) player =
      Dng.sba ds false (stOf g player) := by
    generalize Dng.sba ds false (stOf g player) = latest at tailRow ⊢
    unfold stOf
    rw [rowsOf_put_self _ _ _ tailRow, List.getLast?_concat]
    exact dec_enc _ _
  rw [state]
  exact Dng.sba_completes ds _ d r inside bottom

/-- All dungeon completions use the same snapshot of waiting and stacked abilities. -/
def completeDungeons (ds : Nat → Dungeon) (s : WG) : Game :=
  (List.range s.g.pls.length).foldl (playerDungeonSba ds s) s.g

theorem completeDungeons_frame (ds : Nat → Dungeon) (s : WG) :
    (completeDungeons ds s).objs = s.g.objs ∧ (completeDungeons ds s).fresh = s.g.fresh := by
  have frame : ∀ (players : List Nat) (g : Game),
      (players.foldl (playerDungeonSba ds s) g).objs = g.objs ∧
        (players.foldl (playerDungeonSba ds s) g).fresh = g.fresh := by
    intro players
    induction players with
    | nil => intro g; simp
    | cons player rest ih =>
      intro g
      have previous := ih (playerDungeonSba ds s g player)
      have step := playerDungeonSba_frame ds s g player
      exact ⟨previous.1.trans step.1, previous.2.trans step.2⟩
  exact frame _ s.g

open CR.GameValidStack CR.GameValidAll CR.GameLeaveAll

def applyDungeonSba (ds : Nat → Dungeon) (s : FC) : FC :=
  { s with cc := { s.cc with c := setGame (completeDungeons ds s.cc.c.ps.s) s.cc.c } }

theorem applyDungeonSba_ok (ds : Nat → Dungeon) (s : FC) (h : FCOK s) :
    FCOK (applyDungeonSba ds s) := by
  let completed := completeDungeons ds s.cc.c.ps.s
  have frame := completeDungeons_frame ds s.cc.c.ps.s
  have ids : completed.objs.map (fun o => (o.p.id, o.zone)) =
      s.cc.c.ps.s.g.objs.map (fun o => (o.p.id, o.zone)) := congrArg _ frame.1
  have zones : completed.objs.map zt = s.cc.c.ps.s.g.objs.map zt := congrArg _ frame.1
  refine ⟨setGame_inv completed s.cc.c h.1 ids frame.2 zones, ?_, ?_⟩
  · exact v6_of_back s.cc.c.ps.s _ (keeps_of_map _ _ ids.symm) (fun _ entry _ => entry) h.2.1
  · simpa only [CombatOK, applyDungeonSba, setGame, onBfId, frame.1] using h.2.2

/-- 309.6 and 704.5t: at a priority boundary, inspect the waiting and stacked
room abilities before removing dungeons, then settle the resulting game state. -/
def dungeonPriority (ds : Nat → Dungeon) (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat)
    (dest : Nat → Zone) (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool)
    (X : RCtx) (s : FC) : FC :=
  if !s.cc.c.ps.stepDone && !waitF s && !needProt s && !gameOver R.table.n s &&
      (List.range s.cc.c.ps.s.g.pls.length).any (fun player =>
        match (stOf s.cc.c.ps.s.g player).cur with
        | some (d, _) => Dng.sbaApplies ds (roomAbilityOutstanding s.cc.c.ps.s player d)
            (stOf s.cc.c.ps.s.g player)
        | none => false) then
    annFC R ctr cpy dest tgt legal X (purgeFC R (applyDungeonSba ds s))
  else s

theorem dungeonPriority_ok (ds : Nat → Dungeon) (R ctr cpy dest tgt legal X) (s : FC)
    (h : FCOK s) (hp : FCPrio R.table.n s) (hs : Settled s) :
    FCOK (dungeonPriority ds R ctr cpy dest tgt legal X s) ∧
      FCPrio R.table.n (dungeonPriority ds R ctr cpy dest tgt legal X s) ∧
      Settled (dungeonPriority ds R ctr cpy dest tgt legal X s) := by
  unfold dungeonPriority
  split
  · have settled := purgeFC_all R _ (applyDungeonSba_ok ds s h) hp
    exact annFC_all R ctr cpy dest tgt legal X _ settled.1 settled.2.1 settled.2.2
  · exact ⟨h, hp, hs⟩

/-- Run dungeon completions after each input's announced triggers settle. -/
def dungeonRun (ds : Nat → Dungeon) (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat)
    (dest : Nat → Zone) (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool)
    (X : RCtx) (a : Bool) (inputs : List FIn) (s : FC) : FC :=
  inputs.foldl (fun current input => dungeonPriority ds R ctr cpy dest tgt legal X
    (lstep R ctr cpy dest tgt legal X a current input)) s

theorem dungeonRun_ok (ds : Nat → Dungeon) (R ctr cpy dest tgt legal X a)
    (inputs : List FIn) (s : FC) (h : FCOK s) (hp : FCPrio R.table.n s) (hs : Settled s) :
    FCOK (dungeonRun ds R ctr cpy dest tgt legal X a inputs s) ∧
      FCPrio R.table.n (dungeonRun ds R ctr cpy dest tgt legal X a inputs s) ∧
      Settled (dungeonRun ds R ctr cpy dest tgt legal X a inputs s) := by
  induction inputs generalizing s with
  | nil => exact ⟨h, hp, hs⟩
  | cons input rest ih =>
    have next := lstep_all R ctr cpy dest tgt legal X a s input h hp hs
    have completed := dungeonPriority_ok ds R ctr cpy dest tgt legal X _ next.1 next.2.1 next.2.2
    exact ih _ completed.1 completed.2.1 completed.2.2

end CR.DungeonLoop
