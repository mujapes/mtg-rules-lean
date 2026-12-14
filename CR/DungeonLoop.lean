import CR.ExtStore
import CR.KwTrigGen
import CR.Venture
import CR.DungeonSba
import CR.GameLeaveAll
/-!
# 309 dungeons on the real loop (R107, GAPS 311 (a)) — a LEAF module

The venture state of each player lives in the game (Game.ext tag 24, rows [player, dungeon, room,
completed]; dungeon -1 = no dungeon card in the command zone). "Venture into the dungeon" (701.49)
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
  | [_, d, r, c] => { cur := if d < 0 then none else some (d.toNat, r.toNat), completed := c.toNat }
  | _ => { cur := none }

theorem dec_enc (pl : Nat) (s : Dng.St) : dec (enc pl s) = s := by
  cases s with
  | mk cur c =>
    cases cur with
    | none => simp [enc, dec]
    | some x => obtain ⟨d, r⟩ := x; simp [enc, dec]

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

/-- 701.49: the player ventures (pick = chosen dungeon if one is needed, nxt = chosen room). -/
def ventureB (ds : Nat → Dungeon) (pl pick nxt : Nat) (g : Game) : Game :=
  let before := stOf g pl
  let after := venture ds pick nxt before
  let recorded := put g dngTag (enc pl after)
  let events := if ventureOK ds nxt before then
    (after.cur.map (fun (d, r) => roomEvent pl d r)).toList
    else []
  { recorded with evs := g.evs ++ events }

theorem ventureB_book (ds pl pick nxt) : BookOnly (ventureB ds pl pick nxt) := fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

def ventureE (ds : Nat → Dungeon) (pl pick nxt : Nat) : EffI :=
  .gen (fun _ o => o) (ventureB ds pl pick nxt) (fun _ => kept_id) (ventureB_book ds pl pick nxt)

/-- THEOREM (701.49 on the loop): after the effect the player's state is exactly one venture step -/
theorem run_st (ds pl pick nxt) (g : Game) :
    stOf ((ventureE ds pl pick nxt).run g) pl = venture ds pick nxt (stOf g pl) := by
  show stOf { ventureB ds pl pick nxt g with objs := g.objs.map (fun o => o) } pl = _
  have : (enc pl (venture ds pick nxt (stOf g pl))).head? = some (pl : Int) := by
    unfold enc; split <;> rfl
  show stOf (ventureB ds pl pick nxt g) pl = _
  change stOf (put g dngTag (enc pl (venture ds pick nxt (stOf g pl)))) _ = _
  generalize venture ds pick nxt (stOf g pl) = t at this ⊢
  unfold stOf; rw [rowsOf_put_self _ _ _ this, List.getLast?_concat]; exact dec_enc _ _

/-- THEOREM: venturing changes no other player's dungeon state -/
theorem run_other (ds pl pick nxt) (g : Game) (q : Nat) (hq : q ≠ pl) :
    stOf ((ventureE ds pl pick nxt).run g) q = stOf g q := by
  show stOf { ventureB ds pl pick nxt g with objs := g.objs.map (fun o => o) } q = _
  have : ((enc pl (venture ds pick nxt (stOf g pl))).head? == some (q : Int)) = false := by
    unfold enc; split <;> simp <;> omega
  show stOf (ventureB ds pl pick nxt g) q = _
  change stOf (put g dngTag (enc pl (venture ds pick nxt (stOf g pl)))) _ = _
  generalize venture ds pick nxt (stOf g pl) = t at this ⊢
  unfold stOf; rw [rowsOf_put_other _ _ _ this]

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
    ((ventureE ds player pick nxt).run g).evs = g.evs ++ [roomEvent player d r] := by
  simp [ventureE, EffI.run, genRun, ventureB, legal, room]

/-- A room's owner controls its triggered ability. Each row matches precisely
one dungeon and room, with the dungeon identifier as its source key. -/
def roomRow (dungeon room : Nat) : GV → Event → List (Nat × Nat) := fun _ event =>
  match event with
  | .ext tag [player, d, r] =>
    if tag = dungeonRoomTag ∧ 0 ≤ player ∧ d = dungeon ∧ r = room then
      [(player.toNat, dungeon)]
    else []
  | _ => []

theorem roomRow_event (v : GV) (player dungeon room d r : Nat) :
    roomRow d r v (roomEvent player dungeon room) =
      if d = dungeon ∧ r = room then [(player, dungeon)] else [] := by
  by_cases hd : dungeon = d
  · subst d
    by_cases hr : room = r
    · subst r
      simp [roomRow, roomEvent]
    · have hr' : r ≠ room := Ne.symm hr
      simp [roomRow, roomEvent, Int.ofNat_inj, hr, hr']
  · have hd' : d ≠ dungeon := Ne.symm hd
    simp [roomRow, roomEvent, Int.ofNat_inj, hd, hd']

/-- A successful entry is collected under the dungeon owner's control. -/
theorem room_trigger_waiting (ds : Nat → Dungeon) (player pick nxt : Nat) (g : Game)
    (legal : ventureOK ds nxt (stOf g player) = true) (d r j : Nat)
    (room : (venture ds pick nxt (stOf g player)).cur = some (d, r))
    (row : g.gT[j]? = some (roomRow d r)) :
    let entered := (ventureE ds player pick nxt).run g
    entered.evs = g.evs ++ [roomEvent player d r] ∧
      (⟨player, (d, gtKey j player d)⟩ : Waiting (Nat × Nat)) ∈
        gtFires entered (roomEvent player d r) := by
  refine ⟨venture_room_event ds player pick nxt g legal d r room, ?_⟩
  apply (KwTrigGen.gt_fires_iff _ _ _).mpr
  refine ⟨j, roomRow d r, row, (player, d), ?_, rfl⟩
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
  isGT entry && ktC entry == owner && entry.1 == dungeon &&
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
