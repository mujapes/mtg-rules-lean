import CR.Pregame
import CR.CZDeck
import CR.RevealLoop
import CR.Sticker
import CR.GameMain
import CR.SpecialLater
import CR.OutsideGame
/-!
# W4: ONE pregame procedure for every variant (103, 800.6-7, 805.3, 808.4, 809.4, 903, 902, 904, 905)

`pregameV c s` is the machine's start of a game: the variant configuration `c` (who starts, starting
life, hand modifiers, free mulligan, commanders, conspiracies, sideboards, supplementary decks) on top
of the 103 procedure of CR/Pregame (shuffles, opening hands, London mulligans):
1. 103.1: the starting player: chosen by the 103.1 method (`c.start`, for team games the first player
   of the chosen team, 805.3/808.4), the archenemy instead (103.1b), then Power Play (103.1c) after it;
2. 103.2a-c/e: sideboard cards set aside outside the game, commanders put face up into the command
   zone, conspiracies (face down with hidden agenda) into the command zone;
3. 103.3a: the supplementary decks (planar, scheme, Attraction) are recorded in their shuffled order,
   face down in the command zone (the CZDeck record);
4. 103.4/119.1: starting life totals; 103.5: opening hands of 7 plus the vanguard hand modifier and
   mulligans (the first one free in multiplayer and Brawl, 103.5c/800.6);
5. 103.7: in Planechase the starting player turns the top card of their planar deck face up.
-/
namespace CR.PregameV
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.Pregame CR.CZDeck

/-- the game variant (for its starting life, 103.4) -/
inductive V where
  | normal | commander | brawl2 | brawlM | twoHG | archenemy (a : Nat) | vanguard
deriving DecidableEq

/-- 103.6: the chosen action for an eligible card in an opening hand. -/
inductive OpeningAction where
  | place (id : Nat)
  | reveal (id : Nat)

/-- An action a card allows before its player declares a mulligan or keep. -/
structure MulliganAction where
  legal : Game → Bool
  effect : EffI

structure StickerEntry where
  id : Nat
  kind : Int
  a : Int
  b : Int
  cost : Nat
  printedWord : String := ""

structure StickerSheet where
  id : Nat
  stickers : List StickerEntry

/-- The choice or random draw comes from the caller, as with shuffle inputs.
The pool is the declared collection in constructed play and the opened
product in limited play. -/
structure StickerSelection where
  constructed : Bool
  pool : List StickerSheet
  picks : List Nat

inductive SupplementaryEdit where
  | shuffle (seat : Nat) (order : List Nat)
  | cut (seat count : Nat)

/-- The prior result determines who is entitled to choose the starting
seat. For a first game, the mutually agreed method supplies that chooser. -/
inductive MatchStart where
  | firstGame (chooser : Nat)
  | afterLoss (loser : Nat)
  | afterDraw (previousChooser : Nat)

def MatchStart.chooser : MatchStart → Nat
  | .firstGame chooser => chooser
  | .afterLoss loser => loser
  | .afterDraw previousChooser => previousChooser

structure AgendaChoice where
  slot : Nat
  double : Bool
  names : List Nat

structure Cfg where
  ante : Bool := false              -- 407.2: use the first card of each supplied random deck order as ante
  anteOnly : GO → Bool := fun _ => false -- 407.3: printed ante-only cards
  v : V := .normal
  multi : Bool := false             -- a multiplayer game (800)
  start : Nat := 0                  -- 103.1 result of the random method (team games: first player of the chosen team, 805.3)
  matchStart : Option MatchStart := none
  startChoice : Nat → Nat := id -- chooser to the seat they selected
  power : Option Nat := none        -- 103.1c: the controller of Power Play (applies after 103.1)
  hmod : Nat → Int := fun _ => 0    -- 103.5a/313.6: vanguard hand modifier
  lmod : Nat → Int := fun _ => 0    -- 119.1b/313.7: vanguard life modifier
  cmdrs : List Nat := []            -- 103.2c: ids of the commanders (in the deck)
  side : List Nat := []             -- 103.2a: ids set aside as sideboard (outside the game)
  consp : List (Nat × Bool) := []   -- 103.2e: (id, hidden agenda?) conspiracies from the sideboard to the command zone
  agendaChoice : Nat → Option AgendaChoice := fun _ => none -- secret selection by conspiracy id
  legalAgendaName : Nat → Bool := fun _ => true -- card-name catalogue
  vang : List Nat := []             -- 902.4: each player's vanguard card, face up in the command zone
  plan : Nat → List Nat := fun _ => []     -- 103.3a: each seat's planar deck, shuffled order (top first)
  schemes : Nat → List Nat := fun _ => []  -- 103.3a: scheme decks
  attrs : Nat → List Nat := fun _ => []    -- 103.3a: Attraction decks
  supplementaryEdits : Nat → Nat → List SupplementaryEdit := fun _ _ => [] -- deck kind and owner
  stickerSelection : Nat → Option StickerSelection := fun _ => none
  companion : Nat → Option Nat := fun _ => none -- selected card outside the game, per owner
  companionLegal : List GO → GO → Bool := fun _ _ => false -- starting deck and candidate companion
  openingCards : Nat → List Nat := fun _ => [] -- 103.6: selected opening-hand card IDs
  openingLegal : Nat → Game → GO → Bool := fun _ _ _ => false -- 103.6: card permission, given the starting seat
  commanderArchenemy : Bool := false -- 904.13: use Commander Archenemy life and poison rules
  primarySeat : Nat → Option Nat := fun _ => none -- team ID to its rightmost seat (805.2)
  openingRank : Nat → Nat := id -- 805.3b: pregame order within each team
  mulliganRank : Nat → Nat → Option Nat := fun _ _ => none -- mulligan round and seat; defaults to openingRank
  mulliganActions : Nat → Nat → List MulliganAction := fun _ _ => [] -- seat and mulligan round
  openingAbil : GO → List GPat := fun _ => [] -- printed abilities checked on pregame actions
  openingActions : Nat → List OpeningAction := fun _ => [] -- actions in each player’s chosen order
  openingRevealLegal : Nat → Game → GO → Bool := fun _ _ _ => false

/-- 103.1, 103.1b, 103.1c: the starting player -/
def startOf (c : Cfg) : Nat :=
  match c.power with
  | some p => p
  | none => match c.v with
    | .archenemy a => a
    | _ => (c.matchStart.map fun result => c.startChoice result.chooser).getD c.start

private def configuredPrimarySeat (c : Cfg) (g : Game) (seat : Nat) : Option Nat := do
  let primary ← c.primarySeat (teamOf g seat)
  if primary < g.pls.length ∧ teamOf g primary = teamOf g seat then some primary else none

/-- Resolve the opening communal deck's owner from the starting team and seating. -/
def communalStartingOwner (c : Cfg) (g : Game) : Nat :=
  let seat := startOf c % g.pls.length
  if c.v == .twoHG && g.team.isSome then
    (configuredPrimarySeat c g seat).getD seat
  else seat

/-- 901.15a: communal deck construction checks the supplied game objects
by their printed English-name IDs and printed planar card types. -/
def sharedPlanarDeckLegal (g : Game) (players : Nat) (cards : List Nat) : Bool :=
  let objects := cards.filterMap (objById g)
  decide (min 40 (10 * players) ≤ objects.length) &&
    objects.length == cards.length &&
    objects.all (fun o => o.p.ctype.testBit SB.CT.plane || o.p.ctype.testBit SB.CT.phenomenon) &&
    decide ((objects.filter (fun o => o.p.ctype.testBit SB.CT.phenomenon)).length ≤ 2 * players) &&
    decide (objects.map (·.p.name)).Nodup

private def putInCommand (o : GO) : GO :=
  { o with zone := .command, p := { o.p with ctrl := o.owner, ts := 0 } }

/-- Prepare a valid communal planar deck for the ordinary pregame procedure. -/
def configureSharedPlanarDeck (c : Cfg) (g : Game) (slot : Nat) : Option (Cfg × Game) :=
  if slot < g.pls.length && sharedPlanarDeckLegal g g.pls.length (c.plan slot) then
    let controller := communalStartingOwner c g
    let objs := g.objs.map fun o =>
      if (c.plan slot).contains o.p.id then putInCommand { o with owner := controller } else o
    some ({ c with plan := fun player => if player = slot then c.plan slot else [] },
      withSharedPlanarDeck { g with objs := objs } slot)
  else none

theorem sharedPlanar_configured (c c' : Cfg) (g g' : Game) (slot : Nat)
    (h : configureSharedPlanarDeck c g slot = some (c', g')) :
    sharedPlanarDeckLegal g g.pls.length (c.plan slot) = true ∧
      c'.plan slot = c.plan slot ∧
      (∀ player, player ≠ slot → c'.plan player = []) ∧
      sharedPlanarSlot g' = some slot := by
  unfold configureSharedPlanarDeck at h
  split at h
  · rename_i good
    simp only [Bool.and_eq_true, decide_eq_true_eq] at good
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨good.2, by simp, ?_, ?_⟩
    · intro player other; simp [other]
    · simp [withSharedPlanarDeck, sharedPlanarSlot, good.1]
  · cases h

theorem communal_cards_in_command (c c' : Cfg) (g g' : Game) (slot : Nat)
    (h : configureSharedPlanarDeck c g slot = some (c', g'))
    (o : GO) (ho : o ∈ g.objs) (selected : o.p.id ∈ c.plan slot) :
    ∃ x ∈ g'.objs, x.p.id = o.p.id ∧ x.zone = .command := by
  unfold configureSharedPlanarDeck at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨putInCommand { o with owner := communalStartingOwner c g },
      List.mem_map.mpr ⟨o, ho, by simp [selected]⟩, rfl, rfl⟩
  · cases h

theorem communal_initial_owner (c c' : Cfg) (g g' : Game) (slot : Nat)
    (h : configureSharedPlanarDeck c g slot = some (c', g'))
    (o : GO) (ho : o ∈ g.objs) (selected : o.p.id ∈ c.plan slot) :
    ∃ x ∈ g'.objs, x.p.id = o.p.id ∧
      x.owner = communalStartingOwner c g ∧ x.p.ctrl = x.owner := by
  unfold configureSharedPlanarDeck at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨putInCommand { o with owner := communalStartingOwner c g },
      List.mem_map.mpr ⟨o, ho, by simp [selected]⟩, rfl, rfl, rfl⟩
  · cases h

/-- 103.4: the starting life total of the variant (two-player Brawl 25, multiplayer Brawl 30,
Commander 40, Two-Headed Giant team 30 (103.4a/119.1a), the archenemy 40 (103.4e), vanguard 20 plus the
life modifier (119.1b)), 20 otherwise -/
def life0 (c : Cfg) (pl : Nat) : Int :=
  match c.v with
  | .commander => 40
  | .brawl2 => 25
  | .brawlM => 30
  | .twoHG => 30
  | .archenemy a =>
    if c.commanderArchenemy then
      if pl == a || pl == (if a = 0 then 1 else 0) then 60 else 0
    else if pl = a then 40 else 20
  | .vanguard => 20 + c.lmod pl
  | .normal => 20

/-- 103.5a: the opening hand size -/
def handN (c : Cfg) (pl : Nat) : Nat := (7 + c.hmod pl).toNat

/-- 103.5c/800.6: the first mulligan is free in multiplayer and in any Brawl game -/
def freeMull (c : Cfg) : Bool :=
  match c.v with
  | .twoHG | .archenemy _ | .brawl2 | .brawlM => true
  | _ => c.multi

/-- cards put on the bottom after `m` mulligans (103.5, 103.5c) -/
def bottomN (c : Cfg) (m : Nat) : Nat := if freeMull c then m - 1 else m

/-- 103.5: stop after the last mulligan that would leave an empty opening
hand. A hand that starts empty has no mulligans. -/
def mullLimit (c : Cfg) (pl : Nat) : Nat :=
  if handN c pl = 0 then 0 else handN c pl + (if freeMull c then 1 else 0)

theorem bottomN_mullLimit (c : Cfg) (pl : Nat) :
    bottomN c (mullLimit c pl) = handN c pl := by
  cases hf : freeMull c <;> by_cases hz : handN c pl = 0 <;> simp [bottomN, mullLimit, hf, hz]

/-- draw k cards -/
def drawN (pl k : Nat) (g : Game) : Game := (List.range k).foldl (fun g _ => drawG pl g) g

/-- Return the hand before applying the shuffle permutation of the entire
library, then draw the new hand. -/
def mullRedraw (c : Cfg) (pl : Nat) (order : List Nat) (g : Game) : Game :=
  drawN pl (handN c pl) (shuffle pl order (toLibAll pl (handIds pl g) g))

/-- 103.5b: check each requested action against the current hand and game. -/
def runMulliganActions (c : Cfg) (pl round : Nat) (g : Game) : Game :=
  (c.mulliganActions pl round).foldl (fun state action =>
    if action.legal state then action.effect.run state else state) g

/-- London mulligan with the variant's count. Each declaration can follow
the permitted pre-declaration actions, including a choice to keep. -/
def mullsV (c : Cfg) (pl : Nat) (requested : List (List Nat)) (bot : List Nat) (g : Game) : Game :=
  let shs := requested.take (mullLimit c pl)
  let g1 := shs.zipIdx.foldl (fun state row =>
    mullRedraw c pl row.1 (runMulliganActions c pl row.2 state)) g
  let kept := if shs.length < mullLimit c pl then runMulliganActions c pl shs.length g1 else g1
  if shs = [] then kept
  else bottomNew pl kept.fresh (toLibAll pl (bot.take (bottomN c shs.length)) kept)

def conspiracyFromSideboard (c : Cfg) (o : GO) : Bool :=
  (o.zone == .outside || (o.zone == .library && c.side.contains o.p.id)) &&
    o.p.ctype.testBit SB.CT.conspiracy && c.consp.any (·.1 == o.p.id)

/-- Plane, phenomenon, and scheme cards start in command when selected
for their owner's supplementary deck. -/
def supplementaryInCommand (c : Cfg) (o : GO) : Bool :=
  ((o.p.ctype.testBit SB.CT.plane || o.p.ctype.testBit SB.CT.phenomenon) &&
    (c.plan o.owner).contains o.p.id) ||
  (o.p.ctype.testBit SB.CT.scheme && (c.schemes o.owner).contains o.p.id)

/-- 718.2: selected Attraction cards join the owner's separate command-zone deck. -/
def attractionInCommand (c : Cfg) (o : GO) : Bool :=
  attractionCard o && (c.attrs o.owner).contains o.p.id

def startsInCommand (c : Cfg) (o : GO) : Bool :=
  !o.p.ctype.testBit SB.CT.dungeon &&
    (conspiracyFromSideboard c o || c.vang.contains o.p.id || supplementaryInCommand c o ||
      attractionInCommand c o)

private def sameCard (a b : GO) : Bool := a.p.id == b.p.id && a.owner == b.owner

/-- 103.2a, 309.2 and 400.11: set aside sideboard and dungeon cards.
Bring selected variant cards into the setup's command-zone collection. -/
def setupSideboard (c : Cfg) (g : Game) : Game :=
  let aside := fun o : GO =>
    o.p.ctype.testBit SB.CT.dungeon ||
      ((o.zone == .outside || (c.side.contains o.p.id && o.zone == .library)) && !startsInCommand c o)
  let cards := g.objs.filter aside
  let command := g.outside.filter (fun o => startsInCommand c o && !g.objs.any (sameCard o))
  { g with
    objs := (g.objs.filter (fun o => !aside o)).map (fun o =>
      if conspiracyFromSideboard c o then { o with zone := .outside } else o) ++ command
    outside := g.outside.filter (fun o => !(startsInCommand c o || cards.any (sameCard o))) ++
      cards.map (fun o => { o with zone := .outside }) }

theorem sideboard_card_outside (c : Cfg) (g : Game) (o : GO)
    (ho : o ∈ g.objs) (hs : c.side.contains o.p.id = true) (hl : o.zone = .library)
    (hc : startsInCommand c o = false) :
    { o with zone := .outside } ∈ (setupSideboard c g).outside := by
  unfold setupSideboard
  apply List.mem_append_right
  apply List.mem_map.mpr
  exact ⟨o, List.mem_filter.mpr ⟨ho, by simp [List.contains_iff_mem.mp hs, hl, hc]⟩, rfl⟩

/-- 309.2: a dungeon card starts outside the game. Its type keeps it
out of both the main deck and the selected command-zone decks. -/
theorem setupDungeonCard_outside (c : Cfg) (g : Game) (o : GO)
    (member : o ∈ g.objs) (dungeon : o.p.ctype.testBit SB.CT.dungeon = true) :
    { o with zone := .outside } ∈ (setupSideboard c g).outside := by
  unfold setupSideboard
  apply List.mem_append_right
  apply List.mem_map_of_mem
  exact List.mem_filter.mpr ⟨member, by simp [dungeon]⟩

theorem setupDungeonCard_not_command (c : Cfg) (o : GO)
    (dungeon : o.p.ctype.testBit SB.CT.dungeon = true) :
    startsInCommand c o = false := by simp [startsInCommand, dungeon]

/-- 103.2b / 702.139a: stored rows are [owner, revealed card id]. -/
def companionTag : Nat := 94

/-- 702.139b: starting-deck conditions see that player's library after
sideboarding, before the commander leaves it. -/
def companionDeck (g : Game) (player : Nat) : List GO :=
  g.objs.filter (fun o => o.owner == player && o.zone == .library)

def commanderStartingNames (c : Cfg) (name : GO → Nat) (before : Game) (player : Nat) : List Nat :=
  (companionDeck (setupSideboard c before) player).map name

/-- A Commander companion's pregame declaration must also respect the
printed identities of the commanders and its own starting deck. -/
def withCommanderCompanionDeck (c : Cfg) (name identity : GO → Nat) : Cfg :=
  { c with companionLegal := fun deck card =>
    let commanders := deck.filter (fun o => c.cmdrs.contains o.p.id)
    let colors := commanders.foldl (fun current o => current ||| identity o) 0
    c.companionLegal deck card && !commanders.isEmpty &&
      CardWords.isCard card && !(deck.any (fun o => name o == name card)) &&
      (identity card &&& colors) == identity card }

theorem companionDeck_mem (g : Game) (player : Nat) (o : GO) :
    o ∈ companionDeck g player ↔ o ∈ g.objs ∧ o.owner = player ∧ o.zone = .library := by
  simp [companionDeck, and_assoc, beq_iff_eq]

def companionPick (c : Cfg) (g : Game) (pl : Nat) : Option Nat :=
  (c.companion pl).filter (fun id => g.outside.any (fun card =>
    card.p.id == id && card.owner == pl && card.zone == .outside && c.companionLegal (companionDeck g pl) card))

def companionFor (g : Game) (pl : Nat) : Option Nat :=
  ((g.ext companionTag).filterMap (fun
    | [owner, id] => some (owner.toNat, id.toNat)
    | _ => none)).lookup pl

/-- Validate each player's single declaration before moving their commander
out of the starting deck. Revealing a companion leaves it outside the game. -/
def setupCompanions (c : Cfg) (n : Nat) (g : Game) : Game :=
  let chosen := (List.range n).filterMap fun pl => (companionPick c g pl).map (pl, ·)
  { g with ext := fun tag =>
      if tag = companionTag then chosen.map (fun (pl, id) => [(pl : Int), (id : Int)]) else g.ext tag
           rvl := g.rvl ++ chosen.map (fun row => (row.2, none)) }

theorem setupCompanions_stays_outside (c : Cfg) (n : Nat) (g : Game) :
    (setupCompanions c n g).outside = g.outside := rfl

theorem setupCompanions_recorded (c : Cfg) (n : Nat) (g : Game) (pl id : Nat)
    (hn : pl < n) (h : companionPick c g pl = some id) :
    [(pl : Int), (id : Int)] ∈ (setupCompanions c n g).ext companionTag := by
  simp only [setupCompanions, ite_true, List.mem_map]
  exact ⟨(pl, id), List.mem_filterMap.mpr ⟨pl, List.mem_range.mpr hn, by simp [h]⟩, rfl⟩

/-- 116.2g: each row identifies a player who has taken their companion action. -/
def companionUsedTag : Nat := 100

def companionAvailable (g : Game) (player : Nat) : Option Nat := do
  if (g.ext companionUsedTag).contains [(player : Int)] then none else
    let id ← companionFor g player
    let (card, _) ← pickOut player (fun card => card.p.id == id) g.outside
    if card.zone == .outside then some id else none

/-- Pay {3} during the owner's main phase to put the declared companion
from outside the game into their hand. Priority and empty stack are checked by the loop. -/
def companionActionFor (seats : Nat) (available : Game → Nat → Option Nat) : SAct where
  ok := fun pos g pl => pl < seats && (pos.step == .main1 || pos.step == .main2) &&
    seatAllowed g pos.active pl && (available g pl).isSome
  se := true
  fee := fun _ _ _ => some { colored := {}, generic := 3 }
  takeOutside := fun pl g => if pl < seats then available g pl else none
  e := fun pl g tag => if tag = companionUsedTag then [(pl : Int)] :: g.ext tag else g.ext tag

abbrev companionAction (seats : Nat) : SAct := companionActionFor seats companionAvailable

/-- 702.139d and 903.11a: the special action is an explicit permission
to enter a Commander game. Check starting-deck names, current ownership,
and color identity when the action is attempted. -/
def commanderCompanionAvailable (startingNames : Nat → List Nat) (name identity : GO → Nat)
    (commanderIdentity : Nat → Nat) (g : Game) (player : Nat) : Option Nat := do
  let id ← companionAvailable g player
  let (card, _) ← pickOut player (fun candidate => candidate.p.id == id) g.outside
  if OutsideGame.commanderImportLegal (startingNames player) name identity commanderIdentity g player card
    then some id else none

def withCommanderCompanionAction (rules : Rules) (key : Nat) (startingNames : Nat → List Nat)
    (name identity : GO → Nat) (commanderIdentity : Nat → Nat) : Rules :=
  let action := companionActionFor rules.table.n
    (commanderCompanionAvailable startingNames name identity commanderIdentity)
  { rules with sa := fun index => if index = key then action else rules.sa index }

theorem companionActionFor_seat (seats player id : Nat) (available : Game → Nat → Option Nat)
    (g : Game) (h : (companionActionFor seats available).takeOutside player g = some id) : player < seats := by
  by_cases seated : player < seats
  · exact seated
  · simp [companionActionFor, seated] at h

theorem withCommanderCompanionAction_ok (rules : Rules) (key : Nat) (startingNames : Nat → List Nat)
    (name identity : GO → Nat) (commanderIdentity : Nat → Nat)
    (h : SeatOK.RulesOK rules.table.n rules) :
    SeatOK.RulesOK rules.table.n
      (withCommanderCompanionAction rules key startingNames name identity commanderIdentity) := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, Nat.le_refl _⟩
  intro action player g id htake
  by_cases selected : action = key
  · exact companionActionFor_seat rules.table.n player id _ g
      (by simpa [withCommanderCompanionAction, selected] using htake)
  · exact h.2.2.2.2.1 action player g id (by simpa [withCommanderCompanionAction, selected] using htake)

private def commanderCompanionExample (color : Nat) (duplicate : Bool) : Game :=
  let printed (id name colors : Nat) : SB.Perm :=
    { id := id, ctrl := 0, tough := 2, damage := 0, dt := false, legend := false,
      name := name, color := colors }
  let general : GO := { zone := .command, cmdr := some 1, p := printed 1 1 1 }
  let repeated : GO := { zone := .graveyard, p := printed 3 2 1 }
  { objs := general :: (if duplicate then [repeated] else [])
    pls := [], fresh := 4
    outside := [{ zone := .outside, p := printed 2 2 color }]
    ext := fun tag => if tag = companionTag then [[0, 2]] else [] }

example :
    commanderCompanionAvailable (fun _ => []) (·.p.name) (·.p.color) (fun _ => 1)
      (commanderCompanionExample 1 false) 0 = some 2 := by decide

example :
    commanderCompanionAvailable (fun _ => [2]) (·.p.name) (·.p.color) (fun _ => 1)
      (commanderCompanionExample 1 false) 0 = none := by decide

example :
    commanderCompanionAvailable (fun _ => []) (·.p.name) (·.p.color) (fun _ => 1)
      (commanderCompanionExample 1 true) 0 = none := by decide

example :
    commanderCompanionAvailable (fun _ => []) (·.p.name) (·.p.color) (fun _ => 1)
      (commanderCompanionExample 2 false) 0 = none := by decide

def withCompanionAction (rules : Rules) (key : Nat) : Rules :=
  { rules with sa := fun action => if action = key then companionAction rules.table.n else rules.sa action }

theorem companionAction_seat (seats player id : Nat) (g : Game)
    (h : (companionAction seats).takeOutside player g = some id) : player < seats := by
  by_cases hn : player < seats
  · exact hn
  · simp [companionAction, companionActionFor, hn] at h

theorem withCompanionAction_ok (rules : Rules) (key : Nat)
    (h : SeatOK.RulesOK rules.table.n rules) :
    SeatOK.RulesOK rules.table.n (withCompanionAction rules key) := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, Nat.le_refl _⟩
  intro action player g id htake
  by_cases he : action = key
  · exact companionAction_seat rules.table.n player id g (by simpa [withCompanionAction, he] using htake)
  · exact h.2.2.2.2.1 action player g id (by simpa [withCompanionAction, he] using htake)

theorem companionAction_once (seats : Nat) (pos : TurnPos) (c : CS) (player : Nat) :
    companionAvailable (specialActionApply (companionAction seats) pos c player).ps.s.g player = none := by
  have marked : (specialActionApply (companionAction seats) pos c player).ps.s.g.ext =
      (specialActionBase (companionAction seats) pos c player).ps.s.g.ext := by
    unfold specialActionApply addSpecialActionDelays specialActionMove
    dsimp only
    split
    · rename_i id htake
      rcases bringOut_cases (specialActionBase (companionAction seats) pos c player).ps.s.g player
        (fun card => card.p.id == id) .hand with he | ⟨card, rest, _, _, _, _, he⟩ <;>
        change (bringOut _ player _ .hand).ext = _ <;> rw [he] <;> rfl
    · rfl
  unfold companionAvailable
  rw [marked]
  simp [specialActionBase, specialActionAt, SAct.run, companionAction, companionActionFor, setGame]

theorem companionAction_timing (seats : Nat) (pos : TurnPos) (c : CS) (player : Nat) :
    specialActionReady (companionAction seats) pos c player = true ↔
      seatAllowed c.ps.s.g c.ps.holder player = true ∧ player < seats ∧
      (pos.step = .main1 ∨ pos.step = .main2) ∧ seatAllowed c.ps.s.g pos.active player = true ∧
      (companionAvailable c.ps.s.g player).isSome = true ∧ c.ps.s.stack = [] ∧
      (payS c player { colored := {}, generic := 3 }).isSome = true := by
  simp [specialActionReady, companionAction, companionActionFor, and_assoc, beq_iff_eq]

theorem companionAction_moves (seats player id : Nat) (pos : TurnPos) (c : CS)
    (card : GO) (rest : List GO)
    (hseat : player < seats) (havailable : companionAvailable c.ps.s.g player = some id)
    (hpick : pickOut player (fun card => card.p.id == id && !card.p.ctype.testBit SB.CT.dungeon)
      c.ps.s.g.outside = some (card, rest)) :
    let after := (specialActionApply (companionAction seats) pos c player).ps.s.g
    after.outside = rest ∧ newOut card player .hand c.ps.s.g.fresh ∈ after.objs ∧
    after.evs = c.ps.s.g.evs ++ [.zone card.p.id c.ps.s.g.fresh .outside .hand] := by
  have hnbf (o : GO) : nbf .hand o = true := rfl
  have allowed (g : Game) (o : GO) :
      dungeonOutsideAllowed g player .hand o = !o.p.ctype.testBit SB.CT.dungeon := by
    simp [dungeonOutsideAllowed, show (Zone.hand == Zone.command) = false from rfl]
  simp [specialActionApply, addSpecialActionDelays, specialActionMove, specialActionBase, specialActionAt, SAct.run, companionAction, companionActionFor,
    setGame, bringOut, finishOutsideEntry, hnbf, allowed, hseat, havailable, hpick]

theorem companionAction_taken (R ctr cpy dest tgt legal X active) (s : FC) (pl key : Nat)
    (hr : R.sa key = companionAction R.table.n) (hd : s.cc.c.ps.stepDone = false)
    (hok : specialActionReady (companionAction R.table.n) s.pos s.cc.c pl = true) :
    fcstep R ctr cpy dest tgt legal X active s (.sa pl key) =
      { s with cc := fcRound R ctr cpy dest tgt legal X s.pos.active s.cc
                     { s.cc with c := specialActionApply (companionAction R.table.n) s.pos s.cc.c pl } } := by
  rw [SpecialLater.sa_step R ctr cpy dest tgt legal X active s pl key hd]
  unfold SpecialLater.saRes
  rw [hr, if_pos hok]

@[simp] def agendaTag : Nat := 226

/-- 702.106a/f: each configured name must be in the card catalogue
and a double agenda supplies two different names. -/
def agendaChoiceLegal (c : Cfg) (choice : AgendaChoice) : Bool :=
  choice.names.length == (if choice.double then 2 else 1) &&
    decide choice.names.Nodup && choice.names.all c.legalAgendaName

theorem doubleAgenda_distinct (c : Cfg) (choice : AgendaChoice)
    (double : choice.double = true) (legal : agendaChoiceLegal c choice = true) :
    choice.names.length = 2 ∧ choice.names.Nodup := by
  simp [agendaChoiceLegal, double, Bool.and_eq_true] at legal
  exact legal.1

private def pregameAgendaChoices (c : Cfg) (hidden : List GO) : List (GO × AgendaChoice) :=
  hidden.filterMap fun card => do
    let choice ← c.agendaChoice card.p.id
    if startsInCommand c card && agendaChoiceLegal c choice then some (card, choice) else none

private def storeAgenda (links : Linked.Ledger) (entry : GO × AgendaChoice) : Linked.Ledger :=
  let (card, choice) := entry
  let pair := Linked.Pair.printed choice.slot
  let other := links.filter (fun row => !(row.obj == card.p.id && row.pair == pair))
  choice.names.foldl (fun acc name => Linked.record acc card.p.id pair name) other

/-- Put selected variant cards into command. Hidden agendas
receive face-down records only when the chosen card is present. -/
def commandSetup (c : Cfg) (g : Game) : Game :=
  let hidden := g.objs.filter (fun o =>
    conspiracyFromSideboard c o && c.consp.any (fun pick => pick.1 == o.p.id && pick.2))
  let agendas := pregameAgendaChoices c hidden
  { g with
    objs := g.objs.map (fun o => if startsInCommand c o then
      { o with zone := .command, p := { o.p with ctrl := o.owner, ts := 0 } } else o)
    down := g.down ++ hidden.map (fun o => fdRow o.p.id)
    dlook := g.dlook ++ hidden.map (fun o => (o.owner, o.p.id))
    links := agendas.foldl storeAgenda g.links
    ext := fun tag => if tag == agendaTag then
      (agendas.map fun (card, choice) =>
        [Int.ofNat card.p.id, Int.ofNat card.owner, Int.ofNat card.p.name, Int.ofNat choice.slot]) ++
        (g.ext tag).filter (fun row => !(agendas.any fun entry => row.head? == some (Int.ofNat entry.1.p.id)))
      else g.ext tag }

private def agendaRecord (g : Game) (id : Nat) : Option (Nat × Nat × Nat) :=
  (g.ext agendaTag).findSome? fun
    | [.ofNat card, .ofNat player, .ofNat face, .ofNat slot] =>
      if card == id then some (player, face, slot) else none
    | _ => none

theorem commandSetup_agenda_single (c : Cfg) (g : Game) (card : GO) (choice : AgendaChoice)
    (hidden : g.objs.filter (fun o =>
      conspiracyFromSideboard c o && c.consp.any (fun pick => pick.1 == o.p.id && pick.2)) = [card])
    (enters : startsInCommand c card = true)
    (selected : c.agendaChoice card.p.id = some choice) (legal : agendaChoiceLegal c choice = true) :
    agendaRecord (commandSetup c g) card.p.id = some (card.owner, card.p.name, choice.slot) := by
  simp [agendaRecord, commandSetup, hidden, pregameAgendaChoices, enters, selected, legal]

/-- 607.2d / 702.106d: read the printed pair on this conspiracy. -/
def agendaNames (g : Game) (id : Nat) : List Nat :=
  ((agendaRecord g id).map (fun entry => Linked.refs g.links id (.printed entry.2.2))).getD []

theorem agendaNames_recorded (g : Game) (id controller face slot : Nat)
    (record : agendaRecord g id = some (controller, face, slot)) :
    agendaNames g id = Linked.refs g.links id (.printed slot) := by
  simp [agendaNames, record]

/-- 702.106c/e/f: a viewer can see a hidden agenda they control.
The name and all choices become public when it turns face up, its
controller leaves, or the game reaches a terminal state. -/
def visibleAgenda (viewer id : Nat) (state : FC) : Option (Nat × List Nat) := do
  let g := state.cc.c.ps.s.g
  let (originalController, face, slot) ← agendaRecord g id
  let card := (objById g id).filter (·.zone == .command)
  let controller := (card.map (ctlLive g)).getD originalController
  if gameOver g.pls.length state || !liveP g controller || viewer == controller ||
      (card.isSome && !downNow g id) then
    some (face, Linked.refs g.links id (.printed slot))
  else none

/-- Enumerate the agenda disclosures available to a viewer, including
those whose cards have already left the game. -/
def visibleAgendas (viewer : Nat) (state : FC) : List (Nat × Nat × List Nat) :=
  (state.cc.c.ps.s.g.ext agendaTag).filterMap fun row => do
    let .ofNat id ← row.head? | none
    let (face, names) ← visibleAgenda viewer id state
    some (id, face, names)

theorem visibleAgenda_faceUp (viewer id controller face slot : Nat) (state : FC) (card : GO)
    (record : agendaRecord state.cc.c.ps.s.g id = some (controller, face, slot))
    (present : objById state.cc.c.ps.s.g id = some card)
    (zone : card.zone = .command) (faceUp : downNow state.cc.c.ps.s.g id = false) :
    visibleAgenda viewer id state = some (face, Linked.refs state.cc.c.ps.s.g.links id (.printed slot)) := by
  simp [visibleAgenda, record, present, zone, faceUp]

theorem visibleAgenda_hidden (viewer id controller face slot : Nat) (state : FC) (card : GO)
    (record : agendaRecord state.cc.c.ps.s.g id = some (controller, face, slot))
    (present : objById state.cc.c.ps.s.g id = some card)
    (zone : card.zone = .command) (faceDown : downNow state.cc.c.ps.s.g id = true)
    (playing : gameOver state.cc.c.ps.s.g.pls.length state = false)
    (live : liveP state.cc.c.ps.s.g (ctlLive state.cc.c.ps.s.g card) = true)
    (other : viewer ≠ ctlLive state.cc.c.ps.s.g card) :
    visibleAgenda viewer id state = none := by
  simp [visibleAgenda, record, present, Option.filter, zone, faceDown, playing, live, other]

theorem visibleAgenda_ended (viewer id originalController face slot : Nat) (state : FC)
    (ended : gameOver state.cc.c.ps.s.g.pls.length state = true)
    (record : agendaRecord state.cc.c.ps.s.g id = some (originalController, face, slot)) :
    visibleAgenda viewer id state =
      some (face, Linked.refs state.cc.c.ps.s.g.links id (.printed slot)) := by
  simp [visibleAgenda, ended, record]


/-- 314.5: a selected scheme starts in the command zone owned and
controlled by the player whose supplementary deck contains it. -/
theorem commandSetup_scheme_owner (c : Cfg) (g : Game) (o : GO)
    (present : o ∈ g.objs) (scheme : o.p.ctype.testBit SB.CT.scheme = true)
    (selected : o.p.id ∈ c.schemes o.owner) (notDungeon : o.p.ctype.testBit SB.CT.dungeon = false) :
    { o with zone := .command, p := { o.p with ctrl := o.owner, ts := 0 } } ∈ (commandSetup c g).objs := by
  apply List.mem_map.mpr
  exact ⟨o, present, by simp [startsInCommand, supplementaryInCommand, scheme, selected, notDungeon]⟩

theorem visibleAgenda_departed (viewer id controller face slot : Nat) (state : FC)
    (record : agendaRecord state.cc.c.ps.s.g id = some (controller, face, slot))
    (gone : objById state.cc.c.ps.s.g id = none)
    (left : liveP state.cc.c.ps.s.g controller = false) :
    visibleAgenda viewer id state =
      some (face, Linked.refs state.cc.c.ps.s.g.links id (.printed slot)) := by
  simp [visibleAgenda, record, gone, left]

/-- Move the selected commander from the library to command face up and retain or establish its designation. -/
def setupCommander (g : Game) (id : Nat) : Game :=
  let moved := moveFirst (fun o => o.p.id == id && o.zone == .library) .command g
  if moved.fresh = g.fresh then moved
  else { moved with
    objs := moved.objs.map fun o =>
      if o.p.id == g.fresh && o.zone == .command then
        { o with cmdr := some (o.cmdr.getD id) }
      else o
    down := moved.down.filter (fun row => row.1 != id && row.1 != g.fresh)
    dlook := moved.dlook.filter (fun row => row.2 != id && row.2 != g.fresh)
    ext := (ReplGame.markCommanderFormat moved).ext }

/-- 103.2d / 123.2: reject duplicate or unavailable sheet IDs and
enforce the format's sheet counts. -/
def selectedStickerSheets (choice : StickerSelection) : List StickerSheet :=
  let ids := choice.pool.map (·.id)
  let validCount := if choice.constructed then
    decide (10 ≤ ids.length) && choice.picks.length == 3
    else decide (choice.picks.length ≤ 3)
  if validCount && decide ids.Nodup && decide choice.picks.Nodup &&
      choice.picks.all (fun id => ids.contains id) then
    choice.pool.filter (fun sheet => choice.picks.contains sheet.id)
  else []

/-- The sheets visible during selection. In limited play the selected sheets
are revealed after the choice. -/
def stickerSelectionReveal (choice : StickerSelection) : List Nat :=
  if choice.constructed then choice.pool.map (·.id) else
    (selectedStickerSheets choice).map (·.id)

def stickerSheetTag : Nat := 95

def stickerAccessRows (pl : Nat) (sheets : List StickerSheet) : List (List Int) :=
  sheets.flatMap (fun sheet => sheet.stickers.map (fun sticker =>
    [(pl : Int), (sticker.id : Int), sticker.kind, sticker.a, sticker.b, (sticker.cost : Int)] ++
      (if sticker.kind = 0 then sticker.printedWord.toList.map (fun c => (c.toNat : Int)) else [])))

/-- Selected sheets stay public. Replace the seat's prior access records
with the stickers on those sheets. -/
def setupStickerSeat (pl : Nat) (choice : StickerSelection) (g : Game) : Game :=
  let sheets := selectedStickerSheets choice
  let otherSeat := fun row : List Int => row.head? != some (pl : Int)
  { g with ext := fun tag =>
      if tag = Sticker.accTag then (g.ext tag).filter otherSeat ++ stickerAccessRows pl sheets
      else if tag = stickerSheetTag then (g.ext tag).filter otherSeat ++
        sheets.map (fun sheet => [(pl : Int), (sheet.id : Int)])
      else g.ext tag }

theorem setupStickerSeat_access (pl : Nat) (choice : StickerSelection) (g : Game) :
    (setupStickerSeat pl choice g).ext Sticker.accTag =
      (g.ext Sticker.accTag).filter (fun row => row.head? != some (pl : Int)) ++
      stickerAccessRows pl (selectedStickerSheets choice) := rfl

theorem setupStickerSeat_lookup (pl id : Nat) (choice : StickerSelection) (g : Game) :
    Sticker.acc (setupStickerSeat pl choice g) pl id =
      (stickerAccessRows pl (selectedStickerSheets choice)).find?
        (fun row => row.take 2 == [(pl : Int), (id : Int)]) := by
  simp only [Sticker.acc, setupStickerSeat_access, List.find?_append, List.find?_filter]
  have absent :
      (g.ext Sticker.accTag).find? (fun row =>
        decide ((row.head? != some (pl : Int)) = true ∧
          (row.take 2 == [(pl : Int), (id : Int)]) = true)) = none := by
    apply List.find?_eq_none.mpr
    intro row _
    cases row with
    | nil => simp
    | cons head tail =>
      by_cases h : head = (pl : Int) <;> simp [h]
  rw [absent]
  rfl

theorem setupStickerSeat_public (pl : Nat) (choice : StickerSelection) (g : Game) :
    (setupStickerSeat pl choice g).ext stickerSheetTag =
      (g.ext stickerSheetTag).filter (fun row => row.head? != some (pl : Int)) ++
      (selectedStickerSheets choice).map (fun sheet => [(pl : Int), (sheet.id : Int)]) := rfl

def setupStickers (c : Cfg) (n : Nat) (g : Game) : Game :=
  (List.range n).foldl (fun state pl =>
    match c.stickerSelection pl with
    | none => state
    | some choice => setupStickerSeat pl choice state) g

/-- 103.2: set aside sideboards, reveal companions, move commanders,
select sticker sheets, then move conspiracies. -/
def setupZFor (c : Cfg) (n : Nat) (g : Game) : Game :=
  let g1 := setupCompanions c g.pls.length (setupSideboard c g)
  let g2 := c.cmdrs.foldl setupCommander g1
  commandSetup c (setupStickers c n g2)

def setupZ (c : Cfg) (g : Game) : Game :=
  setupZFor c g.pls.length g

/-- An opponent may shuffle or cut after the owner supplies a shuffled deck.
Reject invalid seats or shuffle orders that change the cards in the deck. -/
def editSupplementary (n owner : Nat) (cards : List Nat) : SupplementaryEdit → List Nat
  | .shuffle seat order => if seat < n && seat != owner && order.isPerm cards then order else cards
  | .cut seat count => if seat < n && seat != owner then cards.drop count ++ cards.take count else cards

theorem editSupplementary_perm (n owner : Nat) (cards : List Nat) (edit : SupplementaryEdit) :
    (editSupplementary n owner cards edit).Perm cards := by
  cases edit with
  | shuffle seat order =>
    simp only [editSupplementary]
    split
    · rename_i h
      simp only [Bool.and_eq_true] at h
      exact List.isPerm_iff.mp h.2
    · exact List.Perm.refl _
  | cut seat count =>
    simp only [editSupplementary]
    split
    · simpa only [List.take_append_drop] using (List.perm_append_comm :
        (cards.drop count ++ cards.take count).Perm (cards.take count ++ cards.drop count))
    · exact List.Perm.refl _

def supplementaryOrder (c : Cfg) (n kind owner : Nat) (cards : List Nat) : List Nat :=
  (c.supplementaryEdits kind owner).foldl (editSupplementary n owner) cards

theorem supplementaryOrder_perm (c : Cfg) (n kind owner : Nat) (cards : List Nat) :
    (supplementaryOrder c n kind owner cards).Perm cards := by
  unfold supplementaryOrder
  generalize c.supplementaryEdits kind owner = edits
  induction edits generalizing cards with
  | nil => exact List.Perm.refl _
  | cons edit remaining ih =>
    exact (ih (editSupplementary n owner cards edit)).trans (editSupplementary_perm n owner cards edit)

private def recordDeckSeat (c : Cfg) (n : Nat) (g : Game) (player : Nat) : Game :=
  let planar := supplementaryOrder c n kPlanar player (c.plan player)
  let schemes := supplementaryOrder c n kScheme player (c.schemes player)
  let attractions := supplementaryOrder c n kAttr player (c.attrs player)
  let printed := fun tag => if tag == ReplGame.astrotoriumBackTag then
    g.ext tag ++ attractions.map (fun id => [Int.ofNat id]) else g.ext tag
  { g with
    ext := setL deckTag kAttr player attractions
      (setL deckTag kScheme player schemes (setL deckTag kPlanar player planar printed))
    down := g.down ++ (planar ++ schemes ++ attractions).map fdRow }

/-- 103.3a: record the final supplementary deck orders face down. -/
def setupD (c : Cfg) (n : Nat) (g : Game) : Game :=
  (List.range n).foldl (recordDeckSeat c n) g

private theorem recordDeckSeat_attraction_backs (c : Cfg) (n : Nat) (g : Game) (seat : Nat) :
    (recordDeckSeat c n g seat).ext ReplGame.astrotoriumBackTag =
      g.ext ReplGame.astrotoriumBackTag ++
        (supplementaryOrder c n kAttr seat (c.attrs seat)).map (fun id => [Int.ofNat id]) := by
  simp [recordDeckSeat, setL, deckTag, ReplGame.astrotoriumBackTag]

theorem setupD_registers_attraction_back (c : Cfg) (n : Nat) (g : Game) (player card : Nat)
    (seated : player < n) (selected : card ∈ c.attrs player) :
    [Int.ofNat card] ∈ (setupD c n g).ext ReplGame.astrotoriumBackTag := by
  have retained (seats : List Nat) (g : Game) (found : [Int.ofNat card] ∈ g.ext ReplGame.astrotoriumBackTag) :
      [Int.ofNat card] ∈ (seats.foldl (recordDeckSeat c n) g).ext ReplGame.astrotoriumBackTag := by
    induction seats generalizing g with
    | nil => exact found
    | cons seat rest ih =>
      apply ih
      rw [recordDeckSeat_attraction_backs]
      exact List.mem_append_left _ found
  have inserted : ∀ (seats : List Nat) (g : Game), player ∈ seats →
      [Int.ofNat card] ∈ (seats.foldl (recordDeckSeat c n) g).ext ReplGame.astrotoriumBackTag := by
    intro seats
    induction seats with
    | nil => simp
    | cons seat rest ih =>
      intro g present
      rcases List.mem_cons.mp present with same | later
      · subst seat
        refine retained rest (recordDeckSeat c n g player) ?_
        rw [recordDeckSeat_attraction_backs]
        exact List.mem_append_right _ (List.mem_map_of_mem
          ((supplementaryOrder_perm c n kAttr player (c.attrs player)).mem_iff.mpr selected))
      · exact ih _ later
  exact inserted _ g (List.mem_range.mpr seated)

private theorem recordDeckSeat_attraction (c : Cfg) (n : Nat) (g : Game) (seat player : Nat) :
    deck (recordDeckSeat c n g seat) kAttr player =
      if seat = player then supplementaryOrder c n kAttr player (c.attrs player) else deck g kAttr player := by
  by_cases same : seat = player
  · subst seat
    simp [recordDeckSeat, deck, getL_setL]
  · simp [recordDeckSeat, deck, same, getL_setL_key, kAttr, kScheme, kPlanar] <;>
      simp [getL, deckTag, ReplGame.astrotoriumBackTag]

theorem setupD_attraction_deck (c : Cfg) (n : Nat) (g : Game) (player : Nat)
    (seated : player < n) :
    deck (setupD c n g) kAttr player = supplementaryOrder c n kAttr player (c.attrs player) := by
  have recorded : ∀ (seats : List Nat) (base : Game),
      deck (seats.foldl (recordDeckSeat c n) base) kAttr player =
        if player ∈ seats then supplementaryOrder c n kAttr player (c.attrs player) else deck base kAttr player := by
    intro seats
    induction seats with
    | nil => intro base; simp
    | cons seat rest ih =>
      intro base
      rw [List.foldl_cons, ih, recordDeckSeat_attraction]
      by_cases same : seat = player
      · subst seat
        simp
      · simp [same, Ne.symm same]
  simpa [setupD, seated] using recorded (List.range n) g

private theorem recordDeckSeats_keep_down (c : Cfg) (n : Nat) (row : Nat × (Int × Int) × Nat)
    (seats : List Nat) (g : Game) (present : row ∈ g.down) :
    row ∈ (seats.foldl (recordDeckSeat c n) g).down := by
  induction seats generalizing g with
  | nil => exact present
  | cons head tail ih =>
    exact ih _ (List.mem_append_left _ present)

theorem setupD_attraction_face_down (c : Cfg) (n : Nat) (g : Game) (player id : Nat)
    (seated : player < n) (selected : id ∈ c.attrs player) :
    fdRow id ∈ (setupD c n g).down := by
  have inOrder := (supplementaryOrder_perm c n kAttr player (c.attrs player)).mem_iff.mpr selected
  have recorded : ∀ (seats : List Nat) (base : Game), player ∈ seats →
      fdRow id ∈ (seats.foldl (recordDeckSeat c n) base).down := by
    intro seats
    induction seats with
    | nil => simp
    | cons head tail ih =>
      intro base member
      rw [List.foldl_cons]
      rcases List.mem_cons.mp member with rfl | later
      · apply recordDeckSeats_keep_down
        exact List.mem_append_right _ (List.mem_map_of_mem (by simp [inOrder]))
      · exact ih _ later
  exact recorded (List.range n) g (List.mem_range.mpr seated)

/-- The life field stores each seat's contribution to a shared total.
A Two-Headed Giant team's two seats contribute 15 life each at setup. -/
def lifeEntry (c : Cfg) (g : Game) (pl : Nat) : Int :=
  if c.v = .twoHG ∧ g.team.isSome = true then 15 else life0 c pl

/-- 904.13a-c: Commander Archenemy shares life without pooling poison. -/
def commanderArch (c : Cfg) : Bool :=
  match c.v with
  | .archenemy _ => c.commanderArchenemy
  | _ => false

/-- 103.4: starting life totals -/
def setLife (c : Cfg) (g : Game) : Game :=
  { g with
    pls := (List.range g.pls.length).zip g.pls |>.map (fun x =>
      { x.2 with
        life := lifeEntry c g x.1
        commanderDamageLoses := c.v != .brawl2 && c.v != .brawlM
        sharesPoison := !commanderArch c }),
    tshare := g.tshare || ((c.v == .twoHG || commanderArch c) && g.team.isSome) }

/-- 904.2: the normal Archenemy setup is one seat against a team. It uses
shared turns with individual life and poison totals. -/
def setupTeams (c : Cfg) (g : Game) : Game :=
  match c.v with
  | .archenemy a =>
    { g with team := some (fun seat => if seat = a then 0 else 1)
             tshare := false
             sharedTurnOption := true
             ext := fun tag => if tag = archTag then [[(a : Int)]] else g.ext tag }
  | .twoHG =>
    let rows := (List.range g.pls.length).filterMap fun seat => do
      let primary ← configuredPrimarySeat c g seat
      some [(seat : Int), (primary : Int)]
    { g with sharedTurnOption := g.sharedTurnOption || g.team.isSome
             ext := fun tag => if tag = planarPrimaryTag && g.team.isSome then rows else g.ext tag }
  | _ => g

theorem setupTeams_pls (c : Cfg) (g : Game) : (setupTeams c g).pls = g.pls := by
  cases h : c.v <;> simp [setupTeams, h]

theorem archenemy_team_setup (c : Cfg) (g : Game) (a : Nat) (h : c.v = .archenemy a) :
    teamTurns (setupTeams c g) = true ∧ shared (setupTeams c g) = false ∧
      archenemy (setupTeams c g) a = true ∧
      ∀ seat, teamOf (setupTeams c g) seat = if seat = a then 0 else 1 := by
  simp [setupTeams, h, teamTurns, shared, archenemy, teamOf]

private def pregameSeatOrder (c : Cfg) (n : Nat) (g : Game) (withinTeam : Nat → Nat) : List Nat :=
  let key := triggerOrderKey g n (startOf c % n)
  (List.range n).mergeSort fun a b =>
    decide (key a < key b ∨ key a = key b ∧ withinTeam a ≤ withinTeam b)

private theorem pregameSeatOrder_sorted (c : Cfg) (n : Nat) (g : Game) (withinTeam : Nat → Nat) :
    let key := triggerOrderKey g n (startOf c % n)
    (pregameSeatOrder c n g withinTeam).Pairwise (fun a b =>
      key a < key b ∨ key a = key b ∧ withinTeam a ≤ withinTeam b) := by
  let key := triggerOrderKey g n (startOf c % n)
  apply List.Pairwise.imp (fun h => of_decide_eq_true h)
  apply List.pairwise_mergeSort
  · intro a b d hab hbd
    simp only [decide_eq_true_eq] at *
    omega
  · intro a b
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega

/-- 103.6 / 805.3b: the starting side acts first, then the other sides in
turn order. Within one team the supplied seat order breaks ties. -/
def openingSeatOrder (c : Cfg) (n : Nat) (g : Game) : List Nat :=
  pregameSeatOrder c n g c.openingRank

theorem openingSeatOrder_perm (c : Cfg) (n : Nat) (g : Game) :
    (openingSeatOrder c n g).Perm (List.range n) := List.mergeSort_perm _ _

theorem openingSeatOrder_sorted (c : Cfg) (n : Nat) (g : Game) :
    let key := triggerOrderKey g n (startOf c % n)
    (openingSeatOrder c n g).Pairwise (fun a b =>
      key a < key b ∨ key a = key b ∧ c.openingRank a ≤ c.openingRank b) :=
  pregameSeatOrder_sorted c n g c.openingRank

def mulliganSeatOrder (c : Cfg) (n : Nat) (g : Game) (round : Nat) : List Nat :=
  pregameSeatOrder c n g (fun pl => (c.mulliganRank round pl).getD (c.openingRank pl))

/-- Every seat has one declaration position per shared-team round, ordered
by team first and each team's chosen order second. -/
theorem mulliganSeatOrder_sorted (c : Cfg) (n : Nat) (g : Game) (round : Nat) :
    let key := triggerOrderKey g n (startOf c % n)
    let rank := fun pl => (c.mulliganRank round pl).getD (c.openingRank pl)
    (mulliganSeatOrder c n g round).Perm (List.range n) ∧
      (mulliganSeatOrder c n g round).Pairwise (fun a b =>
        key a < key b ∨ key a = key b ∧ rank a ≤ rank b) :=
  ⟨List.mergeSort_perm _ _, pregameSeatOrder_sorted c n g _⟩

/-- 805.3a: decisions for a round are supplied for all seats. Players who
keep their hands bottom the required cards, then each mulligan in this round
redraws before the next round starts. -/
def mullRoundV (c : Cfg) (ml : Nat → List (List Nat) × List Nat)
    (seats : List Nat) (round : Nat) (g : Game) : Game :=
  let deciding := seats.foldl (fun state pl =>
    if round ≤ (ml pl).1.length ∧ round < mullLimit c pl then runMulliganActions c pl round state
    else state) g
  let kept := seats.foldl (fun state pl =>
    let (shuffles, bottom) := ml pl
    if shuffles.length = round ∧ round ≠ 0 then
      bottomNew pl state.fresh (toLibAll pl (bottom.take (bottomN c round)) state)
    else state) deciding
  seats.foldl (fun state pl =>
    match (ml pl).1[round]? with
    | none => state
    | some order => mullRedraw c pl order state) kept

def mullsTeamV (c : Cfg) (n : Nat) (ml : Nat → List (List Nat) × List Nat) (g : Game) : Game :=
  let limited := fun pl => ((ml pl).1.take (mullLimit c pl), (ml pl).2)
  let rounds := (List.range n).foldl (fun count pl => max count (limited pl).1.length) 0
  (List.range (rounds + 1)).foldl (fun state round =>
    let seats := mulliganSeatOrder c n state round
    mullRoundV c limited seats round state) g

/-- 407.3: ante-only cards are removed from the available card supply
before the starting deck, sideboard and outside permissions are processed. -/
def anteCardSupply (c : Cfg) (g : Game) : Game :=
  if c.ante then g else
    { g with objs := g.objs.filter (fun o => !c.anteOnly o),
             outside := g.outside.filter (fun o => !c.anteOnly o) }

theorem ante_only_unavailable (c : Cfg) (g : Game) (disabled : c.ante = false) :
    (∀ o ∈ (anteCardSupply c g).objs, c.anteOnly o = false) ∧
      (∀ o ∈ (anteCardSupply c g).outside, c.anteOnly o = false) := by
  simp only [anteCardSupply, disabled, Bool.false_eq_true, if_false]
  exact ⟨fun _ present => by simpa using (List.mem_filter.mp present).2,
    fun _ present => by simpa using (List.mem_filter.mp present).2⟩

/-- Place variant cards, draw opening hands and run the supplied mulligan decisions. -/
def pregameHands (c : Cfg) (n : Nat) (sh0 : Nat → List Nat) (ml : Nat → List (List Nat) × List Nat) (g : Game) : Game :=
  let g1 := setupD c n (setupZFor c n (setupTeams c (anteCardSupply c g)))
  let g2 := if c.ante then
    let selected := enableAnte { g1 with apl := startOf c % n }
    let antes := (List.range n).foldl (fun state p =>
      moveFirst (isLib p) .ante (shuffle p (sh0 p) state)) selected
    (List.range n).foldl (fun state p => drawN p (handN c p) state) antes
  else
    (List.range n).foldl (fun state p => drawN p (handN c p) (shuffle p (sh0 p) state)) g1
  if teamTurns g2 then mullsTeamV c n ml g2
  else (List.range n).foldl (fun state p => mullsV c p (ml p).1 (ml p).2 state) g2

private def anteDeckExample : Game :=
  let card : SB.Perm :=
    { id := 0, ctrl := 0, name := 1, tough := 2, damage := 0, dt := false,
      legend := false, creatureOrBattle := true }
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  { objs := [{ zone := .library, p := card },
             { zone := .library, p := { card with id := 1 } },
             { zone := .library, owner := 1, p := { card with id := 2, ctrl := 1 } },
             { zone := .library, owner := 1, p := { card with id := 3, ctrl := 1 } }]
    fresh := 4, pls := [player, player] }

theorem ante_precedes_opening_draws :
    let after := pregameHands { ante := true, start := 1 } 2
      (fun _ => [1, 0]) (fun _ => ([], [])) anteDeckExample
    after.apl = 1 ∧ (after.evs.filter (fun
      | .zone .. => true
      | _ => false)).take 4 =
      [.zone 1 4 .library .ante, .zone 3 5 .library .ante,
       .zone 0 6 .library .hand, .zone 2 7 .library .hand] := by
  decide

structure OpeningState where
  g : Game
  pending : List (Waiting (Nat × Nat)) := []
  revealed : List Nat := []

private def doOpeningAction (c : Cfg) (first pl : Nat) (state : OpeningState) : OpeningAction → OpeningState
  | .place id =>
    let before := state.g
    let effect := EffI.first
      (fun o => o.p.id == id && isZ .hand pl o && c.openingLegal first before o) .battlefield
    let after := effect.run before
    { state with g := after
                 pending := state.pending ++ collect c.openingAbil before after (after.evs.drop before.evs.length) }
  | .reveal id =>
    let before := state.g
    if !state.revealed.contains id && before.objs.any (fun o =>
      o.p.id == id && isZ .hand pl o && c.openingRevealLegal first before o) then
      let after := RevealLoop.revealOne before id
      let after := { after with rvl := after.rvl ++ [(id, none)] }
      { g := after, revealed := state.revealed ++ [id],
        pending := state.pending ++ collect c.openingAbil before after (after.evs.drop before.evs.length) }
    else state

private def openingActionsFor (c : Cfg) (pl : Nat) : List OpeningAction :=
  (c.openingCards pl).map OpeningAction.place ++ c.openingActions pl

private def doOpeningActions (c : Cfg) (first pl : Nat) (state : OpeningState) : OpeningState :=
  (openingActionsFor c pl).foldl (doOpeningAction c first pl) state

/-- Run the selected opening-hand actions in pregame order. The revealed
cards remain public in this opening state. Reveal events and waiting
triggers carry over to the first turn. -/
def setupOpening (c : Cfg) (n : Nat) (g : Game) : OpeningState :=
  (openingSeatOrder c n g).foldl (fun state pl => doOpeningActions c (startOf c % n) pl state) { g := g }

private theorem doOpeningAction_fields (c : Cfg) (first pl : Nat) (state : OpeningState) (action : OpeningAction) :
    (doOpeningAction c first pl state action).g.pls = state.g.pls ∧
    (doOpeningAction c first pl state action).g.team = state.g.team ∧
    (doOpeningAction c first pl state action).g.tshare = state.g.tshare := by
  cases action with
  | place id =>
    unfold doOpeningAction
    simp only [EffI.run, reduceCtorEq, or_self, if_false]
    unfold entZ
    split <;> unfold moveFirst <;> split <;> exact ⟨rfl, rfl, rfl⟩
  | reveal id =>
    unfold doOpeningAction
    dsimp only
    split
    · have h := RevealLoop.revealOne_book state.g id
      exact ⟨h.2.2.1, congrArg (fun row => row.2.1) h.2.2.2.2.1,
        congrArg (fun row => row.2.2.1) h.2.2.2.2.1⟩
    · exact ⟨rfl, rfl, rfl⟩

/-- An eligible opening-hand card chosen for placement becomes a new
battlefield object through the normal battlefield-entry path. -/
theorem opening_place_enters (c : Cfg) (first pl : Nat) (state : OpeningState)
    (o : GO) (ho : o ∈ state.g.objs) (hh : isZ .hand pl o = true)
    (hl : c.openingLegal first state.g o = true) (hp : nbfx .battlefield o = true) :
    ∃ placed ∈ (doOpeningAction c first pl state (.place o.p.id)).g.objs,
      placed.p.id = state.g.fresh ∧ placed.zone = .battlefield := by
  let q := fun x : GO => x.zone != .stack &&
    (nbfx .battlefield x && (x.p.id == o.p.id && isZ .hand pl x && c.openingLegal first state.g x))
  have hz : o.zone = .hand := by
    simp only [isZ, Bool.and_eq_true, beq_iff_eq] at hh
    exact hh.1
  obtain ⟨r, hr, placed, hm, hi, hb⟩ := GameMain.firstTo_hit q .battlefield state.g.fresh state.g.objs
    ⟨o, ho, by simp [q, hz, hp, hh, hl]⟩
  have hmoved : placed ∈ (moveFirst q .battlefield state.g).objs := by
    simpa [moveFirst, hr] using hm
  change ∃ x ∈ (entZ .battlefield state.g (moveFirst q .battlefield state.g)).objs,
    x.p.id = state.g.fresh ∧ x.zone = .battlefield
  rcases entZ_cases .battlefield state.g (moveFirst q .battlefield state.g) with he | he
  · rw [he]
    exact ⟨placed, hmoved, hi, hb⟩
  · rw [he]
    exact ⟨entFix _ placed, List.mem_map.mpr ⟨placed, hmoved, rfl⟩,
      by simpa using hi, by simpa using hb⟩

theorem opening_reveal_once (c : Cfg) (first pl : Nat) (state : OpeningState) (id : Nat)
    (h : id ∈ state.revealed) : doOpeningAction c first pl state (.reveal id) = state := by
  simp [doOpeningAction, h]

theorem opening_reveal_public (c : Cfg) (first pl : Nat) (state : OpeningState)
    (o : GO) (ho : o ∈ state.g.objs) (hh : isZ .hand pl o = true)
    (hl : c.openingRevealLegal first state.g o = true) (hn : o.p.id ∉ state.revealed) :
    let after := doOpeningAction c first pl state (.reveal o.p.id)
    after.g.objs = state.g.objs ∧ (o.p.id, none) ∈ after.g.rvl ∧ o.p.id ∈ after.revealed := by
  have legal : state.g.objs.any (fun x =>
      x.p.id == o.p.id && isZ .hand pl x && c.openingRevealLegal first state.g x) = true :=
    List.any_eq_true.mpr ⟨o, ho, by simp [hh, hl]⟩
  simp [doOpeningAction, hn, legal, (RevealLoop.revealOne_book state.g o.p.id).1]

private theorem doOpeningActions_fields (c : Cfg) (first pl : Nat) (state : OpeningState) :
    (doOpeningActions c first pl state).g.pls = state.g.pls ∧
    (doOpeningActions c first pl state).g.team = state.g.team ∧
    (doOpeningActions c first pl state).g.tshare = state.g.tshare := by
  unfold doOpeningActions
  generalize openingActionsFor c pl = actions
  induction actions generalizing state with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons action more ih =>
    rw [List.foldl_cons]
    obtain ⟨hp, ht, hs⟩ := ih (doOpeningAction c first pl state action)
    rw [hp, ht, hs]
    exact doOpeningAction_fields c first pl state action

theorem setupOpening_fields (c : Cfg) (n : Nat) (g : Game) :
    (setupOpening c n g).g.pls = g.pls ∧ (setupOpening c n g).g.team = g.team ∧
      (setupOpening c n g).g.tshare = g.tshare := by
  unfold setupOpening
  generalize openingSeatOrder c n g = seats
  have keeps (state : OpeningState) :
      let after := seats.foldl (fun st pl => doOpeningActions c (startOf c % n) pl st) state
      after.g.pls = state.g.pls ∧ after.g.team = state.g.team ∧ after.g.tshare = state.g.tshare := by
    induction seats generalizing state with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons pl more ih =>
      dsimp only [List.foldl_cons]
      obtain ⟨hp, ht, hs⟩ := ih (doOpeningActions c (startOf c % n) pl state)
      rw [hp, ht, hs]
      exact doOpeningActions_fields c (startOf c % n) pl state
  exact keeps { g := g }

/-- The original ID, face-up timestamp, and new face-down ID of each
phenomenon revealed during setup. No encounter event is emitted. -/
def openingPhenomenonTag : Nat := 106

def openingPhenomena (pl : Nat) (g : Game) : List Nat :=
  (planarDeckFor g pl).takeWhile (fun id => CZDeck.hasType g.view id SB.CT.phenomenon)

def openingPhenomenonIds (pl : Nat) (g : Game) : List (Nat × Nat) :=
  (openingPhenomena pl g).zipIdx.map (fun entry => (entry.1, g.fresh + 2 * entry.2 + 1))

private def openingPhenomenonRecords (pl : Nat) (g : Game) : List (List Int) :=
  (openingPhenomenonIds pl g).map fun entry =>
    [(entry.1 : Int), ((entry.2 - 1 : Nat) : Int), (entry.2 : Int)]

def openingPlanarDown (pl : Nat) (g : Game) : List (Nat × (Int × Int) × Nat) :=
  let ids := openingPhenomenonIds pl g
  (g.down.filter (fun row => (ids.lookup row.1).isNone)) ++ ids.map (fdRow ∘ Prod.snd)

private def openingPlanarObject (ids : List (Nat × Nat)) (o : GO) : GO :=
  match ids.lookup o.p.id with
  | some new => { o with p := ({ o.p with id := new, ts := new }).reborn }
  | none => o

private def prepareOpeningPlane (pl : Nat) (g : Game) (order : List Nat) : Game :=
  let ids := openingPhenomenonIds pl g
  { g with
    objs := g.objs.map (openingPlanarObject ids)
    fresh := g.fresh + 2 * ids.length
    down := openingPlanarDown pl g
    dlook := g.dlook.filter (fun row => (ids.lookup row.2).isNone)
    ext := setL deckTag kPlanar (planarDeckSlot g pl) order (fun tag =>
      if tag = openingPhenomenonTag then g.ext tag ++ openingPhenomenonRecords pl g else g.ext tag) }

/-- A revealed phenomenon receives a timestamp and returns face down as a
new object. The opening plane is the first plane in the resulting order. -/
def initialPlane (pl : Nat) (g : Game) : Game :=
  let slot := planarDeckSlot g pl
  let cards := planarDeckFor g pl
  let phenomenon := fun id => CZDeck.hasType g.view id SB.CT.phenomenon
  match cards.dropWhile phenomenon with
  | [] => g
  | id :: rest =>
    let order := id :: (rest ++ (openingPhenomenonIds pl g).map Prod.snd)
    let up := turnUp kPlanar slot (prepareOpeningPlane pl g order)
    { up with evs := g.evs }

theorem initialPlane_events (pl : Nat) (g : Game) : (initialPlane pl g).evs = g.evs := by
  unfold initialPlane
  dsimp only
  split <;> rfl

theorem initialPlane_book (pl : Nat) : BookOnly (fun g => { initialPlane pl g with objs := g.objs }) := by
  intro g
  unfold initialPlane
  dsimp only
  split
  · simp
  · rename_i id rest _
    let prepared := prepareOpeningPlane pl g (id :: rest ++ (openingPhenomenonIds pl g).map Prod.snd)
    have result := turnUp_book kPlanar (planarDeckSlot g pl) prepared
    exact ⟨rfl, Nat.le_trans (Nat.le_add_right _ _) result.2.1, result.2.2⟩

theorem initialPlane_rotates_prefix (pl : Nat) (g : Game) (id : Nat) (rest : List Nat)
    (h : (planarDeckFor g pl).dropWhile (fun i => CZDeck.hasType g.view i SB.CT.phenomenon) = id :: rest) :
    deck (initialPlane pl g) kPlanar (planarDeckSlot g pl) =
      rest ++ (openingPhenomenonIds pl g).map Prod.snd := by
  unfold initialPlane
  dsimp only
  rw [h]
  simp only [prepareOpeningPlane, CZDeck.turnUp, deck, getL_setL, getL_setL_tag upTag deckTag _ _ _ _ _ _ (by decide)]

theorem initialPlane_turns_up (pl : Nat) (g : Game) (id : Nat) (rest : List Nat)
    (h : (planarDeckFor g pl).dropWhile (fun i => CZDeck.hasType g.view i SB.CT.phenomenon) = id :: rest) :
    ups (initialPlane pl g) kPlanar (planarDeckSlot g pl) = ups g kPlanar (planarDeckSlot g pl) ++ [id] := by
  unfold initialPlane
  dsimp only
  rw [h]
  simp only [prepareOpeningPlane, CZDeck.turnUp, deck, ups, getL_setL,
    getL_setL_tag deckTag upTag _ _ _ _ _ _ (by decide)]
  rfl

theorem initialPlane_faceUp (pl : Nat) (g : Game) (id : Nat) (rest : List Nat)
    (h : (planarDeckFor g pl).dropWhile (fun i => CZDeck.hasType g.view i SB.CT.phenomenon) = id :: rest) :
    (initialPlane pl g).down = (openingPlanarDown pl g).filter (·.1 != id) := by
  unfold initialPlane
  dsimp only
  rw [h]
  simp only [prepareOpeningPlane, CZDeck.turnUp, deck, getL_setL]

theorem initialPlane_skipped_stamps (pl id : Nat) (g : Game) (rest : List Nat)
    (top : (planarDeckFor g pl).dropWhile (fun i => CZDeck.hasType g.view i SB.CT.phenomenon) =
      id :: rest) :
    (initialPlane pl g).ext openingPhenomenonTag =
      g.ext openingPhenomenonTag ++ openingPhenomenonRecords pl g := by
  unfold initialPlane
  dsimp only
  rw [top]
  simp [prepareOpeningPlane, CZDeck.turnUp, deck, getL_setL, setL, openingPhenomenonTag, upTag, Gm.faceUpCommandTag, deckTag]

theorem initialPlane_timestamp (pl id : Nat) (g : Game) (rest : List Nat) (o : GO)
    (top : (planarDeckFor g pl).dropWhile (fun i => CZDeck.hasType g.view i SB.CT.phenomenon) =
      id :: rest) (mem : o ∈ g.objs) (same : o.p.id = id) (zone : o.zone = .command)
    (unskipped : (openingPhenomenonIds pl g).lookup id = none) :
    let stamp := g.fresh + 2 * (openingPhenomenonIds pl g).length
    { o with p := { o.p with ts := stamp } } ∈ (initialPlane pl g).objs ∧
      (initialPlane pl g).fresh = stamp + 1 := by
  let slot := planarDeckSlot g pl
  let tail := rest ++ (openingPhenomenonIds pl g).map Prod.snd
  let prepared := prepareOpeningPlane pl g (id :: tail)
  have hdeck : deck prepared kPlanar slot = id :: tail := by
    simp only [prepared, prepareOpeningPlane, deck, slot, getL_setL]
  have existsBeforeTurn : o ∈ prepared.objs := by
    exact List.mem_map.mpr ⟨o, mem, by simp [openingPlanarObject, same, unskipped]⟩
  unfold initialPlane
  dsimp only
  rw [top]
  exact turnUp_timestamp kPlanar slot id prepared tail o (.inl rfl) hdeck existsBeforeTurn same zone

/-- The pregame game record and the entries waiting for the first priority window. -/
def pregameSetup (c : Cfg) (n : Nat) (sh0 : Nat → List Nat) (ml : Nat → List (List Nat) × List Nat)
    (g : Game) : Game × List (Waiting (Nat × Nat)) :=
  let init := setLife c (pregameHands c n sh0 ml g)
  let opening := setupOpening c n { init with apl := startOf c % n }
  let game := if (List.range n).any (fun p => c.plan p ≠ []) then
    initialPlane (planarPrimary opening.g.view (startOf c % n)) opening.g else opening.g
  ({ game with rvl := init.rvl }, opening.pending)

/-- The whole procedure on the game record. -/
def pregameVG (c : Cfg) (n : Nat) (sh0 : Nat → List Nat) (ml : Nat → List (List Nat) × List Nat) (g : Game) : Game :=
  (pregameSetup c n sh0 ml g).1

/-- 901.5: pregame selects the first non-phenomenon after opening-hand
actions, keeps the skipped phenomena on the bottom, and adds no triggers. -/
theorem pregame_starting_plane (c : Cfg) (n : Nat) (sh0 : Nat → List Nat)
    (ml : Nat → List (List Nat) × List Nat) (g : Game) (id : Nat) (rest : List Nat)
    (enabled : (List.range n).any (fun p => c.plan p ≠ []) = true) :
    let init := setLife c (pregameHands c n sh0 ml g)
    let opening := setupOpening c n { init with apl := startOf c % n }
    let player := planarPrimary opening.g.view (startOf c % n)
    let cards := planarDeckFor opening.g player
    let phenomenon := fun i => CZDeck.hasType opening.g.view i SB.CT.phenomenon
    cards.dropWhile phenomenon = id :: rest →
      let result := pregameSetup c n sh0 ml g
      let slot := planarDeckSlot opening.g player
      deck result.1 kPlanar slot = rest ++ (openingPhenomenonIds player opening.g).map Prod.snd ∧
      ups result.1 kPlanar slot = ups opening.g kPlanar slot ++ [id] ∧
      result.1.down = (openingPlanarDown player opening.g).filter (·.1 != id) ∧
      result.1.evs = opening.g.evs ∧ result.2 = opening.pending := by
  dsimp only
  intro h
  simp only [pregameSetup, enabled, if_true]
  exact ⟨initialPlane_rotates_prefix _ _ id rest h, initialPlane_turns_up _ _ id rest h,
    initialPlane_faceUp _ _ id rest h, initialPlane_events _ _, trivial⟩

/-- Seat and identity declarations for the cards in the submitted main decks. -/
def deckDeclarations (seats : Nat) (decks : Nat → List Nat) : List (Nat × Nat) :=
  (List.range seats).flatMap fun player => (decks player).map (player, ·)

private def mainDeckCard (declared : List (Nat × Nat)) (o : GO) : Bool :=
  declared.contains (o.owner, o.p.id) && o.zone == .outside &&
    !o.token && !o.copy && !o.emblem && !o.p.nontrad

/-- 401.1: assign each submitted card to its owner's library before
the opening shuffle. Each identity must refer to a single owned card
outside the game and be distinct from an object already in the game. -/
def prepareLibraries (seats : Nat) (decks : Nat → List Nat) (g : Game) : Option Game :=
  let declared := deckDeclarations seats decks
  let cards := g.outside.filter (mainDeckCard declared)
  if (cards.map fun o => (o.owner, o.p.id)).isPerm declared &&
      decide (declared.map Prod.snd).Nodup &&
      cards.all (fun o => o.p.id < g.fresh && (objById g o.p.id).isNone) &&
      (seats == g.pls.length && g.objs.all (·.zone != .library)) then
    some { g with
      objs := g.objs ++ cards.map (fun o => { o with zone := .library })
      outside := g.outside.filter (fun o => !mainDeckCard declared o) }
  else none

theorem prepareLibraries_deck_placed (seats : Nat) (decks : Nat → List Nat) (g result : Game)
    (loaded : prepareLibraries seats decks g = some result) (player card : Nat)
    (selected : (player, card) ∈ deckDeclarations seats decks) :
    ∃ o ∈ result.objs, o.owner = player ∧ o.p.id = card ∧ o.zone = .library := by
  unfold prepareLibraries at loaded
  dsimp only at loaded
  split at loaded
  · rename_i checked
    simp only [Bool.and_eq_true] at checked
    have agreement := List.isPerm_iff.mp checked.1.1.1
    have included := agreement.mem_iff.mpr selected
    obtain ⟨o, included, identity⟩ := List.mem_map.mp included
    cases loaded
    exact ⟨{ o with zone := .library }, List.mem_append_right _ (List.mem_map_of_mem included),
      congrArg Prod.fst identity, congrArg Prod.snd identity, rfl⟩
  · simp at loaded

/-- Opening-hand visibility ends when turn one starts. Earlier visibility
records, such as the companion announcement, are carried over. -/
theorem pregame_opening_visibility_ends (c : Cfg) (n sh0 ml) (g : Game) :
    (pregameVG c n sh0 ml g).rvl = (pregameHands c n sh0 ml g).rvl := rfl

/-- the turn-1 state (as Pregame.pregame, with the variant's starting player) -/
def pregameV (c : Cfg) (n : Nat) (sh0 : Nat → List Nat) (ml : Nat → List (List Nat) × List Nat) (s : FC) : FC :=
  let ap := startOf c % n
  let setup := pregameSetup c n sh0 ml s.cc.c.ps.s.g
  let g := { setup.1 with apl := ap, tlands := 0, landSeats := [] }
  { s with pos := { s.pos with active := ap, turn := 1 },
           cc := { c := { s.cc.c with ps := { s.cc.c.ps with s := { s.cc.c.ps.s with g := g, pend := s.cc.c.ps.s.pend ++ setup.2 }, active := ap, holder := ap, passes := 0 } },
                   prot := s.cc.prot },
           turnNo := 1, casts := 0 }

/-- Run pregame from declarations without requiring the caller to
construct library-zone objects. -/
def pregameWithDecks (c : Cfg) (n : Nat) (decks sh0 : Nat → List Nat)
    (ml : Nat → List (List Nat) × List Nat) (s : FC) : Option FC := do
  let game ← prepareLibraries n decks s.cc.c.ps.s.g
  pure (pregameV c n sh0 ml { s with cc := { s.cc with c :=
    { s.cc.c with ps := { s.cc.c.ps with s := { s.cc.c.ps.s with g := game } } } } })


private def submittedDeckExample : FC :=
  let player : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let cards : List GO := (List.range 8).map fun id =>
    { zone := .outside,
      p := { id, ctrl := 0, name := id, tough := 0, damage := 0, dt := false, legend := false } }
  let g : Game := { objs := [], outside := cards, pls := [player], fresh := 8 }
  { pos := ⟨1, 0, .untap⟩, cc := { c := { ps := { s := { g }, active := 0, holder := 0, passes := 0 }, pools := [{}] } } }

#guard
  let start := pregameWithDecks {} 1 (fun _ => List.range 8) (fun _ => List.range 8)
    (fun _ => ([], [])) submittedDeckExample
  start.any fun state =>
    let g := state.cc.c.ps.s.g
    g.outside.isEmpty && (g.objs.filter (isZ .hand 0)).length == 7 &&
      (g.objs.filter (isZ .library 0)).length == 1

#guard
  (prepareLibraries 1 (fun _ => [0, 0]) submittedDeckExample.cc.c.ps.s.g).isNone


/-! ## Constructed and Limited Attraction decks -/

inductive AttractionFormat where
  | constructed
  | limited (pool : Nat → List Nat)

private def selectedAttractions (g : Game) (player : Nat) (cards : List Nat) : List GO :=
  let sources := g.objs ++ g.outside.filter (fun o => !g.objs.any (sameCard o))
  sources.filter (fun o => o.owner == player && attractionCard o && cards.contains o.p.id)

/-- 718.2a–b: a nonempty selection consists of distinct physical Attraction cards
owned by the player. Constructed compares printed English names, and Limited
checks each physical card against the player's pool. -/
def attractionDeckLegal (format : AttractionFormat) (g : Game) (player : Nat)
    (cards : List Nat) : Bool :=
  if cards.isEmpty then true
  else
    let selected := selectedAttractions g player cards
    let ids := selected.map (·.p.id)
    decide ids.Nodup && ids.length == cards.length && cards.all ids.contains &&
      match format with
      | .constructed =>
        decide (10 ≤ cards.length) && decide (selected.map (fun o => (o.nrm.getD o.p).name)).Nodup
      | .limited pool => decide (3 ≤ cards.length) && cards.all (pool player).contains

theorem constructed_attractions_legal (g : Game) (player : Nat) (cards : List Nat)
    (chosen : cards ≠ []) :
    attractionDeckLegal .constructed g player cards = true ↔
      let selected := selectedAttractions g player cards
      let ids := selected.map (·.p.id)
      ids.Nodup ∧ ids.length = cards.length ∧ (∀ id ∈ cards, id ∈ ids) ∧
        10 ≤ cards.length ∧ (selected.map (fun o => (o.nrm.getD o.p).name)).Nodup := by
  simp [attractionDeckLegal, chosen, Bool.and_eq_true, List.all_eq_true, and_assoc]

theorem limited_attractions_legal (pool : Nat → List Nat) (g : Game) (player : Nat)
    (cards : List Nat) (chosen : cards ≠ []) :
    attractionDeckLegal (.limited pool) g player cards = true ↔
      let ids := (selectedAttractions g player cards).map (·.p.id)
      ids.Nodup ∧ ids.length = cards.length ∧ (∀ id ∈ cards, id ∈ ids) ∧
        3 ≤ cards.length ∧ (∀ id ∈ cards, id ∈ pool player) := by
  simp [attractionDeckLegal, chosen, Bool.and_eq_true, List.all_eq_true, and_assoc]

/-- Validate the selected supplementary decks before running the variant pregame.
An empty selection elects to play without an Attraction deck. -/
def pregameWithAttractionFormat (format : AttractionFormat) (c : Cfg) (n : Nat)
    (sh0 : Nat → List Nat) (ml : Nat → List (List Nat) × List Nat) (s : FC) : Option FC :=
  let g := s.cc.c.ps.s.g
  if (List.range n).all (fun player => attractionDeckLegal format g player (c.attrs player)) then
    some (pregameV c n sh0 ml s)
  else none

theorem pregame_attractions_checked (format : AttractionFormat) (c : Cfg) (n : Nat) (sh0 ml)
    (s t : FC) :
    pregameWithAttractionFormat format c n sh0 ml s = some t ↔
      (∀ player < n, attractionDeckLegal format s.cc.c.ps.s.g player (c.attrs player) = true) ∧
        pregameV c n sh0 ml s = t := by
  simp only [pregameWithAttractionFormat]
  split <;> rename_i valid
  · simp_all [List.all_eq_true]
  · have invalid : ¬ ∀ player < n,
        attractionDeckLegal format s.cc.c.ps.s.g player (c.attrs player) = true := by
      simpa only [List.all_eq_true, List.mem_range] using valid
    simp [invalid]

/-! ## the variants' standing pieces on the loop's records -/

/-- 902.5b/313.6: in a Vanguard game a player's maximum hand size is seven plus their hand modifier (the
loop's Rules.maxHand, read by the cleanup discard, 514.1) -/
def vanguardMax (hm : Nat → Int) : Game → Nat → Option Nat := fun _ pl => some (7 + hm pl).toNat

/-- Carry the Vanguard hand modifier from pregame into the cleanup rules. -/
def configureVanguard (rules : Rules) (c : Cfg) : Rules :=
  if c.v = .vanguard then { rules with maxHand := vanguardMax c.hmod } else rules

def consTag : Nat := 79   -- Event.ext 79 [id]: a face-down conspiracy was turned face up (702.106c)

/-- 116.2j/702.106c/905.4a: turning face-down conspiracy card i face up is a special action its
controller may take any time they have priority (no timing beyond that, no stack): it leaves the face-down
record and gets a new timestamp (613.7j) -/
def consUp (i : Nat) : SAct where
  ok := fun _ g pl => g.objs.any (fun (o : GO) => o.p.id == i && o.zone == .command && o.p.ctrl == pl &&
                                           o.p.ctype.testBit SB.CT.conspiracy) && g.down.any (·.1 == i)
  h := fun _ g o => if o.p.id == i then { o with p := { o.p with ts := g.fresh } } else o
  hh := by intro _ _ o; dsimp only; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  dn := fun _ g => g.down.filter (·.1 != i)
  ev := fun _ _ => [Event.ext consTag [(i : Int)]]
  stamps := fun _ _ => 1

#guard
  let player (lost : Bool) : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost }
  let conspiracy (id : Nat) : GO :=
    { zone := .outside, owner := 0, p :=
      { id, ctrl := 0, name := 20 + id, tough := 0, damage := 0, dt := false, legend := false,
        ctype := 1 <<< SB.CT.conspiracy } }
  let setup : Cfg :=
    { consp := [(1, true), (2, true), (3, true)], agendaChoice := fun id => match id with
      | 1 => some ⟨6, false, [11]⟩
      | 2 => some ⟨6, true, [12, 13]⟩
      | 3 => some ⟨6, true, [11, 11]⟩
      | _ => none }
  let g := commandSetup setup
    { objs := [conspiracy 1, conspiracy 2, conspiracy 3], pls := [player false, player false, player false], fresh := 4 }
  let state (g : Game) : FC :=
    let ps : PS := { s := { g }, active := 0, holder := 0, passes := 0 }
    { pos := ⟨1, 0, .main1⟩, cc := { c := { ps, pools := [{}, {}, {}] } } }
  let flipped := (consUp 2).run 0 g
  let purge := CR.GameLeaveAll.purge 0 { g := { g with pls := [player true, player false, player false] } }
  let terminal := { g with pls := [player false, player true, player true] }
  (visibleAgenda 1 1 (state g)).isNone && (visibleAgenda 1 2 (state g)).isNone &&
    visibleAgenda 0 1 (state g) == some (21, [11]) &&
    visibleAgenda 0 2 (state g) == some (22, [12, 13]) &&
    (agendaNames g 3).isEmpty && visibleAgenda 1 2 (state flipped) == some (22, [12, 13]) &&
    (visibleAgenda 1 1 (state flipped)).isNone &&
    visibleAgenda 1 1 (state purge.g) == some (21, [11]) &&
    visibleAgendas 1 (state g) == [] &&
    visibleAgendas 1 (state terminal) == [(1, 21, [11]), (2, 22, [12, 13])]

end CR.PregameV
