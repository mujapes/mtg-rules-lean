import CR.PregameV
import CR.Canon
/-!
# W4: restarting the game (728, 104.6, 801.17) and subgames (730) as operations on whole game states

* `restartG ex g`: the game record of the new game: every card involved in the old game (any zone,
  phased-out and nontraditional cards included, 728.2), except the exempted ones `ex` (728.5), goes to
  its owner's library under its owner's control with its normal characteristics; tokens, emblems and
  spell copies cease to exist; every player still in the game is in the new one (104.6, 728.7, 801.17),
  with a fresh player record; no effect of the old game survives (it ended, 728.1).
* `restart c ctl ex ...`: the new game's turn-1 state: the 103 procedure of `PregameV.pregameV` with the
  controller of the restarting spell or ability as the starting player (728.1a); an exempted commander
  is not put into the command zone (728.5a) but keeps its commander designation (GO.cmdr).
* `Sub`: a subgame on top of the game it interrupts; `subStart` / `subEnd` build the subgame from the main
  game's libraries, supplementary decks, vanguards and commanders (730.2, 730.2a-c) and return the cards
  at its end (730.5, 730.5a-c); a subgame inside a subgame is the same operation on the inner game (730.6).
-/
namespace CR.RestartSub
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.Pregame CR.CZDeck CR.PregameV

/-- a card (not a token, an emblem or a copy of a spell) -/
def isCardO (o : GO) : Bool := !o.token && !o.emblem && !o.copy

/-- 728.2: the card as it starts the new game: in its owner's library, controlled by its owner, with its
normal characteristics (leaveP), no other component relation -/
def toDeck (o : GO) : GO :=
  { o with zone := .library, p := { leaveP o o.p with ctrl := o.owner }, cvo := none, partOf := none, rgn := [] }

/-- 728.2/728.5: the objects of the new game -/
def restartObjs (ex : List Nat) (l : List GO) : List GO :=
  (l.filter isCardO).map (fun o => if ex.contains o.p.id then o else toDeck o)

/-- a player record for a new game (life is set by the 103 procedure); a player who already left keeps
having left (104.6: only players still in the game begin the new one) -/
def newPl (p : SB.Pl) : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := p.lost }

/-- 728.1/728.2: the game record of the restarted game -/
def restartG (ex : List Nat) (g : Game) : Game :=
  let stillPlaying := fun o : GO => inGame g o.owner
  { objs := restartObjs ex (g.objs.filter stillPlaying), pls := g.pls.map newPl, fresh := g.fresh,
    outside := g.outside.filter stillPlaying,
    team := g.team, tshare := g.tshare, emp := g.emp, sharedTurnOption := g.sharedTurnOption,
    tbase := g.tbase, trgT := g.trgT, kwT := g.kwT
    ext := fun tag =>
      if tag == combatRangeTag then turnCombatRangeRows g
      else if tag == singleDefenderCombatTag || tag == grandMeleeTag then g.ext tag
      else if tag = ReplGame.commanderOutsideTag then ReplGame.commanderFormatRows g else [] }

/-- A restarted game retains the table's combat options while clearing
combat-specific state. -/
theorem restartG_keeps_combat_options (ex : List Nat) (g : Game) :
    (restartG ex g).ext combatRangeTag = turnCombatRangeRows g ∧
    (restartG ex g).ext singleDefenderCombatTag = g.ext singleDefenderCombatTag ∧
    (restartG ex g).reatk = [] := by
  simp [restartG, singleDefenderCombatTag]

theorem restartG_keeps_grand_melee (ex : List Nat) (g : Game) :
    isGrandMelee (restartG ex g) = isGrandMelee g := by
  simp [isGrandMelee, restartG, grandMeleeTag, singleDefenderCombatTag]

/-- Start with empty per-game state while retaining the rules and layer readers. -/
def clearFC (g : Game) (s : FC) : FC :=
  let old := s.cc.c.ps.s
  let fresh : WG := {
    g, pt := old.pt, ptIdem := old.ptIdem, tyOf := old.tyOf, ty := old.ty, tyS := old.tyS
    wmore := old.wmore, wonce := old.wonce, wmode := old.wmode, wlegal := old.wlegal, wif := old.wif }
  let ps : PS := {
    s := fresh, active := s.pos.active, holder := s.pos.active, passes := 0, stepDone := true }
  { pos := ⟨1, s.pos.active, .untap⟩, cc := { c := { ps, pools := List.replicate g.pls.length {} } } }

/-- With the usual seven-card opening hand, record a short starting library
even if later mulligan or pregame actions change the available cards. -/
def shortOpeningLibrary (c : Cfg) (g : Game) (seat : Nat) : Bool :=
  handN c seat == 7 && decide ((g.objs.filter (isLib seat)).length < 7)

def markShortOpeningLibraries (c : Cfg) (before after : Game) : Game :=
  { after with pls := after.pls.zipIdx.map fun (player, seat) =>
    { player with drewEmpty := player.drewEmpty || shortOpeningLibrary c before seat } }

theorem short_opening_library_mark (c : Cfg) (before after : Game) (seat : Nat) (player : SB.Pl)
    (present : after.pls[seat]? = some player)
    (short : shortOpeningLibrary c before seat = true) :
    ((markShortOpeningLibraries c before after).pls[seat]?).any (·.drewEmpty) = true := by
  simp [markShortOpeningLibraries, List.getElem?_zipIdx, present, short]

/-- 728.1, 728.1a, 728.5a: restart: the 103 procedure on the restarted record, the restarting player
first, the exempted commanders not put into the command zone -/
def restart (c : Cfg) (n ctl : Nat) (ex : List Nat) (sh0 : Nat → List Nat) (ml : Nat → List (List Nat) × List Nat) (s : FC) : FC :=
  let config := { c with power := some ctl, cmdrs := c.cmdrs.filter (fun i => !ex.contains i) }
  let g := restartG ex s.cc.c.ps.s.g
  let t := pregameV config n sh0 ml (clearFC g s)
  let opening := markShortOpeningLibraries config g t.cc.c.ps.s.g
  { t with cc := { t.cc with c := setGame opening t.cc.c } }

/-- Finish the restarting effect in the new game before priority.
Its events can create waiting triggers for the first priority window. -/
def restartThen (R : Rules) (c : Cfg) (ctl : Nat) (ex : List Nat)
    (sh0 : Nat → List Nat) (ml : Nat → List (List Nat) × List Nat)
    (following : EffI) (s : FC) : FC :=
  let game := restart c R.table.n ctl ex sh0 ml s
  let original := game.cc.c.ps.s
  let resolved := sxoRun { original with g := following.run original.g }
  let cc := { game.cc with c := { game.cc.c with ps := { game.cc.c.ps with s := resolved } } }
  { game with cc := trigC R.abil R.tmore R.tonce original.g cc }

theorem restart_then_before_priority (R : Rules) (c : Cfg) (ctl : Nat) (ex sh0 ml)
    (following : EffI) (s : FC) :
    let fresh := restartThen R c ctl ex sh0 ml following s
    fresh.pos.step = .untap ∧ fresh.cc.c.ps.stepDone = true ∧
      fresh.cc.c.ps.holder = ctl % R.table.n := ⟨rfl, rfl, rfl⟩

/-- 104.6 and 728.1: the new game record retains exactly the old game's
participation while resetting each player's life, poison and draw flags. -/
theorem restartG_participation (g : Game) (ex : List Nat) (pl : Nat) :
    ((restartG ex g).pls[pl]?).map (·.lost) = (g.pls[pl]?).map (·.lost) := by
  simp [restartG, newPl, Option.map_map, Function.comp_def]

/-- 801.17: a limited range changes neither the participants nor
the cards collected by a restart. -/
theorem restartG_ignores_ranges (g : Game) (ex : List Nat) (ranges : Nat → Option Nat) :
    let configured := restartG ex (withCombatRanges g ranges)
    let ordinary := restartG ex g
    configured.pls = ordinary.pls ∧ configured.objs = ordinary.objs ∧
      configured.outside = ordinary.outside := ⟨rfl, rfl, rfl⟩

/-- A restart hands the first untap step to the restarting controller. -/
theorem restart_first_turn (c : Cfg) (n ctl : Nat) (ex : List Nat) (sh0 ml) (s : FC) :
    (restart c n ctl ex sh0 ml s).pos = ⟨1, ctl % n, .untap⟩ ∧
      (restart c n ctl ex sh0 ml s).turnNo = 1 := ⟨rfl, rfl⟩

/-! ## subgames (730) -/

/-- a subgame and the game it interrupted (730.1a: the main game is discontinued, kept as it was) -/
structure Sub where
  main : FC
  sub : FC
  imported : List (Nat × Nat) := []

def outsideImports (g : Game) : List (Nat × Nat) :=
  g.evs.filterMap fun
    | .zone old new .outside _ => some (old, new)
    | _ => none

def subgameImports (x : Sub) : List (Nat × Nat) :=
  (x.imported ++ outsideImports x.sub.cc.c.ps.s.g).eraseDups

/-- 728.6: restarting a subgame restarts only the subgame -/
def restartSub (c : Cfg) (n ctl : Nat) (ex : List Nat) (sh0 : Nat → List Nat) (ml : Nat → List (List Nat) × List Nat) (x : Sub) : Sub :=
  { x with sub := restart c n ctl ex sh0 ml x.sub, imported := subgameImports x }


/-- 730.2/730.2b/c: a main-game object the subgame takes: a library card, or a commander / vanguard in the
command zone; 730.2a: the supplementary decks (face-down cards in a deck record) -/
def takes (g : Game) (o : GO) : Bool :=
  o.zone == .library ||
  (o.zone == .command && (o.cmdr.isSome || o.p.ctype.testBit SB.CT.vanguard ||
    ([kPlanar, kScheme, kAttr].any (fun k => (List.range g.pls.length).any (fun pl => (deck g k pl).contains o.p.id)))))

/-- the subgame's record: the objects taken (library cards stay library cards, command cards stay in the
command zone), all other main-game objects and the cards outside the main game outside the subgame
(730.4), fresh players (730.4b), the decks' records, nothing else (730.1b) -/
def subG (g : Game) : Game :=
  { objs := g.objs.filter (takes g), pls := g.pls.map newPl, fresh := g.fresh,
    outside := g.objs.filter (fun o => !takes g o) ++ g.outside,
    team := g.team, tshare := g.tshare, emp := g.emp, sharedTurnOption := g.sharedTurnOption,
    tbase := g.tbase, trgT := g.trgT, kwT := g.kwT,
    ext := fun t => if t = deckTag then g.ext deckTag
      else if t = ReplGame.commanderOutsideTag then ReplGame.commanderFormatRows g else [],
    down := g.down.filter (fun d => (g.objs.filter (takes g)).any (·.p.id == d.1)) }

theorem subgame_players (g : Game) (player : Nat) :
    inGame (subG g) player = inGame g player := by
  simp only [inGame, subG, List.getElem?_map]
  cases g.pls[player]? <;> rfl

/-- the main game while the subgame runs: the objects taken are gone from it -/
def mainLeft (g : Game) : Game := { g with objs := g.objs.filter (fun o => !takes g o) }

/-- 730.2a: the shuffle input orders only the remaining cards of the
main-game deck. Face-up cards belong to the suspended main game. -/
def subDeckOrder (g : Game) (kind player : Nat) (proposed : List Nat) : List Nat :=
  let remaining := deck g kind player
  let available := proposed.filter (remaining.contains ·)
  if available.isPerm remaining then available else remaining

theorem sub_deck_order_perm (g : Game) (kind player : Nat) (proposed : List Nat) :
    (subDeckOrder g kind player proposed).Perm (deck g kind player) := by
  unfold subDeckOrder
  dsimp only
  split
  · rename_i accepted
    exact List.isPerm_iff.mp accepted
  · exact List.Perm.refl _

/-- The subgame starts with the command-zone objects actually taken
from the main game. The caller supplies the new shuffle and start outcomes. -/
def subgameCfg (c : Cfg) (g : Game) : Cfg :=
  { c with
    matchStart := none
    power := none
    side := []
    consp := []
    cmdrs := (g.objs.filter (fun o => o.zone == .command && o.cmdr.isSome)).map (·.p.id)
    vang := (g.objs.filter (fun o => o.zone == .command && o.p.ctype.testBit SB.CT.vanguard)).map (·.p.id)
    plan := fun player => subDeckOrder g kPlanar player (c.plan player)
    schemes := fun player => subDeckOrder g kScheme player (c.schemes player)
    attrs := fun player => subDeckOrder g kAttr player (c.attrs player) }

theorem subgame_planar_order_uses_remaining (c : Cfg) (g : Game) (player : Nat) :
    ((subgameCfg c g).plan player).Perm (deck g kPlanar player) :=
  sub_deck_order_perm g kPlanar player (c.plan player)

/-- 730.2: start a subgame (randomly chosen starting player `c.start`, the 103 procedure) -/
def subStart (c : Cfg) (n : Nat) (sh0 : Nat → List Nat) (ml : Nat → List (List Nat) × List Nat) (s : FC) : Sub :=
  let g := s.cc.c.ps.s.g
  let sub := pregameV (subgameCfg c g) n sh0 ml (clearFC (subG g) s)
  let subGame := markShortOpeningLibraries c g sub.cc.c.ps.s.g
  { main := { s with cc := { s.cc with c := setGame (mainLeft g) s.cc.c } },
    sub := { sub with cc := { sub.cc with c := setGame subGame sub.cc.c } } }

def isSupplementaryMember (g : Game) (id : Nat) : Bool :=
  [kPlanar, kScheme, kAttr].any (fun kind =>
    (List.range g.pls.length).any (fun player => (deck g kind player).contains id))

def returnsFromCommand (o : GO) : Bool := o.cmdr.isSome || o.p.ctype.testBit SB.CT.vanguard

/-- 730.5b/c: the vanguard and any commander still in the command
zone return to the main command zone. Other traditional cards go back
to their owners' libraries if they were outside the subgame command zone. -/
def back (o : GO) : Option GO :=
  if !isCardO o then none
  else if o.zone == .command then if returnsFromCommand o then some o else none
  else if o.p.nontrad then none
  else some (toDeck o)

/-- 730.5a: preserve the remaining deck order, then place every
displaced surviving card at the bottom of the deck it came from. -/
def returnedDeck (main sub : Game) (kind player : Nat) : List Nat :=
  let original := deck main kind player
  let survives := fun id => sub.objs.any (fun o => o.p.id == id && isCardO o)
  let remaining := (deck sub kind player).filter (fun id => original.contains id && survives id)
  remaining ++ original.filter (fun id => !remaining.contains id && survives id)

def shuffledReturnedDeck (main sub : Game) (kind player : Nat) (proposed : List Nat) : List Nat :=
  let cards := returnedDeck main sub kind player
  if proposed.isPerm cards then proposed else cards

theorem shuffled_returned_deck_perm (main sub : Game) (kind player : Nat) (proposed : List Nat) :
    (shuffledReturnedDeck main sub kind player proposed).Perm (returnedDeck main sub kind player) := by
  unfold shuffledReturnedDeck
  dsimp only
  split
  · rename_i accepted
    exact List.isPerm_iff.mp accepted
  · exact List.Perm.refl _

def returnSupplementary (main : Game) (o : GO) : Option GO :=
  if isCardO o && isSupplementaryMember main o.p.id then
    some { (toDeck o) with zone := .command }
  else back o

private def supplementaryExample (order : List Nat) : Game :=
  let card (id : Nat) : GO :=
    let profile : SB.Perm :=
      { id := id, ctrl := 0, tough := 0, damage := 0, dt := false, legend := false, name := id, ctype := 2 ^ SB.CT.scheme }
    { zone := .command, token := false, copy := false, owner := 0, p := profile }
  { objs := [card 1, card 2, card 3]
    pls := [{ life := 20, poison := 0, drewEmpty := false, lost := false }]
    ext := setL deckTag kScheme 0 order (fun _ => []) }

example : subDeckOrder (supplementaryExample [1, 2]) kScheme 0 [3, 2, 1] = [2, 1] := by decide

example : returnedDeck (supplementaryExample [1, 2, 3]) (supplementaryExample [2, 1]) kScheme 0 =
    [2, 1, 3] := by decide

example : shuffledReturnedDeck (supplementaryExample [1, 2, 3]) (supplementaryExample [2, 1])
    kScheme 0 [3, 1, 2] = [3, 1, 2] := by decide

/-- 730.4a: reconstruct the main-game departures from the provenance
of cards actually brought into the subgame. Cards merely outside the
subgame do not leave their main-game zones. -/
def subgameMainDepartures (x : Sub) : List Event :=
  let main := x.main.cc.c.ps.s.g
  (subgameImports x).filterMap fun (old, new) =>
    (objById main old).map (fun card => .zone old new card.zone .outside)

def subgameMainObjects (x : Sub) : List GO :=
  x.main.cc.c.ps.s.g.objs.filter (fun o => !(subgameImports x).any (fun p => p.1 == o.p.id))

theorem imported_original_leaves_main (x : Sub) (o : GO) (new : Nat)
    (imported : (o.p.id, new) ∈ subgameImports x) :
    o ∉ subgameMainObjects x := by
  have removed : (subgameImports x).any (fun p => p.1 == o.p.id) = true :=
    List.any_eq_true.mpr ⟨(o.p.id, new), imported, by simp⟩
  simp [subgameMainObjects, removed]

theorem subgame_departure_record (x : Sub) (old new : Nat) (original : GO)
    (imported : (old, new) ∈ subgameImports x)
    (found : objById x.main.cc.c.ps.s.g old = some original) :
    .zone old new original.zone .outside ∈ subgameMainDepartures x := by
  apply List.mem_filterMap.mpr
  exact ⟨(old, new), imported, by simp [found]⟩

def subEnd (x : Sub) (deckOrder : Nat → Nat → List Nat := fun _ _ => []) : FC :=
  let g := x.main.cc.c.ps.s.g
  let sg := x.sub.cc.c.ps.s.g
  let stores := [kPlanar, kScheme, kAttr].foldl (fun ext kind =>
    (List.range g.pls.length).foldl (fun ext player =>
      setL deckTag kind player (shuffledReturnedDeck g sg kind player (deckOrder kind player)) ext) ext) g.ext
  let removed := fun id => isSupplementaryMember g id
  let turnedDown := (sg.objs.filter (fun o => isCardO o && removed o.p.id)).map (fun o => fdRow o.p.id)
  let resumed := { g with
    objs := subgameMainObjects x ++ sg.objs.filterMap (returnSupplementary g)
    outside := g.outside.filter (fun o => !(subgameImports x).any (fun p => p.1 == o.p.id))
    fresh := max g.fresh sg.fresh
    ext := stores
    down := g.down.filter (fun row => !removed row.1) ++ turnedDown }
  { x.main with cc := { x.main.cc with c := setGame resumed x.main.cc.c } }

/-- Run the subgame on the canonical loop while the interrupted game waits. -/
def runSubgame (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (attacked : Bool)
    (inputs : List FIn) (base : Nat → Int × Int) (ptab : Nat → List CR.UNowPT.PAb)
    (tf : Nat → Option Nat) (x : Sub) : Sub :=
  { x with sub := CR.Canon.crun R ctr cpy dest tgt legal X attacked inputs base ptab tf x.sub,
           imported := subgameImports x }

/-- Return cards and shuffle each main-game library only after the subgame
ends. The supplied orders represent the outcomes of the shuffles. -/
def resumeSubgame (n : Nat) (shuffleOrder : Nat → List Nat) (x : Sub)
    (commandOrder : Nat → Nat → List Nat := fun _ _ => []) : Option FC :=
  if gameOver n x.sub then
    let resumed := subEnd x commandOrder
    let g := (List.range n).foldl (fun g player => shuffle player (shuffleOrder player) g)
      resumed.cc.c.ps.s.g
    some { resumed with cc := { resumed.cc with c := setGame g resumed.cc.c } }
  else none

/-- 730.4a/730.5: identify main-game triggers in the suspended
position, then queue them only after the interrupted effect finishes. -/
def resumeSubgameAfter (n : Nat) (shuffleOrder : Nat → List Nat) (x : Sub)
    (finish : FC → FC) (abil : GO → List GPat)
    (extra : Game → List (Waiting (Nat × Nat) → Nat)) (once : (Nat × Nat) → Bool) : Option FC := do
  let resumed ← resumeSubgame n shuffleOrder x
  let before := x.main.cc.c.ps.s.g
  let departed := { before with objs := subgameMainObjects x }
  let events := subgameMainDepartures x
  let waiting := (trigNew abil extra once before departed events).filter
    (fun trigger => x.main.cc.c.ps.s.wif trigger.ab departed)
  let complete := finish resumed
  let c := complete.cc.c
  let current := c.ps.s
  let recorded : Game := { current.g with evs := current.g.evs ++ events }
  some { complete with cc := { complete.cc with c :=
    { c with ps := { c.ps with s := { current with g := recorded, pend := current.pend ++ waiting } } } } }

theorem resume_subgame_defers_departure_triggers (n : Nat) (shuffleOrder : Nat → List Nat)
    (x : Sub) (finish : FC → FC) (abil : GO → List GPat)
    (extra : Game → List (Waiting (Nat × Nat) → Nat)) (once : (Nat × Nat) → Bool)
    (playing : gameOver n x.sub = false) :
    resumeSubgameAfter n shuffleOrder x finish abil extra once = none := by
  simp [resumeSubgameAfter, resumeSubgame, playing]

theorem subgame_starts_with_independent_window (c : Cfg) (n : Nat) (sh0 ml) (s : FC) :
    let sub := (subStart c n sh0 ml s).sub
    sub.pos.step = .untap ∧ sub.cc.c.ps.s.stack = [] ∧ sub.cc.c.ps.s.dels = [] ∧
      sub.cc.c.ps.s.etg = [] ∧ sub.cc.c.ps.s.efresh = 0 ∧ sub.cc.c.ps.s.plog = [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem run_subgame_keeps_main (R ctr cpy dest tgt legal X attacked inputs base ptab tf) (x : Sub) :
    (runSubgame R ctr cpy dest tgt legal X attacked inputs base ptab tf x).main = x.main := rfl

theorem waiting_subgame_cannot_resume (n : Nat) (shuffleOrder : Nat → List Nat) (x : Sub)
    (live : gameOver n x.sub = false) : resumeSubgame n shuffleOrder x = none := by
  simp [resumeSubgame, live]

theorem returned_card_ids_remain_fresh (x : Sub) :
    x.sub.cc.c.ps.s.g.fresh ≤ (subEnd x).cc.c.ps.s.g.fresh :=
  Nat.le_max_right _ _

end CR.RestartSub
