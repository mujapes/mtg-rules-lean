import CR.PregameV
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
    team := g.team, tshare := g.tshare, emp := g.emp, sharedTurnOption := g.sharedTurnOption }

/-- the restarted game's FC before its 103 procedure: the old stack, pending triggers and combat are gone -/
def clearFC (g : Game) (s : FC) : FC :=
  { s with cc := { c := { s.cc.c with ps := { s.cc.c.ps with s := { s.cc.c.ps.s with g := g, stack := [], pend := [] } } },
                   prot := s.cc.prot } }

/-- 728.1, 728.1a, 728.5a: restart: the 103 procedure on the restarted record, the restarting player
first, the exempted commanders not put into the command zone -/
def restart (c : Cfg) (n ctl : Nat) (ex : List Nat) (sh0 : Nat → List Nat) (ml : Nat → List (List Nat) × List Nat) (s : FC) : FC :=
  let t := pregameV { c with power := some ctl, cmdrs := c.cmdrs.filter (fun i => !ex.contains i) } n sh0 ml
    (clearFC (restartG ex s.cc.c.ps.s.g) s)
  { t with pos := { t.pos with turn := 1, step := .untap } }   -- 728.4: the new game is at its first untap step

/-- 104.6 and 728.1: the new game record retains exactly the old game's
participation while resetting each player's life, poison and draw flags. -/
theorem restartG_participation (g : Game) (ex : List Nat) (pl : Nat) :
    ((restartG ex g).pls[pl]?).map (·.lost) = (g.pls[pl]?).map (·.lost) := by
  simp [restartG, newPl, Option.map_map, Function.comp_def]

/-- A restart hands the first untap step to the restarting controller. -/
theorem restart_first_turn (c : Cfg) (n ctl : Nat) (ex : List Nat) (sh0 ml) (s : FC) :
    (restart c n ctl ex sh0 ml s).pos = ⟨1, ctl % n, .untap⟩ ∧
      (restart c n ctl ex sh0 ml s).turnNo = 1 := ⟨rfl, rfl⟩

/-! ## subgames (730) -/

/-- a subgame and the game it interrupted (730.1a: the main game is discontinued, kept as it was) -/
structure Sub where
  main : FC
  sub : FC

/-- 728.6: restarting a subgame restarts only the subgame -/
def restartSub (c : Cfg) (n ctl : Nat) (ex : List Nat) (sh0 : Nat → List Nat) (ml : Nat → List (List Nat) × List Nat) (x : Sub) : Sub :=
  { x with sub := restart c n ctl ex sh0 ml x.sub }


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
    team := g.team, tshare := g.tshare, emp := g.emp,
    ext := fun t => if t = deckTag then g.ext deckTag else [],
    down := g.down.filter (fun d => (g.objs.filter (takes g)).any (·.p.id == d.1)) }

/-- the main game while the subgame runs: the objects taken are gone from it -/
def mainLeft (g : Game) : Game := { g with objs := g.objs.filter (fun o => !takes g o) }

/-- 730.2: start a subgame (randomly chosen starting player `c.start`, the 103 procedure) -/
def subStart (c : Cfg) (n : Nat) (sh0 : Nat → List Nat) (ml : Nat → List (List Nat) × List Nat) (s : FC) : Sub :=
  { main := { s with cc := { s.cc with c := setGame (mainLeft s.cc.c.ps.s.g) s.cc.c } },
    sub := pregameV { c with cmdrs := (s.cc.c.ps.s.g.objs.filter (fun o => o.zone == .command && o.cmdr.isSome)).map (·.p.id) } n sh0 ml
      (clearFC (subG s.cc.c.ps.s.g) s) }

/-- 730.5/730.5a-c: what returns to the main game: traditional cards the subgame has outside its command
zone go to their owners' main-game libraries; command-zone cards (vanguards, commanders, supplementary deck
cards) to the main-game command zone; everything else ceases to exist -/
def back (o : GO) : Option GO :=
  if !isCardO o then none
  else if o.zone == .command then some o
  else if o.p.nontrad then some { o with zone := .command }
  else some (toDeck o)

def subEnd (x : Sub) : FC :=
  let g := x.main.cc.c.ps.s.g
  let sg := x.sub.cc.c.ps.s.g
  { x.main with cc := { x.main.cc with c := setGame { g with objs := g.objs ++ sg.objs.filterMap back } x.main.cc.c } }

end CR.RestartSub
