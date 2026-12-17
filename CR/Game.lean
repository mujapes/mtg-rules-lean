import CR.Replace
import CR.Casting
import CR.SBA
import CR.Layers
import CR.LayerPass
import CR.LayerMap
import CR.Events
import CR.Linked
import CR.Turn
import CR.PassRel
import CR.SortFilter
import CR.StickerTrace
import CR.Window
import CR.Range
/-!
# One game state for all zones — state-based actions across zones

Objects in every zone; the battlefield is a *view* (`bfView`) used by SBA.lean's rules.
Adds what needed all zones:
* 704.5d a token in a zone other than the battlefield ceases to exist
* 704.5e a copy of a spell outside the stack ceases to exist
* 704.5f-k,m,s: permanents that die/are sacrificed/put into the graveyard really move there
  (zone change; a token that moves there then ceases at the next check)
Termination over ALL game states: measure = 2·(battlefield weight) + objects about to
cease + players still in the game.
400.7: a moved object gets a fresh id and a zone event is emitted (run_fresh).
-/
namespace CR.Gm
open CR.SB

/-- 115.1: a target: an object (by id) or a player (by seat) -/
inductive Tgt where
  | obj (id : Nat) | pl (seat : Nat)
deriving DecidableEq, Repr

/-- A permanent can copy an inset spell independently of its physical card layout. -/
structure CopiedInset where
  id : Nat
  layout : Nat
  profile : Option Perm

structure GO where
  zone  : Zone
  token : Bool := false
  copy  : Bool := false      -- a copy of a spell (or of a card), 704.5e
  owner : Nat := 0           -- 108.3 owner (800.4a); control is p.ctrl
  p     : Perm
  emblem : Bool := false     -- 114.5 (R17): an emblem: neither a card nor a permanent (CardWords.isCard)
  nrm : Option Perm := none  -- R96 (bundle B1, sections 709 to 723): the card's NORMAL characteristics, present exactly for a card printed with alternative sets of characteristics (card data, never changed by the loop); the set in use is the one written in p (GO.altUp)
  alt : List Perm := []      -- R96: the alternative sets of characteristics printed on the card, in order (split: left half, right half; double-faced: the back face; adventurer/omen/prototype/preparation: the inset frame)
  cmdr : Option Nat := none  -- 903.3 (R108): commander designation (the commander key; kept by every zone change, which copies the object: 903.3 the designation is a property of the card)
  cvo : Option Perm := none  -- W1 (613.2/707.2, layer 1): the object's own characteristics while a copy effect has written another object's copiable values into p (none = not copying); the battlefield mover restores them when it leaves (400.7: the new object is not a copy)
  rgn : List Nat := []       -- W1 (701.19a/614.8): regeneration shields on this permanent, each by the Game.cleanups value when created ("the next time it would be destroyed this turn": only one made this turn, 514.2, is alive); a new object (400.7) has none
  partOf : Option Nat := none   -- W1b (GO.parts, 713.4, 713.8, 731.2, 731.3): this card is a component of the melded or merged permanent with id i (that object carries the characteristics, 713.4/731.2); a component sits in zone .phased, which every reader of the battlefield already treats as not there, and goes to the zone the permanent went to when it leaves the battlefield (the SBA round, Gm.act)
  lay : Nat := 0             -- R96: the card's layout (Gm.Lay: 0 = ordinary, split, fuse split, flip, nonmodal DFC, modal DFC, adventurer, omen, prototype, preparation, meld)
  copiedInset : Option CopiedInset := none
  preparedLink : Option (Nat × Nat) := none  -- source permanent and original exile-copy identity

/-- 603.7 a delayed triggered ability waiting in the game: controller, source, which of the source's
triggered abilities it is (its effect), lasting (stated duration, 603.7b), born (Game.evs length when
created: only later events can trigger it, 603.7a), its trigger event -/
inductive DDur where
  | once        -- 603.7b: no stated duration: triggers only the next time its event occurs
  | game        -- 611.2a: stated duration with no end: the rest of the game
  | eot         -- 603.7b/514.2: "this turn" / "until end of turn": ends in cleanup
  | while (c : List GO → List Pl → Bool)   -- 611.2b: "for as long as [condition]": ends once c is false
                                          -- (any condition on the objects and players; Game holds DTs, so not Game itself)

/-- 611.2b, the common case: "for as long as o remains on the battlefield" (400.7: o leaving ends it) -/
def DDur.tie (o : Nat) : DDur := .while (fun os _ => os.any (fun x => x.p.id == o && x.zone == .battlefield))

def DDur.isEot : DDur → Bool | .eot => true | _ => false
def DDur.isOnce : DDur → Bool | .once => true | _ => false

/-- what EffI.delay states: the duration, and (603.7c) the object the trigger refers to with the
zone it is expected in -/
structure DOpt where
  dur : DDur
  ref : Option (Nat × Zone) := none

structure DT where
  ctrl : Nat
  src : Nat
  k : Nat
  dur : DDur
  ref : Option (Nat × Zone) := none   -- 603.7c
  uid : Nat := 0     -- which delayed trigger this is: a fresh number given when it joins the game (WG.dfresh)
  tag : Nat := 0     -- Game.cleanups when it was created ("this turn" lasts until the next cleanup, 514.2)
  born : Nat
  pat : Event → Bool

/-- 613.1f a layer-6 effect in the game: the object it applies to, the effect on its keyword bits,
its duration (611.2: same kinds as delayed triggers, DDur; .once counts as no stated end) and
tag = Game.cleanups when created (an .eot effect ends at the next cleanup, 514.2) -/
structure KE where
  id : Nat
  e : CEff Nat
  dur : DDur := .game
  tag : Nat := 0
  p : List (Nat × Nat) → List (Nat × Nat) := fun l => l   -- GAPS 137: the same effect on the parameterised keyword list (same layer/timestamp, 613.7)

/-- 712.8/711.4 (R31, GAPS 331): the copiable characteristics of the face now up that the loop writes
into a permanent when it is turned over (card data supplied by the transforming effect): keyword
bits (layer-6 base), parameterised keywords, colour (layer-5 base), printed types (layer-4 base) -/
structure FaceC where
  kw : Nat
  kwp : List (Nat × Nat) := []
  color : Nat
  tyP : Option (Nat × Bool × List Nat)

/-- W3 (603.2, 702.1): the part of the game a trigger condition reads (a Game field cannot mention
Game itself): objects, players, the event log with the start of this turn, the active player and the
extension store -/
structure GV where
  objs : List GO
  pls : List Pl
  evs : List Event
  tst : Nat
  apl : Nat
  ext : Nat → List (List Int)
  kw : Nat → List (Nat × Nat) := fun _ => []   -- live parameterised keyword instances of object id (kwP6)
  kwb : Nat → Nat := fun _ => 0   -- live keyword bits of object id (kw6)
  pctr : Nat → Nat → Nat := fun _ _ => 0   -- W3b: player counters (Game.pctr: rad, energy, ...)
  cleanups : Nat := 0   -- W3b: Game.cleanups (turn tag)
  onTurn : Nat → Nat → Bool := (· == ·) -- turn representative and seat being tested
  stackCreature : Nat → Option Bool := fun _ => none -- current creature type of a spell
  paidAdditions : Nat → List Nat := fun _ => []

/-- W3 (702.1, 603.2, 113.6k): one row of the triggered-keyword table. An object with a keyword
instance (flag, parameter) in its live parameterised keyword list (kwP6, layer 6) in zone `zone`
triggers when `pat view object parameter event` is `some x`; x = the object or player the
ability refers to ("that creature", "that player"), carried in the trigger's stack key -/
structure KT where
  flag : Nat
  zone : Zone := .battlefield
  pat : GV → GO → Nat → Event → Option Nat
  perPlayerBegin : Bool := false  -- 805.4d: the trigger refers to an individual player taking the step

/-- 613.1d layer 4 value: card-type bits, creature bit, subtypes -/
structure TyV where
  ctype : Nat
  cre : Bool
  subs : List Nat

/-- The endpoints and their controllers when the attacker acquired this battle as a target. -/
structure BattleAttack where
  attacker : Nat
  attackerController : Nat
  battle : Nat
  battleController : Nat

structure Game where
  objs : List GO
  pls  : List Pl
  fresh : Nat := 0              -- 400.7: next new object id
  evs  : List Event := []       -- events emitted so far (Events.lean; triggers read them)
  keep : Nat → Nat := fun _ => 0   -- 704.5j player choice (SB.G.keep)
  out : List (Nat × Bool) := []    -- 702.26 phased-out permanents (id, phased out directly?)
  down : List (Nat × (Int × Int) × Nat) := []  -- 708 face-down: (id, (P/T, keyword bits)) of its face-down profile
  pteffs : List (Nat × Int × Int × Bool) := []   -- 613.4b P/T-setting effects in timestamp order: (object id, power, toughness, until end of turn?)
  teffs : List (Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool)) := []   -- 613.1d type-changing effects in timestamp order: (object id, set all types?, card-type bits, creature?, subtypes, until end of turn?, existing subtypes it removes first ("loses all other creature types", 701.72a ruling))
  tord : Nat × Nat → Nat := fun _ => 0   -- 603.3b: each player's chosen order among their own waiting triggers (lower first; ties keep the order they triggered in)
  atkB : List BattleAttack := []   -- 310.11 and 704.5x/y: live combat links, resolved against each SBA round
  joinAtk : List (Nat × Nat × Nat) := []   -- 508.4: (id, target kind, target) put onto the battlefield attacking, in order; combat absorbs new entries
  sevs : List Event := []   -- events of SBA rounds (704); kept apart from evs because the 117.5 window already collects their triggers (GameWin.wstep)
  picks : Nat × Nat → Nat := fun _ => 0   -- 608.2d: option each player picked for choice key k (loop input FIn.order ch)
  rnd : Nat → Nat := fun _ => 0   -- 701.24-style random order: the key the shuffler gives each object id (lower = nearer the top among cards put on the bottom together)
  fcast : List (Nat × Nat × Option Zone) := []   -- 608.2g/601.3: (player, object id, where it goes if not cast) the player may cast now during the resolution that granted it (FIn.castC in the loop's free-cast window)
  disc : List (Nat × Nat) := []   -- 701.57b: (player, card) discovered cards, recorded whether or not cast
  hostC : Nat → Nat := fun _ => 0   -- 303.4f player choice: the host its controller picks for Aura card t entering by an effect that names none
  dnew : List DT := []   -- 603.7a: delayed triggers just created by a resolving effect; trigC moves them to WG.dels
  cleanups : Nat := 0     -- 514.2: number of cleanup turn-based actions so far (ends "this turn" delayed triggers)
  drefs : List ((Nat × Nat) × Nat × Zone) := []
  outside : List GO := []   -- 400.11: cards outside the game (sideboard, Lessons, wish targets, companion; 400.11a), by owner (GO.owner), zone .outside
  ceffs : List (Nat × Bool × Nat × Bool) := []   -- 613.1e layer-5 colour effects in timestamp order: (object id, "becomes" (sets) vs "is also" (adds), colour bits, until end of turn?)
  ctleffs : List (Nat × Nat × DDur) := []   -- 613.1b layer-2 control-changing effects in timestamp order: (object id, new controller, duration); EffI.control adds one
  kweffs : List KE := []   -- 613.1f layer-6 effects in the game, e.g. "loses all abilities" (until end of turn: removed by cleanup)   -- 603.7c: fired delayed triggers (stack key) and the object + zone they refer to
  -- R13 (GAPS 306): random results are inputs of the game, read by the loop's EffI.look (like rnd/picks:
  -- every theorem holds for every value of these fields)
  dieO : Nat → Nat → Nat := fun _ _ => 1   -- 706.1a/706.2: natural result of the n-th die roll of the game with an s-sided die (dieO n s)
  coinO : Nat → Bool := fun _ => true      -- 705.1: result of the n-th coin flip of the game (true = heads)
  nRand : Nat := 0                         -- 705/706: die rolls + coin flips made so far (the index into dieO / coinO)
  links : CR.Linked.Ledger := []          -- 607.2: the linked-ability ledger (CR.Linked: object id, pair, what the first ability did: card, object or chosen value)
  dpile : List (Nat × Nat × Nat) := []   -- 406.4 (R26, GAPS 320): face-down exiled card id and its pile key (when, how: given by the exiling effect)
  dlook : List (Nat × Nat) := []   -- 406.3/406.4 (R26): (player, object id): the player may look at that face-down card
  xq : List TurnPos := []   -- 500.9 (R26, GAPS 316): steps/phases added after an earlier one still waiting to be taken, next first
  tdone : List (Nat × Nat × (Nat × Nat)) := []   -- 603.2h (R26, GAPS 332): "only once each turn" ledger: (turn tag = cleanups when taken, controller, ability key) whose action was taken; written by the resolving effect (EffI.book)
  pctr : Nat → Nat → Nat := fun _ _ => 0   -- 122.1/107.14/107.17a (R14, GAPS 306): counters on players other than poison, pctr player kind = how many (energy, tickets, experience, rad)
  dkwp : List (Nat × List (Nat × Nat)) := []   -- 708.2a/701.58a (R27, GAPS 330a): (id, keyword parameters of its face-down profile, e.g. cloak's (ward, 2)); read by kwP6 while the id is in Game.down
  tback : List (Nat × Nat) := []   -- 712.8/701.27a/701.28a (R27, GAPS 331): (id, turns) of permanents whose BACK face is up (CR/TransformLoop: transform/convert as bookkeeping, P/T layer ptTF)
  txt : List (Nat × Nat × Nat × Nat) := []   -- 612/613.1c (R27, GAPS 331): text-changing effects in timestamp order: (object id, word use code, word a, word b) (CR/TransformLoop.wordNow)
  altp : List (Nat × Nat) := []   -- 601.2b/601.2f (R30, GAPS 336): (spell id, index of the alternative cost paid for it), written by the loop's castC as the cast goes through; the resolving effect reads it ("if its cleave cost was paid", 702.148b)
  tst : Nat := 0   -- 500.1/514.2 (R30, GAPS 336 (2)): length of evs when the current turn's events began (set at cleanup, 514.2); "this turn" = evs.drop tst
  spent : List (Nat × Nat) := []   -- 601.2h/702.191a (R30, GAPS 340 (1)): (spell id, total amount of mana spent to cast it), written by the loop's castC as the cast goes through
  addp : List (Nat × List Nat) := []   -- 601.2b/702.33d (R30, GAPS 337 (3)): (spell id, additional costs paid for it), written by castC; a permanent finds its spell through the zone event stack -> battlefield (400.7)
  exh : List (Nat × Nat × Nat × Nat) := []   -- 702.177a/b (R30, GAPS 337 (2)): game-long ledger of "activate only once" abilities activated: (player, source id, ability index, turn tag = cleanups)
  sxo : List (Nat × Option Cost) := []   -- 701.65a/608.2 (R31, GAPS 324): stack objects the resolving effect exiles (spell id, and for a card the cost its owner may cast it for while it remains exiled); applied and cleared by the loop right after the effect (GameValidStackP4.sxoRun)
  lcast : List (Nat × Nat × Cost) := []   -- 701.65a/601.3 (R31, GAPS 324): lasting cast permissions: (player, exiled object id, cost paid rather than its mana cost); ends when the object leaves exile (400.7 new id)
  lcastT : List (Nat × Nat × Bool × Bool) := []   -- 702.170d/702.143a,d (R31): restrictions on a lasting permission: (object id, turn tag = cleanups when given, only on a later turn?, only at sorcery timing?)
  xturns : List Nat := []   -- 500.7 (R31, GAPS 337 (4)): players owed extra turns created by effects, most recently created first; the loop gives the next turn to the first one still in the game (GameValidAllP1.advanceG) and removes it (GameValidAllP2.withXT)
  goad : List (Nat × Nat × Nat) := []   -- 701.15a-c (R91, GAPS 364): goad designations (creature id, goading player, turn tag = cleanups when goaded); several players may goad one creature (701.15c)
  dstore : List (Nat × Nat × Nat) := []   -- 706.8a-b (R91, GAPS 364): stored die results on permanents (permanent id, die sides, value), oldest first
  blkd : List (Nat × Bool) := []   -- 509.1h (R91, GAPS 365): blocked status fixed at the declare-blockers step (attacker id, blocked?)
  tlands : Nat := 0   -- 701.18a/305.2 (R92, unblock row 4): total lands played this turn; written by the loop's land play (landC), reset when a turn starts (Gm.untapStepG / phUntap). Spells cast and attacks this turn are read from the event log (evs.drop tst)
  landSeats : List Nat := []   -- 805.4c: seat of each land play this turn
  rvl : List (Nat × Option Nat) := []   -- 701.20/701.20e (R93, unblock row 5): cards revealed or looked at, oldest first: (object id, none = shown to all players (reveal), some p = shown only to player p (look)); written by the reveal/look effects (CR/CovR93, EffI.book), never by a zone change (701.20b); keyed by object id, so a card that changes zones (400.7, 701.20d) is a new object without the entry
  crewd : List (Nat × List Nat) := []   -- 702.184a (R31, GAPS 338 (1)): (source id, the creatures tapped for its latest crew-type cost), written by the loop's activation; read by the resolving effect (station: the tapped creature's power)
  tfq : List (Nat × Option FaceC) := []   -- 712.8/613.7f (R31, GAPS 331): permanents the resolving effect turned over (id, the face now up, if card data gives one); applied and cleared by the loop right after the effect: new timestamp (613.7f) and the face's characteristics as the layer bases (GameValidStackP4.tfApply)
  phyl : List (Nat × Nat) := []   -- 702.150a/107.4f (R42, GAPS 338 (4)): (spell id, Phyrexian symbols paid with 2 life each); read on entry (CR/KwCompleatedLoop)
  apl : Nat := 0   -- 102.1/500 (R42, GAPS 338 (3)): mirror of the active player seat for Game-level conditions
  teffAP : List (Nat × Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool)) := []   -- 613.1d/702.161a (R42, GAPS 338 (3)): (seat, type-changing effect) in force during that seat’s individual or shared turn (CR/KwLivingMetalLoop)
  faceCh : Nat → Nat := fun _ => 0   -- 709.3/712.8b/712.9/716.3/719.3/721.3 (R96, bundle B1): the set of characteristics the player chooses for object id as they cast or play it (0 = the normal set, k = the k-th alternative, GO.alt); an input of the game like picks/hostC, read by the loop when the cast or land play is put in (CR/FaceStep.fcstepF)
  team : Option (Nat → Nat) := none   -- 805.1/808/809/810.1 (R104, GAPS 373): team of each seat; none = no teams (every player is their own team, 104.2a/104.3 as before)
  tshare : Bool := false   -- 810.4/810.8c-d/810.10 (R104, GAPS 373): teams share life total and poison counters (Two-Headed Giant); only read when team = some _
  emp : Option (Nat → Nat) := none   -- 809.5/104.2d/104.3i/104.4h (R106, GAPS 373): Emperor variant: the emperor seat of each team (indexed by team); none = no emperors
  lki : List Perm := []   -- W1 (608.2h/113.7a/702.2e/702.15c/702.80b/702.90d): last known information: the permanent record of each object as it last existed on the battlefield, newest last; written by the battlefield mover (moveBf), read by the damage-source lookup (srcOf) when the source is gone

  kwT : List KT := []   -- W3 (702.1/603.2): the triggered-keyword table (exalted, bushido, chapter symbols, ...), read by the trigger collector (GameTrig.ktFires) from every object's live keyword instances; default none
  cur : Option ((Nat × Nat) × List Tgt) := none   -- W3d (608.2b, 603.7d-e, 702.134a ...): the stack entry now resolving and its targets still legal, written by the loop just before the entry's effect runs (GameValidStackP6.effT0, curSet); an effect reads it to act on its own targets or name its own source
  phq : List (List Nat × Bool) := []   -- W3c (610.4, 702.26): phasing requests of the resolving effect: (permanents, true = phase out / false = phase in), carried out by the loop right after the effect (GameValidStackP4.phApply in sxoRun) and cleared
  joinBlk : List (Nat × Nat) := []   -- W3b (509.4, 509.4a, 506.3e): (creature id, attacker it blocks) put onto the battlefield blocking, in order; combat absorbs new entries when legal (GameValidStackP7.absorb)
  reatk : List (Nat × ATgt) := []   -- W3b (508.7, 508.7a-c): (attacking creature, newly selected player/planeswalker/battle) from reselect effects, in order; combat absorbs new legal entries into what the creature attacks (no new attack event)
  gT : List (GV → Event → List (Nat × Nat)) := []   -- W3 (726.2, 727.2, 729.1, ...): game-inherent triggered abilities with no source: on an event, the (controller, subject) pairs for which row j triggers; default none
  ext : Nat → List (List Int) := fun _ => []   -- EXTENSION STORE (item 0, 12-09): records of new rule features, keyed by a tag the feature's leaf module owns (CR/ExtStore: tags, encode/decode, frame lemmas); every record list is a list of Int rows (object ids, players, amounts, flags). Adding a record kind changes no core structure; no invariant reads this field
  tbase : Nat → TyV := fun _ => ⟨0, false, []⟩   -- 613.1d: printed card types by card name (the layer-4 start of the one layer pass; Canon.fcC puts the card table here)
  trgT : Nat → List (GO → Event → Bool) := fun _ => []   -- 113/613.1f card data: triggered-ability patterns by card name, read for instances GRANTED by rank-13 rows (GameTrig.grantFires); card data resolves their stack key GameTrig.grantKey
  sharedTurnOption : Bool := false  -- 805.1: turn sharing independent of life and poison
  stackLki : List GO := []  -- 608.2h: the last stack profiles, newest first

def onBf (o : GO) : Bool := o.zone == .battlefield

/-- 701.35a: a detain row is keyed by the permanent's battlefield identity
and the player whose next turn ends the restriction. -/
def detainTag : Nat := 119

def detained (g : Game) (target : Nat) : Bool :=
  (g.ext detainTag).any fun
    | [id, _] => id == (target : Int)
    | _ => false


def battleAttackerPresent (g : Game) (a : BattleAttack) : Bool :=
  g.objs.any fun o => o.p.id == a.attacker && onBf o && o.p.isCreature && !o.p.hasType SB.CT.battle &&
    o.p.ctrl == a.attackerController

def battleTargetPresent (g : Game) (a : BattleAttack) : Bool :=
  g.objs.any fun o => o.p.id == a.battle && onBf o && o.p.hasType SB.CT.battle &&
    o.p.ctrl == a.battleController

def BattleAttack.live (a : BattleAttack) (g : Game) : Bool :=
  battleAttackerPresent g a && battleTargetPresent g a

def retainBattleAttacks (g : Game) (as : List BattleAttack) : List BattleAttack := as.filter (·.live g)

def attackedBattleIds (g : Game) (as : List BattleAttack) : List Nat := (retainBattleAttacks g as).map (·.battle)

def concurrentBattleAttacksTag : Nat := 185

def otherBattleAttacks (g : Game) : List BattleAttack :=
  (g.ext concurrentBattleAttacksTag).filterMap fun row => match row with
    | [attacker, attackingController, battle, battleController] =>
      some ⟨attacker.toNat, attackingController.toNat, battle.toNat, battleController.toNat⟩
    | _ => none

def setOtherBattleAttacks (g : Game) (attacks : List BattleAttack) : Game :=
  { g with ext := fun tag => if tag = concurrentBattleAttacksTag then
      attacks.map (fun a => [Int.ofNat a.attacker, Int.ofNat a.attackerController,
        Int.ofNat a.battle, Int.ofNat a.battleController])
    else g.ext tag }

@[simp] theorem otherBattleAttacks_set (g : Game) (attacks : List BattleAttack) :
    otherBattleAttacks (setOtherBattleAttacks g attacks) = attacks := by
  induction attacks with
  | nil => simp [otherBattleAttacks, setOtherBattleAttacks]
  | cons attack rest ih =>
    cases attack
    simp [otherBattleAttacks, setOtherBattleAttacks] at ih ⊢
    exact ih

/-- 310.11: a battle being attacked in another marked combat still
waits for the appropriate protector until that combat ends. -/
def allAttackedBattleIds (g : Game) : List Nat :=
  attackedBattleIds g g.atkB ++ attackedBattleIds g (otherBattleAttacks g)

theorem mem_battleIds (g : Game) (as : List BattleAttack) (b : Nat) :
    b ∈ attackedBattleIds g as ↔ ∃ a ∈ as, a.live g = true ∧ a.battle = b := by
  simp only [attackedBattleIds, retainBattleAttacks, List.mem_map, List.mem_filter]
  exact ⟨fun ⟨a, ⟨hm, hl⟩, hb⟩ => ⟨a, hm, hl, hb⟩,
    fun ⟨a, hm, hl, hb⟩ => ⟨a, ⟨hm, hl⟩, hb⟩⟩

/-- Retiring broken links leaves the actual attacked battles unchanged at this state. -/
theorem retain_idem (g : Game) (as : List BattleAttack) : retainBattleAttacks g (retainBattleAttacks g as) = retainBattleAttacks g as := by
  simp [retainBattleAttacks, List.filter_filter]

theorem battleIds_retain (g : Game) (as : List BattleAttack) :
    attackedBattleIds g (retainBattleAttacks g as) = attackedBattleIds g as := by
  simp [attackedBattleIds, retain_idem]

/-- Retired links cannot be restored by a change of controller or types at a later snapshot. -/
theorem battleIds_later (g next : Game) (as : List BattleAttack) (b : Nat)
    (hb : b ∈ attackedBattleIds next (retainBattleAttacks g as)) :
    ∃ a ∈ as, a.live g = true ∧ a.live next = true ∧ a.battle = b := by
  obtain ⟨a, ha, hn, e⟩ := (mem_battleIds next _ b).mp hb
  have h := List.mem_filter.mp ha
  exact ⟨a, h.1, h.2, hn, e⟩


/-- Remove dead association records while preserving the live projection. -/
def retireBattleAttacks (g : Game) : Game := { g with atkB := retainBattleAttacks g g.atkB }

theorem attackedBattleIds_retire (g : Game) :
    attackedBattleIds (retireBattleAttacks g) (retireBattleAttacks g).atkB = attackedBattleIds g g.atkB := by
  show ((g.atkB.filter (·.live g)).filter (·.live g)).map (·.battle) = _
  simp [attackedBattleIds, retainBattleAttacks, List.filter_filter]


theorem allAttackedBattleIds_retire (g : Game) :
    allAttackedBattleIds (retireBattleAttacks g) = allAttackedBattleIds g := by
  unfold allAttackedBattleIds
  rw [attackedBattleIds_retire]
  rfl

/-! ## 709-723 (R96, bundle B1): cards with alternative sets of characteristics -/

/-- the layouts the loop tells apart (GO.lay) -/
def Lay.split : Nat := 1      -- 709: two halves (alt = [left, right]); the normal set is the two halves combined (709.4)
def Lay.fuse : Nat := 2       -- 709 + fuse (702.102a): a split card with fuse
def Lay.flip : Nat := 3       -- 710
def Lay.tdfc : Nat := 4       -- 712: nonmodal double-faced
def Lay.mdfc : Nat := 5       -- 712: modal double-faced
def Lay.adventure : Nat := 6  -- 716
def Lay.omen : Nat := 7       -- 721
def Lay.prototype : Nat := 8  -- 719
def Lay.prepare : Nat := 9    -- 723
def Lay.meld : Nat := 10      -- 713

/-- 707.2/110.5: the bits of the keyword word that are STATUS, not copiable abilities: summoning sickness
(302.6) and "is a creature until end of turn" from crew (702.122a, an effect, Flag.eotCre) -/
def statM : Nat := 2 ^ SB.Flag.sick ||| 2 ^ SB.Flag.eotCre

/-- 707.2: keyword word worn over a record: the copiable bits of f, the status bits of p -/
def kwWear (f p : Nat) : Nat := (f ^^^ (f &&& statM)) ||| (p &&& statM)

theorem kwWear_testBit (f p k : Nat) :
    (kwWear f p).testBit k = if (statM.testBit k) then p.testBit k else f.testBit k := by
  unfold kwWear; by_cases h : statM.testBit k <;> simp [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_and, h]

/-- the set of characteristics f on the object whose permanent record is p: everything printed comes
from f; which object it is (id), who controls it, and its status (attachment, timestamp, damage, tapped,
counters, designations, summoning sickness) stay -/
def wear (f p : Perm) : Perm :=
  { f with id := p.id, ctrl := p.ctrl, bctl := p.bctl, attached := p.attached, attachedPl := p.attachedPl, ts := p.ts,
           damage := p.damage, dt := p.dt, tapped := p.tapped, plus := p.plus, minus := p.minus, capped := p.capped,
           kwc := p.kwc, lore := p.lore, ctrs := p.ctrs, chapterPending := p.chapterPending, des := p.des,
           kw := kwWear f.kw p.kw }

/-- 709.4/716.4/721.4: the normal characteristics of o written on the record p (an object
printed with one set of characteristics: p itself) -/
def nrmP (o : GO) (p : Perm) : Perm :=
  match o.nrm with
  | some n => wear n p
  | none => p

/-- W1 (400.7, 707.2, 712.6a/716.4/719.4/721.4): the characteristics an object has after it leaves the
battlefield: a copy effect on it no longer applies (its own values, GO.cvo, come back) and a card printed
with alternative sets has only its normal set; every other object: unchanged -/
def leaveP (o : GO) (p : Perm) : Perm :=
  nrmP o (match o.cvo with
    | some c => wear c p
    | none => p)

@[simp] theorem leaveP_plain (o : GO) (p : Perm) (h1 : o.cvo = none) (h2 : o.nrm = none) : leaveP o p = p := by
  simp [leaveP, nrmP, h1, h2]

@[simp] theorem leaveP_id (o : GO) (p : Perm) : (leaveP o p).id = p.id := by
  unfold leaveP nrmP; split <;> split <;> simp [wear]

@[simp] theorem leaveP_ctrl (o : GO) (p : Perm) : (leaveP o p).ctrl = p.ctrl := by
  unfold leaveP nrmP; split <;> split <;> simp [wear]

@[simp] theorem leaveP_attached (o : GO) (p : Perm) : (leaveP o p).attached = p.attached := by
  unfold leaveP nrmP; split <;> split <;> simp [wear]

@[simp] theorem leaveP_ts (o : GO) (p : Perm) : (leaveP o p).ts = p.ts := by
  unfold leaveP nrmP; split <;> split <;> simp [wear]

@[simp] theorem leaveP_attachedPl (o : GO) (p : Perm) : (leaveP o p).attachedPl = p.attachedPl := by
  unfold leaveP nrmP; split <;> split <;> simp [wear]

@[simp] theorem leaveP_bctl (o : GO) (p : Perm) : (leaveP o p).bctl = p.bctl := by
  unfold leaveP nrmP; split <;> split <;> simp [wear]

/-- an alternative set of characteristics is in use on o (its name is not its normal name) -/
def GO.altUp (o : GO) : Bool :=
  match o.nrm with
  | some n => o.p.name != n.name
  | none => false

/-- 702.102b: combine the colors, supertypes, and keyword abilities printed on both halves.
The shared name remains the key for the ordered pair of spells. -/
def fusePrinted (normal left right : Perm) : Perm :=
  { normal with color := left.color ||| right.color
                sup := left.sup ||| right.sup
                legend := left.legend || right.legend
                kw := left.kw ||| right.kw
                kwp := left.kwp ++ right.kwp }

def GO.castNormal (o : GO) : Perm :=
  match o.nrm, o.alt with
  | some normal, left :: right :: _ =>
    wear (if o.lay == Lay.fuse then fusePrinted normal left right else normal) o.p
  | _, _ => nrmP o o.p

theorem GO.castNormal_other (o : GO) (layout : o.lay ≠ Lay.fuse) :
    o.castNormal = nrmP o o.p := by
  unfold GO.castNormal
  split
  · simp_all [layout, nrmP]
  · rfl

@[simp] theorem GO.castNormal_id (o : GO) : o.castNormal.id = o.p.id := by
  unfold GO.castNormal nrmP
  split
  · rfl
  · split <;> rfl

@[simp] theorem GO.castNormal_ctrl (o : GO) : o.castNormal.ctrl = o.p.ctrl := by
  unfold GO.castNormal nrmP
  split
  · rfl
  · split <;> rfl

/-- 719.5: the prototype inset sets power, toughness, and color. Its
identifier selects the alternate mana cost. Other printed values come
from the normal profile. -/
def prototypePrinted (normal inset : Perm) : Perm :=
  { normal with name := inset.name, color := inset.color
                power := inset.power, tough := inset.tough
                cpt := some (inset.cpt.getD ((inset.power : Int), inset.tough)) }

def GO.castAlternate (o : GO) (alternate : Perm) : Perm :=
  if o.lay == Lay.prototype then
    (o.nrm.map (fun normal => prototypePrinted normal alternate)).getD alternate
  else alternate

@[simp] theorem GO.castAlternate_name (o : GO) (alternate : Perm) :
    (o.castAlternate alternate).name = alternate.name := by
  unfold GO.castAlternate
  split
  · cases o.nrm <;> rfl
  · rfl

/-- Return the normal profile for a prototype currently using its inset
key. The key itself remains available for mana costs and mana value. -/
def GO.prototypeBase (o : GO) : Option Perm := do
  let normal ← o.nrm
  if o.lay == Lay.prototype && o.alt[0]?.any (fun inset => inset.name == o.p.name)
    then some normal else none

/-- 709.3/712.8b/716.3/719.3/721.3: o with its k-th alternative set of characteristics in use (k = 0,
or no such set: its normal set) -/
def GO.showAlt (k : Nat) (o : GO) : GO :=
  match k, o.alt[k - 1]? with
  | k' + 1, some f => { o with p := wear (o.castAlternate f) o.p }
  | _, _ => { o with p := o.castNormal }


/-! ## R9 (core item 2, A): the entry rules are rule code, not Game fields

Before R9 `Game.entT / entP1 / entH / entJ` were fields: any function could sit there and every keyword
theorem assumed which one did. Now:
* `Game.entT` / `Game.entP1` read the ENTRY RECORD (ext tag 91, rows `[id, tapped 0/1, +1/+1 counters]`):
  the outcome (EntM) of the one replacement step `repl` on the move that is happening, written for the
  duration of that move only (ReplStack.hookG / fin; ReplGame.entMove for land play, casting, exile-from-hand).
  No row: nothing changes.
* `Game.entH` is the fixed composition of the keyword entry rules (702.190b sneak, 702.150a compleated,
  702.176a impending, 702.63a vanishing, 702.58a graft, 702.98a unleash, 702.32a fading, 714.3a/715.3a-b Saga,
  702.138c escapes-with); each reads its own card data (altp, phyl, kwp, ext rows) and is the identity
  without it. `Game.entJ` = 702.190b/508.4 sneak's defender row (ext 23).
-/
def entTag : Nat := 91

/-- 614.1c/614.12: the entry record says o enters tapped -/
def Game.entT (g : Game) (o : GO) : Bool :=
  (g.ext 91).any (fun r => r.head? == some ((o.p.id : Nat) : Int) && r.getD 1 0 != 0)

/-- 805.1/810.1: the team of seat k (no team variant: each player is their own team) -/
def teamOf (g : Game) (k : Nat) : Nat := match g.team with | none => k | some T => T k

def bloodthirstFlag : Nat := 247
def bloodthirstXFlag : Nat := 248

/-- Bloodthirst counts damage dealt to opponents in the current turn.
Life loss without damage is a different event. -/
def opponentDamageThisTurn (g : Game) (controller : Nat) : Nat :=
  ((g.evs.drop g.tst).filterMap fun
    | .dmgPl _ recipient amount _ => if teamOf g recipient != teamOf g controller then some amount else none
    | _ => none).sum

/-- 708.3: the object has its face-down characteristics as it enters. -/
def faceDownEntry (g : Game) (o : GO) : Bool :=
  g.down.any (·.1 == o.p.id)

def bloodthirstCounters (g : Game) (o : GO) : Nat :=
  let abilities := if faceDownEntry g o then [] else o.p.kwp
  if abilities.any (fun q => q.1 == bloodthirstFlag || q.1 == bloodthirstXFlag) then
    let damage := opponentDamageThisTurn g o.p.ctrl
    if damage = 0 then 0 else
      (abilities.map fun (flag, amount) =>
        if flag == bloodthirstFlag then amount else if flag == bloodthirstXFlag then damage else 0).sum
  else 0

theorem bloodthirst_no_damage (g : Game) (o : GO)
    (none : opponentDamageThisTurn g o.p.ctrl = 0) : bloodthirstCounters g o = 0 := by
  simp [bloodthirstCounters, none]

def castColorTag : Nat := 148
def sunburstFlag : Nat := 253
def sunburstChargeKind : Nat := 42

def castColorReceipt (ext : Nat → List (List Int)) (spell : Nat) : Option (Nat × Bool) :=
  (ext castColorTag).findSome? fun
    | [id, count, faceUp] => if id == (spell : Int) then some (count.toNat, faceUp != 0) else none
    | _ => none

def castColors (g : Game) (spell : Nat) : Nat :=
  ((castColorReceipt g.ext spell).map Prod.fst).getD 0

def sunburstAmount (ext : Nat → List (List Int)) (object : GO) : Nat :=
  if object.zone == .stack then
    let colors := ((castColorReceipt ext object.p.id).filter Prod.snd |>.map Prod.fst).getD 0
    let instances := object.p.kwp.countP (·.1 == sunburstFlag)
    instances * colors
  else 0

def sunburstCreature (object : GO) : Bool :=
  ((object.p.tyP.map fun printed => printed.1.testBit SB.CT.creature)).getD object.p.isCreature

theorem sunburst_outside_stack (g : Game) (o : GO) (origin : o.zone ≠ .stack) :
    sunburstAmount g.ext o = 0 := by simp [sunburstAmount, origin]

/-- 614.1c/614.12/122.6: the entry record and the object's bloodthirst
instances determine its additional +1/+1 counters. -/
def Game.entP1 (g : Game) (o : GO) : Nat :=
  ((g.ext 91).filter (fun r => r.head? == some ((o.p.id : Nat) : Int))).foldl
    (fun a r => a + (r.getD 2 0).toNat) 0 + bloodthirstCounters g o + (if sunburstCreature o then sunburstAmount g.ext o else 0)

namespace EntR
/-- 702.190b: sneak paid for spell i (name nm): altp index j and a card row [nm, j] in ext 22 -/
def sneakPaidV (altp : List (Nat × Nat)) (ext : Nat → List (List Int)) (i nm : Nat) : Bool :=
  match altp.lookup i with
  | none => false
  | some j => (ext 22).any (fun r => r.take 2 == [(nm : Int), (j : Int)])
/-- the recorded defender for spell i (ext 23) -/
def sneakTgtV (ext : Nat → List (List Int)) (i : Nat) : Option (Nat × Nat) :=
  match (ext 23).find? (fun r => r.head? == some (i : Int)) with
  | none => none
  | some r => some ((r.getD 1 0).toNat, (r.getD 2 0).toNat)
def sneakH (altp _phyl : List (Nat × Nat)) (ext : Nat → List (List Int)) (o : GO) (p : Perm) : Perm :=
  if sneakPaidV altp ext o.p.id o.p.name && (sneakTgtV ext o.p.id).isSome then { p with tapped := true } else p
def compH (_altp phyl : List (Nat × Nat)) (_ext : Nat → List (List Int)) (o : GO) (p : Perm) : Perm :=
  match phyl.find? (·.1 == o.p.id) with
  | none => p
  | some e => { p with loyalty := p.loyalty - 2 * e.2 }
def impNV (altp : List (Nat × Nat)) (ext : Nat → List (List Int)) (i nm : Nat) : Nat :=
  match altp.lookup i with
  | none => 0
  | some j => match (ext 21).find? (fun r => r.take 2 == [(nm : Int), (j : Int)]) with
    | none => 0
    | some r => (r.getD 2 0).toNat
def impH (altp _phyl : List (Nat × Nat)) (ext : Nat → List (List Int)) (o : GO) (p : Perm) : Perm :=
  { p with ctrs := p.ctrs ++ List.replicate (impNV altp ext o.p.id o.p.name) 4 }
/-- N of the card row [key, N] in ext tag t (0 if none) -/
def nOf (ext : Nat → List (List Int)) (t key : Nat) : Nat :=
  match (ext t).find? (fun r => r.head? == some ((key : Nat) : Int)) with
  | none => 0
  | some r => (r.getD 1 0).toNat
/-- 702.63a vanishing N (ext 71 by name): N time counters (kind 4) -/
def vanH (_a _ph : List (Nat × Nat)) (ext : Nat → List (List Int)) (o : GO) (p : Perm) : Perm :=
  { p with ctrs := p.ctrs ++ List.replicate (nOf ext 71 o.p.name) 4 }
/-- 702.58a graft N (ext 72 by name): N +1/+1 counters (kind 0) -/
def graftH (_a _ph : List (Nat × Nat)) (ext : Nat → List (List Int)) (o : GO) (p : Perm) : Perm :=
  { p with ctrs := p.ctrs ++ List.replicate (nOf ext 72 o.p.name) 0 }
/-- 702.98a unleash (ext 73 by id: chosen count) -/
def unlH (_a _ph : List (Nat × Nat)) (ext : Nat → List (List Int)) (o : GO) (p : Perm) : Perm :=
  { p with ctrs := p.ctrs ++ List.replicate (nOf ext 73 o.p.id) 0 }
/-- 702.32a fading N (keyword 205 in kwp): N fade counters (kind 40) -/
def fadeH (_a _ph : List (Nat × Nat)) (_ext : Nat → List (List Int)) (_o : GO) (p : Perm) : Perm :=
  { p with ctrs := p.ctrs ++ (p.kwp.filter (fun v => v.1 == 205)).flatMap (fun v => List.replicate v.2 40) }
/-- 715.2d: the final chapter number -/
def finalCh (kwp : List (Nat × Nat)) : Nat := (kwp.filter (·.1 == 200)).foldl (fun m v => max m v.2) 0
/-- 715.3b read-ahead choice (ext 65) clamped to 1 .. final chapter -/
def raPick (ext : Nat → List (List Int)) (i fin : Nat) : Nat :=
  match ((ext 65).filter (fun r => r.head? == some (i : Int))).getLast? with
  | some [_, n] => max 1 (min n.toNat fin)
  | _ => 1
/-- 714.3a/715.3a-b: a Saga (chapter abilities, keyword 200) enters with one lore counter (read ahead 245: the pick) -/
def sagaH (_a _ph : List (Nat × Nat)) (ext : Nat → List (List Int)) (o : GO) (p : Perm) : Perm :=
  if p.kwp.any (·.1 == 200) then
    { p with lore := p.lore + (if p.kwp.any (·.1 == 245) then raPick ext o.p.id (finalCh p.kwp) else 1) }
  else p
/-- 702.138c "escapes with" (card rows [name, escape cost index j, kind c, count k] in ext 92): the counters
it enters with when the alternative cost paid for it was its escape cost j (else none) -/
def escC (altp : List (Nat × Nat)) (ext : Nat → List (List Int)) (o : GO) : List Nat :=
  match (ext 92).find? (fun r => r.head? == some ((o.p.name : Nat) : Int)) with
  | none => []
  | some r => if altp.lookup o.p.id = some (r.getD 1 0).toNat then List.replicate (r.getD 3 0).toNat (r.getD 2 0).toNat else []
def escH (altp _ph : List (Nat × Nat)) (ext : Nat → List (List Int)) (o : GO) (p : Perm) : Perm :=
  { p with ctrs := p.ctrs ++ escC altp ext o }
def sunCharge (ext : Nat → List (List Int)) (o : GO) : List Nat :=
  if sunburstCreature o then [] else List.replicate (sunburstAmount ext o) sunburstChargeKind

def sunH (ext : Nat → List (List Int)) (o : GO) (p : Perm) : Perm :=
  { p with ctrs := p.ctrs ++ sunCharge ext o }

/-- the counters all entry rules add, in order -/
def addC (a ph : List (Nat × Nat)) (e : Nat → List (List Int)) (o : GO) (kwp : List (Nat × Nat)) : List Nat :=
  List.replicate (impNV a e o.p.id o.p.name) 4 ++ List.replicate (nOf e 71 o.p.name) 4 ++ List.replicate (nOf e 72 o.p.name) 0
    ++ List.replicate (nOf e 73 o.p.id) 0 ++ (kwp.filter (fun v => v.1 == 205)).flatMap (fun v => List.replicate v.2 40)
    ++ escC a e o ++ sunCharge e o
/-- all entry rules, as one function (each touches its own field / appends its own counters) -/
def allH (a ph : List (Nat × Nat)) (e : Nat → List (List Int)) (o : GO) (p : Perm) : Perm :=
  sagaH a ph e o (sunH e o (escH a ph e o (fadeH a ph e o (unlH a ph e o (graftH a ph e o (vanH a ph e o
    (impH a ph e o (compH a ph e o (sneakH a ph e o p)))))))))
end EntR

namespace EntR
variable (a ph : List (Nat × Nat)) (e : Nat → List (List Int)) (o : GO) (p : Perm)
theorem sneakH_eq : sneakH a ph e o p = if sneakPaidV a e o.p.id o.p.name && (sneakTgtV e o.p.id).isSome then { p with tapped := true } else p := rfl
@[simp] theorem sneakH_loyalty : (sneakH a ph e o p).loyalty = p.loyalty := by unfold sneakH; split <;> rfl
@[simp] theorem sneakH_ctrs : (sneakH a ph e o p).ctrs = p.ctrs := by unfold sneakH; split <;> rfl
@[simp] theorem sneakH_lore : (sneakH a ph e o p).lore = p.lore := by unfold sneakH; split <;> rfl
@[simp] theorem sneakH_kwp : (sneakH a ph e o p).kwp = p.kwp := by unfold sneakH; split <;> rfl
@[simp] theorem compH_tapped : (compH a ph e o p).tapped = p.tapped := by unfold compH; split <;> rfl
@[simp] theorem compH_ctrs : (compH a ph e o p).ctrs = p.ctrs := by unfold compH; split <;> rfl
@[simp] theorem compH_lore : (compH a ph e o p).lore = p.lore := by unfold compH; split <;> rfl
@[simp] theorem compH_kwp : (compH a ph e o p).kwp = p.kwp := by unfold compH; split <;> rfl
@[simp] theorem sagaH_tapped : (sagaH a ph e o p).tapped = p.tapped := by unfold sagaH; split <;> rfl
@[simp] theorem sagaH_loyalty : (sagaH a ph e o p).loyalty = p.loyalty := by unfold sagaH; split <;> rfl
@[simp] theorem sagaH_ctrs : (sagaH a ph e o p).ctrs = p.ctrs := by unfold sagaH; split <;> rfl
/-- the five fields the entry step keeps (Game.entS), through all entry rules -/
theorem allH_tapped : (allH a ph e o p).tapped = (sneakH a ph e o p).tapped := by
  simp [allH, sunH, escH, fadeH, unlH, graftH, vanH, impH]
theorem allH_loyalty : (allH a ph e o p).loyalty = (compH a ph e o p).loyalty := by
  simp [allH, sunH, escH, fadeH, unlH, graftH, vanH, impH]
  unfold compH sneakH; split <;> split <;> rfl
theorem allH_ctrs : (allH a ph e o p).ctrs = p.ctrs ++ addC a ph e o p.kwp := by
  simp [allH, sunH, escH, fadeH, unlH, graftH, vanH, impH, addC]
/-- the lore counters the Saga rule adds (714.3a/715.3a-b) -/
def loreAdd (e : Nat → List (List Int)) (o : GO) (kwp : List (Nat × Nat)) : Nat :=
  if kwp.any (·.1 == 200) then (if kwp.any (·.1 == 245) then raPick e o.p.id (finalCh kwp) else 1) else 0
theorem sagaH_lore : (sagaH a ph e o p).lore = p.lore + loreAdd e o p.kwp := by
  unfold sagaH loreAdd; split <;> simp_all
theorem allH_lore : (allH a ph e o p).lore = p.lore + loreAdd e o p.kwp := by
  simp only [allH]; rw [sagaH_lore]; simp [sunH, escH, fadeH, unlH, graftH, vanH, impH]
end EntR

/-- the entry rules of a resolving permanent spell (fixed rule code, R9) -/
def Game.entH (_g : Game) : List (Nat × Nat) → List (Nat × Nat) → (Nat → List (List Int)) → GO → Perm → Perm :=
  EntR.allH

/-- 508.4/702.190b: it enters attacking the defender recorded for the sneak cast (ext 23) -/
def Game.entJ (_g : Game) : (Nat → List (List Int)) → GO → Option (Nat × Nat) :=
  fun ext o => EntR.sneakTgtV ext o.p.id
def entryLore (g : Game) (o : GO) (p : Perm) : Nat :=
  if faceDownEntry g o then 0 else EntR.loreAdd g.ext o p.kwp

def roomLeftUnlocked : SB.Desig := .other 7091
def roomRightUnlocked : SB.Desig := .other 7092

def stripRoomDesignations (designations : List SB.Desig) : List SB.Desig :=
  designations.filter (fun d => d != roomLeftUnlocked && d != roomRightUnlocked)

/-- 709.5d: a Room entering from the stack unlocks its chosen door.
An ordinary battlefield entry starts with both doors locked. -/
def roomEntryDesignations (g : Game) (o : GO) (p : Perm) : List SB.Desig :=
  if o.lay == Lay.split && o.nrm.isSome && !p.nonperm && !faceDownEntry g o then
    let rest := stripRoomDesignations p.des
    if o.zone != .stack then rest
    else if o.alt[0]?.any (fun door => door.name == o.p.name) then roomLeftUnlocked :: rest
    else if o.alt[1]?.any (fun door => door.name == o.p.name) then roomRightUnlocked :: rest
    else rest
  else p.des

theorem entry_room_designations_only (g : Game) (o : GO) (p : Perm) (clean : p.des = []) :
    stripRoomDesignations (roomEntryDesignations g o p) = [] := by
  unfold roomEntryDesignations
  split
  · split
    · simp [clean, stripRoomDesignations]
    · split
      · simp [clean, stripRoomDesignations]
      · split <;> simp [clean, stripRoomDesignations]
  · simp [clean, stripRoomDesignations]

/-- 614.1c/614.12 (R27, GAPS 326): the entering permanent as modified by the "enters tapped / enters
with counters" replacement effects in force for o; any other destination zone: (R96, 709.4/716.4/721.4)
an object printed with alternative sets of characteristics has only its normal set there -/
def entO (g : Game) (o : GO) (z : Zone) (p : Perm) : Perm :=
  if z = .battlefield then
    { p with tapped := p.tapped || g.entT o, plus := p.plus + g.entP1 o,
             lore := p.lore + (if o.zone = .stack then 0 else entryLore g o p),
             des := roomEntryDesignations g o p }
  else nrmP o p

/-- R54 (GAPS 340): the resolving-spell entry hook (Game.entH) on the loop's own path (moveStackObj):
only tapped (can only become tapped), loyalty and the kind-coded counters change -/
def entS (g : Game) (o : GO) (z : Zone) (p : Perm) : Perm :=
  if z = .battlefield then
    { p with bctl := if o.zone = .stack then o.p.bctl else p.bctl,
             tapped := p.tapped || (g.entH g.altp g.phyl g.ext o p).tapped,
             loyalty := (g.entH g.altp g.phyl g.ext o p).loyalty,
             ctrs := if faceDownEntry g o then p.ctrs else (g.entH g.altp g.phyl g.ext o p).ctrs,
             lore := if faceDownEntry g o then p.lore else (g.entH g.altp g.phyl g.ext o p).lore }   -- W3b (715.3a/b, 702.155b): lore counters it enters with
  else p

/-- R9: the counters / lore a resolving permanent spell enters with = its own + what the entry rules add -/
theorem entS_ctrs (g : Game) (o : GO) (p : Perm) (up : faceDownEntry g o = false) :
    (entS g o .battlefield p).ctrs = p.ctrs ++ EntR.addC g.altp g.phyl g.ext o p.kwp := by
  simp [entS, up, Game.entH, EntR.allH_ctrs]
theorem entS_lore (g : Game) (o : GO) (p : Perm) (up : faceDownEntry g o = false) :
    (entS g o .battlefield p).lore = p.lore + EntR.loreAdd g.ext o p.kwp := by
  simp [entS, up, Game.entH, EntR.allH_lore]

/-- 708.3: a face-down spell keeps its counters and lore through
the printed-keyword part of battlefield entry. -/
theorem entS_down_counters (g : Game) (o : GO) (p : Perm) (down : faceDownEntry g o = true) :
    (entS g o .battlefield p).ctrs = p.ctrs ∧ (entS g o .battlefield p).lore = p.lore := by
  simp [entS, down]

/-- R54: the 508.4 rows a resolving spell adds as it enters (Game.entJ), for new id n -/
def entJA (g : Game) (o : GO) (z : Zone) (n : Nat) : List (Nat × Nat × Nat) :=
  if z = .battlefield then ((g.entJ g.ext o).map (fun a => (n, a.1, a.2))).toList else []

/-! ## 613.1b layer 2: control, read live from Game.ctleffs -/

/-- 702.26b (R33): what a "for as long as" condition sees: phased-out permanents are treated as though they do not exist -/
def liveObjs (g : Game) : List GO := g.objs.filter (·.zone != .phased)

/-- Per-seat range settings for the game's range-of-influence option. An omitted
seat has unlimited range. -/
@[simp] def combatRangeTag : Nat := 175

private def isCombatRangeRingRow : List Int → Bool
  | (-1) :: _ => true
  | _ => false

def liveCombatRangeRing (n : Nat) (g : Game) : List Nat :=
  (List.range n).filter fun seat => (g.pls[seat]?).any (!·.lost)

def combatRangeRing (n : Nat) (g : Game) : List Nat :=
  ((g.ext combatRangeTag).findSome? fun row => match row with
    | (-1) :: seats => some (seats.map Int.toNat)
    | _ => none).getD (liveCombatRangeRing n g)

private def combatRangeRowsWithRing (rows : List (List Int)) (ring : List Nat) : List (List Int) :=
  if rows.isEmpty then [] else ((-1) :: ring.map Int.ofNat) :: rows

def turnCombatRangeRows (g : Game) : List (List Int) :=
  combatRangeRowsWithRing ((g.ext combatRangeTag).filter fun row => !isCombatRangeRingRow row)
    (liveCombatRangeRing g.pls.length g)

/-- Configure seat ranges, retaining any seating snapshot already taken
for this turn. -/
def withCombatRanges (g : Game) (ranges : Nat → Option Nat) : Game :=
  let rows := (List.range g.pls.length).filterMap fun seat =>
    (ranges seat).map fun range => [(seat : Int), (range : Int)]
  { g with ext := fun tag => if tag == combatRangeTag then
      combatRangeRowsWithRing rows (combatRangeRing g.pls.length g)
    else g.ext tag }

def combatRange (g : Game) (seat : Nat) : Option Nat :=
  (g.ext combatRangeTag).findSome? fun row => match row with
    | [player, range] => if player = (seat : Int) then some range.toNat else none
    | _ => none

def combatSeatInRange (g : Game) (player defender : Nat) : Bool :=
  (combatRange g player).all fun range => inRange (combatRangeRing g.pls.length g) range player defender

@[simp] theorem combatSeatInRange_self (g : Game) (player : Nat) :
    combatSeatInRange g player player = true := by
  unfold combatSeatInRange
  cases combatRange g player <;> simp [self_in_range]

def grandMeleeTag : Nat := 184

def isGrandMelee (g : Game) : Bool := !(g.ext grandMeleeTag).isEmpty

def setGrandMelee (g : Game) : Game :=
  { g with ext := fun tag => if tag = grandMeleeTag then [[]] else g.ext tag }

@[simp] theorem isGrandMelee_set (g : Game) : isGrandMelee (setGrandMelee g) = true := by
  simp [isGrandMelee, setGrandMelee]

/-- 611.2: a duration still running in g (.eot ones are removed by cleanupG, 514.2) -/
def DDur.on (g : Game) : DDur → Bool
  | .while c => c (liveObjs g) g.pls
  | _ => true

/-- a player who is still in the game: owns some object (control can only go to such a player;
own modelling guard, see HOLES-FILLED: it also keeps every controller a seat) -/
def ctlIn (g : Game) (pl : Nat) : Bool := g.objs.any (fun x => x.owner == pl)

/-- base controller: who put it onto the battlefield (110.2), before control effects -/
def baseCtl (o : GO) : Nat := o.p.bctl.getD o.p.ctrl

/-! ## THE LAYER STORE (613, tag 69 of the extension store; kernel/notes/ext-tags.md)
Rows `[object or player id, rank, mode, value, timestamp, end]`: rank 5 colour bits (layer 5), 6 keyword bits
(layer 6), 11 player protection quality (613.10 player stage); mode 0 sets, 1 adds, 2 removes; end -1 = no stated
end, otherwise the Game.cleanups value at creation (until end of turn, 514.2). The loop's readers (colNow, kw6,
kwP6, protPl) apply them with the general pass `LayerPass.charPass` / `LayerPass.grp` -/
def lsTag : Nat := 69

def lsLive (g : Game) (st : Int) : Bool := decide (st < 0) || decide (st = (g.cleanups : Int))

def lsBits (md : Int) (v : Nat) : Nat → Nat :=
  if md = 0 then fun _ => v else if md = 1 then (· ||| v) else fun c => c ^^^ (c &&& v)

/-- the live store rows of rank L.rank on object i, as layer-L effects with their timestamps -/
def lsRows (g : Game) (i : Nat) (L : Layer) : List (CEff Nat) :=
  (g.ext lsTag).filterMap fun row => match row with
    | [obj, rk, md, v, ts, st] =>
      if obj.toNat == i && rk == (L.rank : Int) && lsLive g st then some ⟨L, ts.toNat, 0, 0, lsBits md v.toNat⟩ else none
    | _ => none

/-- object i is on the battlefield now -/
def lsOnBf (g : Game) (i : Nat) : Bool := g.objs.any fun x => x.p.id == i && x.zone == .battlefield

/-- 611.3c / 613.1 (12-11 late): a store row's affected-set selector read from the CURRENT object, i.e. from the
results of the layers already applied and written into the records (types: layer 4 written by the window step
`lay`; controller: layer 2 written by `ctlO`). Row tail `tb :: cn :: _` after `need`: the object is on the
battlefield, has every card-type bit of tb, and (cn ≥ 0) is controlled by player cn. No tail: every battlefield
object (lsOnBf). Makes "all creatures are black", "creatures you control have flying", "gain control of
all artifacts" writable as store rows -/
def lsSel (g : Game) : List Int → Nat → Bool
  | tb :: cn :: _, i => g.objs.any fun x => x.p.id == i && x.zone == .battlefield &&
      (x.p.ctype &&& tb.toNat) == tb.toNat && (decide (cn < 0) || x.p.ctrl == cn.toNat)
  | _, i => lsOnBf g i

theorem lsSel_short (g : Game) (rest : List Int) (h : rest.length < 2) : lsSel g rest = lsOnBf g := by
  funext i; match rest, h with
  | [], _ => rfl
  | [_], _ => rfl

/-- the ids the layer pass ranges over (613.8a(b) "what it applies to") -/
def objIds (g : Game) : List Nat := g.objs.map (·.p.id)

/-- the old layer-2 reader (newest running control effect in Game.ctleffs, else the base controller);
`ctlLive` below IS this whenever the store has no rank-2 rows (`ctlLive_old`) -/
def ctlOld (g : Game) (o : GO) : Nat :=
  match (g.ctleffs.filter (fun e => e.1 == o.p.id && ctlIn g e.2.1)).getLast? with
  | some e => e.2.1
  | none => if ctlIn g (baseCtl o) then baseCtl o else o.p.ctrl

/-- layer 2 before any effect: the base controller (110.2) if still in the game -/
def ctlBase (g : Game) (o : GO) : Nat := if ctlIn g (baseCtl o) then baseCtl o else o.p.ctrl

/-- o's running Game.ctleffs records as layer-2 effects (list order = timestamp order; equal keys, so the
stable sort keeps the list order) -/
def ctlEffs (g : Game) (o : GO) : List (CEff Nat) :=
  (g.ctleffs.filter (fun e => e.1 == o.p.id && ctlIn g e.2.1)).map
    fun e => ⟨.control, 0, 0, 0, fun _ => e.2.1⟩

/-- the store's rank-2 rows (layer 2, 613.1b): `[obj, 2, md, pl, ts, end, cda, src, need]`: obj gets
controller pl (if pl is still in the game); obj < 0 = every battlefield object whose CURRENT controller is
`need` (need < 0: every one; read during the pass, 613.8a(b)); cda / src as for lsRowN (604.2/604.3) -/
def lsRowC (g : Game) : List Int → Option (LayerMap.Row Nat)
  | obj :: r :: _md :: v :: ts :: st :: cda :: src :: need :: rest =>
    if r == 2 && lsLive g st then
      some ⟨.control, obj, ts.toNat, cda != 0, cda != 0 || lsOnBf g src.toNat, lsSel g rest,
        fun c => decide (need < 0) || c == need.toNat, fun c => if ctlIn g v.toNat then v.toNat else c, src == 0⟩
    else none
  | _ => none

def lsAllC (g : Game) : List (LayerMap.Row Nat) := (g.ext lsTag).filterMap (lsRowC g)

theorem ctl_fold (l : List (Nat × Nat × DDur)) : ∀ c : Nat,
    (l.map fun e => (⟨.control, 0, 0, 0, fun _ => e.2.1⟩ : CEff Nat)).foldl (fun c e => e.f c) c =
      match l.getLast? with | some e => e.2.1 | none => c := by
  induction l with
  | nil => intro c; rfl
  | cons a t ih =>
    intro c; simp only [List.map_cons, List.foldl_cons]; rw [ih]
    cases t with
    | nil => rfl
    | cons b u => simp [List.getLast?_cons]

theorem ctl_order (l : List (Nat × Nat × DDur)) :
    order (l.map fun e => (⟨.control, 0, 0, 0, fun _ => e.2.1⟩ : CEff Nat)) =
      l.map fun e => (⟨.control, 0, 0, 0, fun _ => e.2.1⟩ : CEff Nat) := by
  unfold order; apply List.mergeSort_of_pairwise
  rw [List.pairwise_map]; apply List.pairwise_of_forall; intro a b; simp [before]



/-! ## 613.2 layer 1 (copy) through the general pass -/

/-- 613.2b / 708.2a: being face down is the LAST layer-1 step, worn over the copy result: a creature
(the profile's P/T, also as the copiable P/T value `cpt`) with no name, no colour, no subtypes, no other card
type or supertype, no mana cost, only the profile's keywords (bits Game.down, parameters Game.dkwp);
non-copiable values (status, counters, summoning sickness as `wear` keeps it) stay -/
def fdP (g : Game) (i : Nat) (c : Perm) : Perm :=
  match g.down.find? (·.1 == i) with
  | some e =>
    { c with
      name := 0, color := 0, subs := [], ctype := 0, legend := false, pw := false,
      creatureOrBattle := true, power := e.2.1.1.toNat, tough := e.2.1.2, tyP := some (0, true, []),
      cpt := some e.2.1,
      kwp := ((g.dkwp.find? (·.1 == i)).map (·.2)).getD [],
      kw := kwWear e.2.2 c.kw }
  | none => c

/-- 707.2: the copiable values source s offers when its layer-1 value is v: v, carrying the key of the printed
values it wears (s's own id unless v already carries another object's key) -/
def cvKey (s : GO) (v : Perm) : Perm := { v with pk := some (v.pk.getD s.p.id) }

/-- a store rank-1 row `[obj, 1, md, src, ts, end, ...]` (613.2a, 707.2): obj becomes a copy of src, worn
with `wear` (non-copiable values stay obj's own, 613.2c); `v s` = the copiable values src offers -/
def lsRowKv (g : Game) (v : GO → Perm) : List Int → Option (LayerMap.Row Perm)
  | obj :: r :: _md :: src :: ts :: st :: _ =>
    if r == 1 && lsLive g st then
      match g.objs.find? (·.p.id == src.toNat) with
      | some s => some ⟨.copy, obj, ts.toNat, false, true, fun _ => true, fun _ => true, fun c => wear (v s) c, true⟩
      | none => none
    else none
  | _ => none

/-- the copy effect already written into o (GO.cvo = o's own values) as a layer-1 effect -/
def cpPre (o : GO) : List (CEff Perm) := match o.cvo with
  | some _ => [⟨.copy, 0, 0, 0, fun _ => o.p⟩]
  | none => []

/-- the layer-1 copy pass of o over rows rs: from o's own values (GO.cvo, or p when not copying): the copy
effect written into o, then the rows in timestamp / dependency order -/
def cpPass (g : Game) (rs : List (LayerMap.Row Perm)) (o : GO) : Perm :=
  LayerMap.pass (objIds g) (fun j => if j == o.p.id then o.cvo.getD o.p else
      match g.objs.find? (·.p.id == j) with | some x => x.p | none => o.p)
    o.p.id (cpPre o) rs o.p.id

/-- 707.2 (copiable values = values as modified by OTHER copy effects and by face-down status): the rank-1
rows at depth n: depth 0 wears each source's record (its written copy) after face-down; depth n+1 wears each
source's layer-1 value computed with the depth-n rows (a copy of a copy through store rows) -/
def rowsK (g : Game) : Nat → List (LayerMap.Row Perm)
  | 0 => (g.ext lsTag).filterMap (lsRowKv g (fun s => cvKey s (fdP g s.p.id s.p)))
  | n + 1 => (g.ext lsTag).filterMap (lsRowKv g (fun s => cvKey s (fdP g s.p.id (cpPass g (rowsK g n) s))))

/-- the part of the game layer 1 reads (objects, the store, the cleanup count, face-down lists), so every reader
of layer 1 is definitionally unchanged by any other field -/
/- 613.1 order (round 4): layer 1 never reads power / toughness records (layer 7 writes them; the copiable P/T
is `cpt` / the printed key, read by `ptB`): the records it reads carry P/T 0 -/
def noP (p : Perm) : Perm := { p with power := 0, tough := 0 }
def noPo (o : GO) : GO := { o with p := noP o.p, cvo := o.cvo.map noP }

def l1G (g : Game) : Game :=
  { objs := g.objs.map noPo, pls := [], ext := fun t => if t == lsTag then g.ext lsTag else [], cleanups := g.cleanups,
    down := g.down, dkwp := g.dkwp }

/-- the store's rank-1 rows: depth = number of objects (a copy chain without a cycle is never longer) -/
def lsAllK (g : Game) : List (LayerMap.Row Perm) := rowsK (l1G g) g.objs.length

/-- the depth-0 row reader (kept for readers that only need which rows exist) -/
def lsRowK (g : Game) : List Int → Option (LayerMap.Row Perm) := lsRowKv g (fun s => cvKey s (fdP g s.p.id s.p))

/-- 613.2a-c: o's copiable values NOW: the general map pass over layer 1 -/
def cpNow (g : Game) (o : GO) : Perm := cpPass (l1G g) (lsAllK g) (noPo o)

theorem find_isSome_ids (l : List GO) (k : Nat) : (l.find? (·.p.id == k)).isSome = (l.map (·.p.id)).any (· == k) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.find?_cons, List.map_cons, List.any_cons]; cases h : (x.p.id == k) <;> simp [ih]

/-- the target / existence of a rank-1 row does not depend on the values it wears -/
def tgtK (g : Game) : List Int → Option Int
  | obj :: r :: _md :: src :: _ts :: st :: _ =>
    if r == 1 && lsLive g st && (g.objs.map (·.p.id)).any (· == src.toNat) then some obj else none
  | _ => none

theorem lsRowKv_tgt (g : Game) (v : GO → Perm) (row : List Int) : (lsRowKv g v row).map (·.tgt) = tgtK g row := by
  unfold lsRowKv tgtK; split
  · rename_i _obj _r _md src _ts _st _tl
    rw [← find_isSome_ids]
    cases hf : g.objs.find? (·.p.id == src.toNat) <;> simp
  · rfl

theorem rowsK_tgt (g : Game) (n : Nat) : (rowsK g n).map (·.tgt) = (g.ext lsTag).filterMap (tgtK g) := by
  cases n <;> simp only [rowsK, List.map_filterMap, lsRowKv_tgt]

theorem lsAllK_tgt (g : Game) : (lsAllK g).map (·.tgt) = (g.ext lsTag).filterMap (tgtK g) := by
  rw [lsAllK, rowsK_tgt]; simp only [l1G, beq_self_eq_true, if_true]
  congr 1; funext row; unfold tgtK; simp only [List.map_map]; rfl

/-- CONGRUENCE: layer 1 reads only the objects, the store, the cleanup count and the face-down lists -/
theorem lsAllK_congr (g g' : Game) (ho : g'.objs = g.objs) (he : g'.ext lsTag = g.ext lsTag)
    (hc : g'.cleanups = g.cleanups) (hd : g'.down = g.down) (hk : g'.dkwp = g.dkwp) : lsAllK g' = lsAllK g := by
  have : l1G g' = l1G g := by simp only [l1G, ho, he, hc, hd, hk]
  unfold lsAllK; rw [this, ho]

/-- BRIDGE: with no rank-1 store rows, layer 1 is the record written into the object (the old behaviour) -/
theorem cpNow_old (g : Game) (o : GO) (h : lsAllK g = []) : cpNow g o = noP o.p := by
  unfold cpNow cpPass; rw [h, LayerMap.pass_nil]
  simp only [beq_self_eq_true, if_true]
  unfold cpPre noPo; cases o.cvo <;> simp [chars, order, List.mergeSort_singleton]

/-- 613.2a + 613.7 (layer 1 on the pass): of two copy rows on o the NEWER one is applied last, on top of the
older one's result (for a full copy, the newer source's copiable values decide) -/
theorem cp_newer_wins (g : Game) (o : GO) (a b : LayerMap.Row Perm) (hrs : lsAllK g = [a, b])
    (hn : o.cvo = none) (hl : a.layer = b.layer) (hca : a.cda = false) (hcb : b.cda = false)
    (hts : a.ts < b.ts) (hia : a.tgt = (o.p.id : Int)) (hib : b.tgt = (o.p.id : Int))
    (hal : a.alive = true) (hbl : b.alive = true) (s : Perm) (hf : ∀ c, b.f c = wear s c) :
    cpNow g o = wear s (a.f (noP o.p)) := by
  have hp : cpPre (noPo o) = [] := by unfold cpPre noPo; rw [hn]; rfl
  unfold cpNow cpPass; rw [hp, hrs, LayerMap.ts_order _ _ _ a b hl hca hcb hts (by rw [hia]; omega) (by rw [hib]; omega)]
  simp [LayerMap.Row.g, LayerMap.Row.hits, hia, hib, hal, hbl, hf, hn, noPo]
  simp [noP]

/-- does layer 1 change object i beyond its record (a rank-1 copy row on i, or i face down)? -/
def l1Hit (g : Game) (i : Nat) : Bool := (lsAllK g).any (·.tgt == (i : Int)) || g.down.any (·.1 == i)

/-- 613.2 LAYER 1 AS EVERY CHARACTERISTIC READER'S BASE: the record s, through the copy pass (cpNow: the copy
written into the object, then rank-1 rows by timestamp/dependency) and then face-down (613.2b). Layers 4-7
(tyG, colNow, kw6, kwP6, ptStore) start from this value -/
def l1 (g : Game) (s : Perm) : Perm :=
  if l1Hit g s.id then { fdP g s.id (match g.objs.find? (·.p.id == s.id) with | some o => cpNow g o | none => s) with id := s.id } else s

theorem l1_id (g : Game) (s : Perm) : (l1 g s).id = s.id := by unfold l1; split <;> rfl

/-- BRIDGE: an object with no rank-1 row on it and not face down: layer 1 is its record -/
theorem l1_plain (g : Game) (s : Perm) (h : l1Hit g s.id = false) : l1 g s = s := by simp [l1, h]
/-- layer 1 does not read the effect lists of layers 2-7 -/
theorem l1_ceffs (g : Game) (c) (s : Perm) : l1 { g with ceffs := c } s = l1 g s := by
  rfl
theorem l1_kweffs (g : Game) (c) (s : Perm) : l1 { g with kweffs := c } s = l1 g s := by
  rfl


theorem l1_nil (g : Game) (s : Perm) (hk : lsAllK g = []) (hd : g.down = []) : l1 g s = s :=
  l1_plain g s (by simp [l1Hit, hk, hd])

/-- 613.2b: a face-down object with no copy row reads as the face-down profile -/
theorem l1_down (g : Game) (s : Perm) (e) (hk : (lsAllK g).any (·.tgt == (s.id : Int)) = false)
    (hf : g.objs.find? (·.p.id == s.id) = none ∨ ∃ o, g.objs.find? (·.p.id == s.id) = some o ∧ cpNow g o = s)
    (he : g.down.find? (·.1 == s.id) = some e) : (l1 g s).color = 0 ∧ (l1 g s).name = 0 ∧ (l1 g s).subs = [] := by
  have hd : g.down.any (·.1 == s.id) = true := by
    rw [List.any_eq_true]; have := List.find?_some he; exact ⟨e, List.mem_of_find?_eq_some he, this⟩
  unfold l1; simp only [l1Hit, hk, hd, Bool.false_or, if_true]
  rcases hf with hf | ⟨o, hf, ho⟩
  · rw [hf]; simp [fdP, he]
  · rw [hf]; simp only [ho]; simp [fdP, he]
/-! ## Layer 1 apart from the values layers 4 and 7 write into records (707.2: copiable values) -/

/-- the record without what layers 4 and 7 write into it (types, P/T): what is left is copiable or status -/
def erP (p : Perm) : Perm := { p with ctype := 0, creatureOrBattle := false, subs := [], power := 0, tough := 0 }
def erG (g : Game) : Game := { g with objs := g.objs.map (fun o => { o with p := erP o.p }) }

/-- 707.2 o's COPIABLE layer-1 value: layer 1 over records with no layer-4/7 results in them (a copy wears its
source's printed values as modified by copy effects and face-down status, never the source's other effects) -/
def l1k (g : Game) (o : GO) : Perm := l1 (erG g) (erP o.p)

/-! ## ABILITY INSTANCES (core item 3, 12-11 late: 113.1-113.3, 602, 605, 613.1f layer 6, 707.2, 708.2)
An object's activated / mana abilities are a list of INSTANCES `(source card name, index in its text, ability)`:
- base: the abilities of its LAYER-1 name (`l1`: a copy has its source's copiable abilities, 707.2), none while
  face down (708.2a);
- then the store's rank-13 rows on it (`[obj, 13, md, nm, ts, end, k]`), in timestamp order (613.7, layer 6):
  md 0 = gains ability k of card nm (granted instance), 1 = loses all abilities, 2 = loses that instance.
The loop's activation / mana / loyalty lookups read `abNow`, not the printed record's name. -/
def abRk : Int := 13

/-- the live rank-13 rows on object i as (timestamp, mode, card name, index) -/
def abRowI (g : Game) (i : Nat) : List Int → Option (Nat × Nat × Nat × Nat)
  | obj :: r :: md :: nm :: ts :: st :: k :: _ =>
    if r == abRk && lsLive g st && obj == (i : Int) then some (ts.toNat, md.toNat, nm.toNat, k.toNat) else none
  | _ => none

def abRows (g : Game) (i : Nat) : List (Nat × Nat × Nat × Nat) :=
  ((g.ext lsTag).filterMap (abRowI g i)).mergeSort (fun a b => decide (a.1 ≤ b.1))

def abStep {β : Type} (tab : Nat → List β) (l : List (Nat × Nat × β)) (e : Nat × Nat × Nat × Nat) : List (Nat × Nat × β) :=
  match e.2.1 with
  | 0 => match (tab e.2.2.1)[e.2.2.2]? with
    | some a => l ++ [(e.2.2.1, e.2.2.2, a)]
    | none => l
  | 1 => []
  | _ => l.filter fun x => !(x.1 == e.2.2.1 && x.2.1 == e.2.2.2)

/-- the printed instances: those of the layer-1 name, none face down -/
def abBase {β : Type} (tab : Nat → List β) (g : Game) (s : Perm) : List (Nat × Nat × β) :=
  if g.down.any (·.1 == s.id) then [] else
    let nm := (l1 g s).name; (tab nm).zipIdx.map fun x => (nm, x.2, x.1)

def abInst {β : Type} (tab : Nat → List β) (g : Game) (s : Perm) : List (Nat × Nat × β) :=
  (abRows g s.id).foldl (abStep tab) (abBase tab g s)

/-- the OLD separate ability fold (kept for bridges; the loop reads `abNow`, the projection of the one pass) -/
def abNowP {β : Type} (tab : Nat → List β) (g : Game) (s : Perm) : List β := (abInst tab g s).map (·.2.2)

/-- BRIDGE: no copy row on s, not face down, no rank-13 row on it: its printed abilities -/
theorem abNowP_plain {β : Type} (tab : Nat → List β) (g : Game) (s : Perm) (h1 : l1Hit g s.id = false)
    (hr : abRows g s.id = []) : abNowP tab g s = tab s.name := by
  have hd : g.down.any (·.1 == s.id) = false := by
    unfold l1Hit at h1; simp only [Bool.or_eq_false_iff] at h1; exact h1.2
  unfold abNowP abInst; rw [hr, List.foldl_nil]; unfold abBase; rw [hd, l1_plain g s h1]
  simp [List.map_map, Function.comp_def, List.zipIdx_map_fst]

/-- THEOREM (113.3 + 613.1f): after a newest "loses all abilities" row, an object has only the abilities granted
later -/
theorem abInst_lose {β : Type} (tab : Nat → List β) (l : List (Nat × Nat × β)) (pre post : List (Nat × Nat × Nat × Nat))
    (ts nm k : Nat) : (pre ++ (ts, 1, nm, k) :: post).foldl (abStep tab) l = post.foldl (abStep tab) [] := by
  rw [List.foldl_append, List.foldl_cons]; rfl

theorem l1Hit_congr (g g' : Game) (ho : g'.objs.map (·.p.id) = g.objs.map (·.p.id)) (he : g'.ext lsTag = g.ext lsTag)
    (hc : g'.cleanups = g.cleanups) (hd : g'.down = g.down) (i : Nat) : l1Hit g' i = l1Hit g i := by
  have ht : (lsAllK g').map (·.tgt) = (lsAllK g).map (·.tgt) := by
    rw [lsAllK_tgt, lsAllK_tgt, he]; congr 1; funext row
    unfold tgtK lsLive; simp only [hc, ho]
  have hany : (lsAllK g').any (·.tgt == (i : Int)) = (lsAllK g).any (·.tgt == (i : Int)) := by
    have := congrArg (fun l : List Int => l.any (· == (i : Int))) ht
    simpa [List.any_map, Function.comp_def] using this
  unfold l1Hit; rw [hd, hany]

/-- BRIDGE: an object with no copy row on it and not face down: its copiable value is its record without the
layer-4/7 results -/
theorem l1k_plain (g : Game) (o : GO) (h : l1Hit g o.p.id = false) : l1k g o = erP o.p := by
  unfold l1k; apply l1_plain
  rw [show (erP o.p).id = o.p.id from rfl, l1Hit_congr g (erG g) (by simp [erG, List.map_map, erP]) rfl rfl rfl]; exact h
/-- 707.2/613.2/613.2b (layer 7 base): the P/T a copiable value carries: a set value (face-down profile, copy
exception), else the printed P/T of the object whose printed values it wears (its own when not a copy) -/
def ptB (base : Nat → Int × Int) (g : Game) (i : Nat) : Int × Int :=
  match g.objs.find? (·.p.id == i) with
  | some o => let v := l1k g o; v.cpt.getD (base (v.pk.getD i))
  | none => base i

/-- BRIDGE: an object that is not a copy and not face down (no copy row, no key or set P/T in its record) has its
printed P/T as the base -/
theorem ptB_plain (base) (g : Game) (o : GO) (hf : g.objs.find? (·.p.id == o.p.id) = some o)
    (h : l1Hit g o.p.id = false) (hk : o.p.pk = none) (hc : o.p.cpt = none) : ptB base g o.p.id = base o.p.id := by
  unfold ptB; rw [hf]; simp only [l1k_plain g o h]; simp [erP, hk, hc]

theorem erG_erG (g : Game) : erG (erG g) = erG g := by
  simp only [erG, List.map_map]; rfl

/-- 611.2a/b: a layer-6 effect still applies: "for as long as" holds (eot ones are removed by cleanupG) -/
def KE.alive (g : Game) (k : KE) : Bool :=
  match k.dur with
  | .while c => c (liveObjs g) g.pls
  | _ => true

/-- 701.60c: the designation grants of o (SB.Desig.grants, the one table) as one layer-6 effect,
with the object's timestamp. THE single definition (layer 6 in GameAbil and the loop's kw6 use it) -/
def desEff (o : GO) : List (CEff Nat) :=
  if o.p.desKw == 0 then [] else [⟨.ability, o.p.ts, 0, 0, (· ||| o.p.desKw)⟩]


/-- the layer-6 key of a keyword effect: layer 6 (613.1f), its timestamp and APNAP key, its text position (kept
below the store rows' keys) -/
def kwN (e : CEff Nat) : CEff Nat := ⟨.ability, e.ts, e.ap, min e.pos (LayerMap.rowKey - 1), e.f⟩

/-- Keyword stickers contribute their printed ability to their current holder.
Older records already supplied a keyword effect for the original holder. -/
def stickerKeywordEffects (g : Game) (o : GO) : List (CEff Nat) :=
  (g.ext StickerTrace.tag).filterMap fun r =>
    let current := StickerTrace.holder g.evs r
    if r.getD 2 0 == 1 && 0 ≤ r.getD 6 0 && current == (o.p.id : Int) &&
        (decide (2 ≤ r.getD 8 0) || current != r.getD 3 (-1)) then
      some ⟨.ability, (r.getD 4 0).toNat, 0, 0, fun flags => flags ||| 2 ^ (r.getD 5 0).toNat⟩
    else none

def counterStampTag : Nat := 107

def counterStampKey (id kind : Nat) : List Int := [Int.ofNat id, Int.ofNat kind]

/-- The recorded stamp is only effective while the corresponding counter kind is present. -/
def recordedCounterStamp (g : Game) (id kind : Nat) : Option Nat :=
  ((g.ext counterStampTag).find? (fun row => row.take 2 == counterStampKey id kind)).bind
    (fun row => row[2]?.map Int.toNat)

/-- Older states may store only the cached keyword mask. Counted kinds use the per-kind grant. -/
def legacyKeywordCounterMask (p : SB.Perm) : Nat :=
  let counted := p.ctrs.foldl
    (fun flags kind => if SB.CK.kwBase ≤ kind then flags ||| 2 ^ (kind - SB.CK.kwBase) else flags) 0
  p.kwc ^^^ (p.kwc &&& counted)

/-- Keyword counters grant abilities independently of the object's face. A counter without a
placement record uses the object's timestamp, as for older states and counters on entry. -/
def counterKeywordEffects (g : Game) (o : GO) : List (CEff Nat) :=
  let legacy := legacyKeywordCounterMask o.p
  let cached := if legacy = 0 then [] else [⟨.ability, o.p.ts, 0, 0, (· ||| legacy)⟩]
  cached ++ (o.p.ctrs.eraseDups.filterMap fun kind =>
    if SB.CK.kwBase ≤ kind then
      let stamp := (recordedCounterStamp g o.p.id kind).getD o.p.ts
      some ⟨.ability, stamp, 0, 0, fun flags => flags ||| 2 ^ (kind - SB.CK.kwBase)⟩
    else none)

/-- The layer-6 effects of the game that apply to o now (613.1f). -/
def kwEffsOf (g : Game) (o : GO) : List (CEff Nat) :=
  (counterKeywordEffects g o ++ stickerKeywordEffects g o ++
    ((g.kweffs.filter (fun k => k.id == o.p.id)).map (·.e))).map kwN

/-- STORE ROWS THROUGH THE GENERAL PASS (LayerMap): a rank-`rk` row of tag 69 as a map-pass row of layer L.
`[obj, rk, md, v, ts, end]` (old form): object obj, from no CDA, always existing.
`[obj, rk, md, v, ts, end, cda, src, need]`: cda != 0 from a characteristic-defining ability (613.3, works in
every zone, 604.3); otherwise it exists only while its source src is on the battlefield (604.2); obj < 0:
every battlefield object whose CURRENT value has all `need` bits (read during the pass, 613.8a(b)) -/
def lsRowN (g : Game) (rk : Nat) (L : Layer) : List Int → Option (LayerMap.Row Nat)
  | [obj, r, md, v, ts, st] =>
    if r == (rk : Int) && lsLive g st then some ⟨L, obj, ts.toNat, false, true, fun _ => true, fun _ => true, lsBits md v.toNat, true⟩ else none
  | obj :: r :: md :: v :: ts :: st :: cda :: src :: need :: rest =>
    if r == (rk : Int) && lsLive g st then
      some ⟨L, obj, ts.toNat, cda != 0, cda != 0 || lsOnBf g src.toNat, lsSel g rest, fun c => (c &&& need.toNat) == need.toNat, lsBits md v.toNat, src == 0⟩
    else none
  | _ => none

/-- every live rank-rk row of the store, in store order -/
def lsAll (g : Game) (rk : Nat) (L : Layer) : List (LayerMap.Row Nat) := (g.ext lsTag).filterMap (lsRowN g rk L)
/-- the pre-store layer-6 value of an object (printed/stored keyword bits, designation grants, Game.kweffs) -/
def kwPre (g : Game) (o : GO) : Nat := chars (l1 g o.p).kw (desEff o ++ kwEffsOf g o)

/-- GAPS 137, 702.1c: a layer-6 effect acting on the parameterised keyword list, ordered exactly
like its flag part (same layer, timestamp, text position) -/
def KE.pEff (k : KE) : CEff (List (Nat × Nat)) := ⟨.ability, k.e.ts, k.e.ap, min k.e.pos (LayerMap.rowKey - 1), k.p⟩

def kwPEffsOf (g : Game) (o : GO) : List (CEff (List (Nat × Nat))) :=
  (g.kweffs.filter (fun k => k.id == o.p.id)).map KE.pEff

/-- 708.2a (R27, GAPS 330a): object id i is face down now (listed in Game.down) -/
def downNow (g : Game) (i : Nat) : Bool := g.down.any (·.1 == i)

/-- Face-down command cards use no spell or permanent characteristic profile. -/
def blankCommandCard (g : Game) (o : GO) : Bool :=
  o.zone == .command && downNow g o.p.id

/-- Inset data copied on the battlefield expires with the old object identity. -/
def GO.insetValues (o : GO) : Nat × Option Perm :=
  match o.copiedInset with
  | some old => if old.id == o.p.id then (old.layout, old.profile) else (o.lay, o.alt.head?)
  | none => (o.lay, o.alt.head?)

theorem GO.showAlt_insetValues (face : Nat) (o : GO) :
    (o.showAlt face).insetValues = o.insetValues := by
  unfold GO.showAlt
  split
  · rfl
  · simp [GO.insetValues]

/-- Snapshot the source's copiable inset for a new copy effect. -/
def copyInsetValues (g : Game) (source : GO) (target : Nat) : CopiedInset :=
  if downNow g source.p.id then ⟨target, 0, none⟩ else
    let (layout, profile) := source.insetValues
    ⟨target, layout, profile⟩

def faceDownSpellCopyTag : Nat := 152

/-- A face-up copy of a face-down spell has the copied profile and no
printed spell instructions. Later copies retain that property. -/
def spellUsesFaceDownProfile (g : Game) (spell : Nat) : Bool :=
  downNow g spell || (g.ext faceDownSpellCopyTag).contains [Int.ofNat spell]


/-- 701.28g: a resolved prohibition covers both transforming and converting. -/
def faceTurnRestrictionTag : Nat := 125

def faceTurnForbidden (g : Game) (target : Nat) : Bool :=
  (g.ext faceTurnRestrictionTag).any fun
    | [id, ending] => id == (target : Int) && lsLive g ending
    | _ => false

def isMeldObject (g : Game) (id : Nat) : Bool :=
  g.objs.any (fun o => o.p.id == id && o.lay == Lay.meld)

/-- 712.12a, 701.28g, 713.1c: common restrictions on either face-turn action. -/
def faceTurnPermitted (g : Game) (id : Nat) : Bool :=
  !downNow g id && !faceTurnForbidden g id && !isMeldObject g id

/-- 708.2a/701.58a: the keyword parameters of i's face-down profile (cloak: ward {2}); none listed: none -/
def downKwp (g : Game) (i : Nat) : List (Nat × Nat) := ((g.dkwp.find? (·.1 == i)).map (·.2)).getD []

/-- the base of the parameterised keyword layer: a face-down object has its profile's list, its
printed/copied list is not there (708.2a); a face-up object has its stored list -/
def kwpBase (g : Game) (o : GO) : List (Nat × Nat) := if downNow g o.p.id then downKwp g o.p.id else (l1 g o.p).kwp

/-- the store's rank-12 rows (layer 6, parameterised keywords: 702.14 landwalk types, 702.16 protection
qualities, 702.21 ward costs): `[obj, 12, md, k, p, ts, end, cda, src]`, md 1 gains instance (k, p), md 2 loses
every instance of keyword k; cda / src / obj < 0 (every battlefield object) as for lsRowN -/
def lsRowP (g : Game) : List Int → Option (LayerMap.Row (List (Nat × Nat)))
  | obj :: r :: md :: k :: p :: ts :: st :: cda :: src :: _ =>
    if r == 12 && lsLive g st then
      some ⟨.ability, obj, ts.toNat, cda != 0, cda != 0 || lsOnBf g src.toNat, lsOnBf g, fun _ => true,
        if md == 2 then (·.filter (·.1 != k.toNat)) else (· ++ [(k.toNat, p.toNat)]), src == 0⟩
    else none
  | _ => none

def lsAllP (g : Game) : List (LayerMap.Row (List (Nat × Nat))) := (g.ext lsTag).filterMap (lsRowP g)

/-- 613.1e layer 5 NOW: the printed/copied colour, then every colour effect on s in timestamp
order ("becomes" sets, "is also" adds). Recomputed at every read -/
def colOld (g : Game) (s : SB.Perm) : Nat :=
  g.ceffs.foldl (fun c e => if e.1 == s.id then (if e.2.1 then e.2.2.1 else c ||| e.2.2.1) else c) s.color

/-- the game's colour effects on s (Game.ceffs, list = timestamp order) as layer-5 effects -/
def colEffs (g : Game) (s : SB.Perm) : List (CEff Nat) :=
  (g.ceffs.filter (·.1 == s.id)).map fun e => ⟨.color, 0, 0, 0, if e.2.1 then fun _ => e.2.2.1 else (· ||| e.2.2.1)⟩

theorem kw_ok (g : Game) (o : GO) : ∀ e ∈ desEff o ++ kwEffsOf g o, e.layer = .ability ∧ e.pos < LayerMap.rowKey := by
  intro e he; rcases List.mem_append.1 he with h | h
  · unfold desEff at h; split at h
    · cases h
    · simp at h; subst h; exact ⟨rfl, by simp [LayerMap.rowKey]⟩
  · unfold kwEffsOf at h; obtain ⟨k, _, rfl⟩ := List.mem_map.1 h; exact ⟨rfl, by simp [kwN, LayerMap.rowKey]; omega⟩

theorem kwp_ok (g : Game) (o : GO) : ∀ e ∈ kwPEffsOf g o, e.layer = .ability ∧ e.pos < LayerMap.rowKey := by
  intro e he; unfold kwPEffsOf at he; obtain ⟨k, _, rfl⟩ := List.mem_map.1 he; exact ⟨rfl, by simp [KE.pEff, LayerMap.rowKey]; omega⟩

/-! ## 613.1d layer 4 data (moved from LayerType: the one pass needs it) -/

/-- 613.1d: a type-changing effect on object `id`: `set` replaces all types (205.1a), otherwise adds -/
structure TEff where
  id : Nat
  set : Bool
  v : TyV
  drop : Nat → Bool := fun _ => false   -- subtypes removed first ("loses all other creature types")

/-- 205.1a (R20): the instant and sorcery card-type bits, which a "becomes [type]" effect keeps -/
def isMask : Nat := 2 ^ SB.CT.instant ||| 2 ^ SB.CT.sorcery

def applyT (e : TEff) (cur : TyV) : TyV :=
  if e.set then { e.v with ctype := e.v.ctype ||| (cur.ctype &&& isMask) } else ⟨cur.ctype ||| e.v.ctype, cur.cre || e.v.cre, cur.subs.filter (fun x => !e.drop x) ++ e.v.subs⟩

/-- A printed or copy-exception type line takes precedence over the card table. -/
def printedTypes (base : Nat → TyV) (p : Perm) : TyV :=
  match p.tyP with
  | some t => ⟨t.1, t.2.1, t.2.2⟩
  | none => base p.name

def splitPrintedTypes (left right : TyV) : TyV :=
  ⟨left.ctype ||| right.ctype, left.cre || right.cre, (left.subs ++ right.subs).eraseDups⟩

/-- 709.4c and 702.102b: derive the combined printed types where the shared
profile is in use. A Room on the battlefield uses its own door rules. -/
def combinedSplitTypes (base : Nat → TyV) (o : GO) : Option TyV := do
  let normal ← o.nrm
  let left ← o.alt[0]?
  let right ← o.alt[1]?
  if o.p.tyP.isNone && o.p.name == normal.name &&
      (o.zone != .battlefield && o.zone != .phased) &&
      (o.lay == Lay.fuse || (o.lay == Lay.split && o.zone != .stack)) then
    some (splitPrintedTypes (printedTypes base left) (printedTypes base right))
  else none

/-- printed types (Perm.tyP, else by name), 702.151b reconfigure, plus 702.122a crew's "becomes a creature until end of turn" (Flag.eotCre, set
by EffI.animate and cleared at cleanup) so layer 4 never undoes a crew -/
def start (base : Nat → TyV) (o : GO) : TyV :=
  let normal := (o.prototypeBase.map (printedTypes base)).getD (printedTypes base o.p)
  let b := (combinedSplitTypes base o).getD normal
  -- 702.151b: an attached reconfigure permanent isn't a creature
  let cre := b.cre && !(o.p.reconf && o.p.attached.isSome)
  ⟨b.ctype, cre || o.p.kw.testBit Flag.eotCre, b.subs⟩

/-- printed types by card name, then the effects (list order = timestamp order, 613.7) -/
def tyD (base : Nat → TyV) (ds : List TEff) : Game → GO → TyV := fun _ o =>
  ds.foldl (fun cur e => if e.id = o.p.id then applyT e cur else cur) (start base o)


def teOf (t : Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool)) : TEff := ⟨t.1, t.2.1, ⟨t.2.2.1, t.2.2.2.1, t.2.2.2.2.1⟩, t.2.2.2.2.2.2⟩

/-- 810.4 / 904.13b: shared life is in force. -/
def shared (g : Game) : Bool := g.tshare && g.team.isSome

/-- 810.10 / 904.13c: only pool poison when the format shares both life and poison. -/
def sharedPoison (g : Game) : Bool :=
  shared g && g.pls.all (·.sharesPoison)

/-- 805.1: Two-Headed Giant shares turns automatically. Other team formats
can share turns while keeping individual life and poison. -/
def teamTurns (g : Game) : Bool :=
  shared g || (g.sharedTurnOption && g.team.isSome)

/-- 805.4 / 805.5a: a seat may exercise a teammate's turn or priority
permission under shared turns. Each player still pays and acts for themself. -/
def seatAllowed (g : Game) (representative player : Nat) : Bool :=
  representative == player ||
    (teamTurns g && teamOf g representative == teamOf g player &&
      (g.pls[player]?).any (fun pl => !pl.lost))

@[simp] theorem seatAllowed_self (g : Game) (pl : Nat) : seatAllowed g pl pl = true := by
  simp [seatAllowed]

theorem seatAllowed_teammate (g : Game) (representative player : Nat)
    (hs : teamTurns g = true) (ht : teamOf g representative = teamOf g player)
    (hl : (g.pls[player]?).any (fun pl => !pl.lost) = true) :
    seatAllowed g representative player = true := by
  simp [seatAllowed, hs, ht, hl]

theorem seatAllowed_ordinary (g : Game) (representative player : Nat) (h : teamTurns g = false) :
    seatAllowed g representative player = (representative == player) := by
  simp [seatAllowed, h]

theorem seatAllowed_shared_iff (g : Game) (representative player : Nat)
    (hs : teamTurns g = true) (hl : (g.pls[player]?).any (fun pl => !pl.lost) = true) :
    seatAllowed g representative player = true ↔ teamOf g representative = teamOf g player := by
  constructor
  · intro h
    simp only [seatAllowed, hs, hl, Bool.true_and, Bool.and_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | ht
    · rfl
    · exact ht
  · intro ht
    exact seatAllowed_teammate g representative player hs ht hl

/-- 702.161a / 805.4: turn-conditioned type effects are in force on the
controller's turn, including their team's shared turn. -/
def apTE (g : Game) : List (Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool)) :=
  (g.teffAP.filter (fun e => seatAllowed g g.apl e.1)).map (·.2)

/-- R48 (702.176a): o's impending cost was paid (Game.ext 20 = GameSpell.impPaidTag holds a row [id], written on entry) -/
def impPaid (g : Game) (o : GO) : Bool := (g.ext 20).any (fun r => r == [(o.p.id : Int)])

/-- R48 (702.176a third ability, 613.7a): "as long as its impending cost was paid and it has a time
counter (kind 4) on it, it's not a creature": a static ability of the permanent itself, so its timestamp
is the object's (older than every effect that names the new object): a layer-4 entry placed FIRST that
keeps the printed types and removes creature -/
def impE (base : Nat → TyV) (g : Game) (o : GO) : List (Nat × Bool × Nat × Bool × List Nat × Bool × (Nat → Bool)) :=
  if impPaid g o && decide (0 < o.p.ctrs.count 4) then [(o.p.id, true, (start base o).ctype, false, (start base o).subs, false, fun _ => false)] else []

@[simp] theorem impE_default (base) (g : Game) (o : GO) (h : g.ext 20 = []) : impE base g o = [] := by
  simp [impE, impPaid, h]

/-- the PRE-STORE layer-4 fold of one object (printed types, impending, the active player's turn-conditioned
effects first, then Game.teffs in list order); the store pass below starts from it -/
def tyOld (base : Nat → TyV) : Game → GO → TyV := fun g o => tyD base ((impE base g o ++ apTE g ++ g.teffs).map teOf) g o

/-! ## THE LAYER-4 STORE (rank-4 rows of tag 69) read through the general pass with 613.3 and 613.8
Row `[source, 4, mode, card-type bits, timestamp, end, cda, creature, target, need, new subtypes..., -1, dropped subtypes...]`:
mode 0 "becomes" (205.1a, sets all types), 1 "is also" (adds), 2 (305.7) sets land subtypes: drops the listed old
subtypes, adds the new ones, keeps card types and creature, and the land loses the abilities of its rules text.
target >= 0: that object; < 0: every battlefield object having all `need` card-type bits (what it applies to is read
on the current characteristics). cda != 0: from a characteristic-defining ability. end as in Game.lsLive. -/
structure TRow where
  src : Nat
  md : Nat
  ct : Nat
  ts : Nat
  cda : Bool
  cre : Bool
  tgt : Int
  need : Nat
  subs : List Nat
  drop : List Nat

def parseT (g : Game) : List Int → Option TRow
  | src :: rk :: md :: ct :: ts :: st :: cda :: cre :: tgt :: need :: ss =>
    if rk == 4 && lsLive g st then
      some ⟨src.toNat, md.toNat, ct.toNat, ts.toNat, cda != 0, cre != 0, tgt, need.toNat,
        (ss.takeWhile (0 ≤ ·)).map Int.toNat, ((ss.dropWhile (0 ≤ ·)).drop 1).map Int.toNat⟩
    else none
  | _ => none

/-- A station band's P/T box and its inclusive charge requirement. -/
structure StationForm where
  name : Nat
  chargeKind : Nat
  threshold : Nat
  power : Int
  toughness : Int

def stationFormRank : Int := 18

def parseStationForm : List Int → Option StationForm
  | [name, rank, kind, threshold, power, toughness] =>
    if rank == stationFormRank && 0 ≤ threshold then
      some ⟨name.toNat, kind.toNat, threshold.toNat, power, toughness⟩ else none
  | _ => none

def stationForms (g : Game) : List StationForm :=
  (g.ext lsTag).filterMap parseStationForm

/-- Card definitions install station forms once. Each characteristic
reader evaluates them on the current object and counter list. -/
def withStationForms (g : Game) (forms : List StationForm) : Game :=
  { g with ext := fun tag => if tag = lsTag then
      g.ext tag ++ forms.map (fun form =>
        [(form.name : Int), stationFormRank, (form.chargeKind : Int),
          (form.threshold : Int), form.power, form.toughness])
      else g.ext tag }

def stationFormFor (forms : List StationForm) (g : Game) (o : GO) : Option StationForm :=
  if onBf o && !downNow g o.p.id && !(g.out.any (·.1 == o.p.id)) then
    let name := (l1k g o).name
    forms.reverse.find? (fun form => name == form.name &&
      decide (form.threshold ≤ o.p.ctrs.count form.chargeKind))
  else none

def stationTypeRow (forms : List StationForm) (g : Game) (o : GO) : Option TRow :=
  (stationFormFor forms g o).map fun _ =>
    ⟨o.p.id, 1, 2 ^ SB.CT.creature, o.p.ts, false, true, (o.p.id : Int), 0, [], []⟩

def stationTypeRows (g : Game) : List TRow :=
  match stationForms g with
  | [] => []
  | forms@(_ :: _) => g.objs.filterMap (stationTypeRow forms g)

/-- The live layer-4 rows of the store, including station forms. -/
def rowsT (g : Game) : List TRow :=
  (g.ext lsTag).filterMap (parseT g) ++ stationTypeRows g

/-- what layer 4 works on, per object id: its types, whether it is on the battlefield, whether the
abilities of its rules text are gone (305.7) -/
structure TS where
  ty : TyV
  bf : Bool
  lost : Bool

abbrev TM := Nat → TS

/-- 604.2/604.3: the row's effect exists: its source still has the ability (305.7 removes it) and, unless
it is a characteristic-defining ability (which functions in every zone), the source is on the battlefield -/
def TRow.alive (r : TRow) (m : TM) : Bool := !(m r.src).lost && (r.cda || (m r.src).bf)

/-- what the row applies to, read on the current characteristics -/
def TRow.hits (r : TRow) (m : TM) (i : Nat) : Bool :=
  if 0 ≤ r.tgt then i == r.tgt.toNat else (m i).bf && (((m i).ty.ctype &&& r.need) == r.need)

def TRow.ap (r : TRow) (s : TS) : TS :=
  if r.md == 0 then { s with ty := applyT { id := 0, set := true, v := ⟨r.ct, r.cre, r.subs⟩ } s.ty }
  else if r.md == 1 then { s with ty := applyT { id := 0, set := false, v := ⟨r.ct, r.cre, r.subs⟩ } s.ty }
  else { ty := { s.ty with subs := s.ty.subs.filter (fun x => !r.drop.contains x) ++ r.subs }, bf := s.bf, lost := true }

def TRow.f (r : TRow) (m : TM) : TM := fun i => if r.alive m && r.hits m i then r.ap (m i) else m i

def TRow.ce (r : TRow) : CEff TM := ⟨.type, r.ts, 0, 0, r.f⟩

/-- 613.2 + 707.2: the layer-4 start reads the printed-type keys (token-defining types tyP, card name) of the
object's COPIABLE layer-1 value (l1k: copy effects and face-down applied, no layer-4/7 results); everything
else (id, counters, crewed/reconfigure status) from its own record -/
def keyT (g : Game) (x : GO) : GO := { x with p := { x.p with tyP := (l1k g x).tyP, name := (l1k g x).name } }

theorem keyT_plain (g : Game) (x : GO) (h : l1Hit g x.p.id = false) : keyT g x = x := by
  unfold keyT; rw [l1k_plain g x h]; rfl

end CR.Gm

namespace CR.UNow
open CR CR.Gm CR.SB CR.LayerMap

/-- one object's characteristics on the pass -/
structure CV where
  ctrl : Nat
  txt : List (Nat × Nat × Nat)
  ty : TyV
  bf : Bool
  lost : Bool
  col : Nat
  kw : Nat
  kwp : List (Nat × Nat)
  abP : Option Nat
  abG : List (Nat × Nat)
  abX : List (Nat × Nat)

def cv0 : CV := ⟨0, [], ⟨0, false, []⟩, false, false, 0, 0, [], none, [], []⟩

/-- the layer-4 part of a value (what the type rows read and write) -/
def CV.tv (v : CV) : TS := ⟨v.ty, v.bf, v.lost⟩
def tsV (m : M CV) : TM := fun i => (m i).tv

/-- ONE row type for every store rank: layer, fixed target (≥ 0) or selector `need` read on the current value,
timestamp, CDA flag, 613.7n `res`, existence read on the current map (604.2/604.3/305.7), the change -/
structure URow where
  layer : Layer
  tgt : Int
  ts : Nat
  cda : Bool
  res : Bool
  alive : M CV → Bool
  need : CV → Bool
  f : CV → CV

def URow.hits (r : URow) (m : M CV) (i : Nat) : Bool := if 0 ≤ r.tgt then i == r.tgt.toNat else r.need (m i)
def URow.g (r : URow) (m : M CV) : M CV := fun j => if r.alive m && r.hits m j then r.f (m j) else m j
/-- a store row as an effect of the pass: 613.7n key `ap` 0 (static) / 2 (resolution); even keys mark effects that
are not the read object's own (see `mark`) -/
def URow.ce (k : Nat) (r : URow) : CEff (M CV) := ⟨r.layer, r.ts, if r.res then 2 else 0, rowKey + k, r.g⟩

def uRowOf (rs : List URow) (e : CEff (M CV)) : Option URow := if rowKey ≤ e.pos then rs[e.pos - rowKey]? else none

/-- 613.8a(b): e depends on o when applying o changes e's existence or what e applies to -/
def depU (ids : List Nat) (rs : List URow) (m : M CV) (e o : CEff (M CV)) : Bool :=
  match uRowOf rs e with
  | some r => r.alive m != r.alive (o.f m) || ids.any fun i => r.hits m i != r.hits (o.f m) i
  | none => false

def cdaU (rs : List URow) (e : CEff (M CV)) : Bool := (uRowOf rs e).any (·.cda)

def uCes (rs : List URow) : List (CEff (M CV)) := rs.zipIdx.map fun p => URow.ce p.2 p.1

/-- 613.1: the effect list layer by layer, each layer in 613.7 order -/
def uEs (own : List (CEff (M CV))) (rs : List URow) : List (CEff (M CV)) :=
  (List.range' 1 10).flatMap fun r => order ((own ++ uCes rs).filter (·.layer.rank == r))

def uPass (ids : List Nat) (base : M CV) (own : List (CEff (M CV))) (rs : List URow) : M CV :=
  LayerPass.charPass (depU ids rs) (cdaU rs) base (uEs own rs)

/-! ## The store rows -/

/-- 611.3c selector tail `tb :: cn :: _` read on the CURRENT value: on the battlefield, every card-type bit of
tb (layer 4 result of this pass), controlled by cn (cn ≥ 0; layer 2 result of this pass). No tail: on the
battlefield -/
def selU : List Int → CV → Bool
  | tb :: cn :: _, v => v.bf && (v.ty.ctype &&& tb.toNat) == tb.toNat && (decide (cn < 0) || v.ctrl == cn.toNat)
  | _, v => v.bf

/-- 604.2/604.3/305.7 on the current map: the source still has its rules-text abilities and is on the
battlefield, or the row is from a characteristic-defining ability -/
def srcLive (cda : Bool) (src : Nat) (m : M CV) : Bool := !(m src).lost && (cda || (m src).bf)

/-- rank 4 (layer 4): the TRow read by `parseT`, on the type view -/
def uTr (t : TRow) : URow :=
  ⟨.type, t.tgt, t.ts, t.cda, false, fun m => t.alive (tsV m), fun c => c.bf && (c.ty.ctype &&& t.need) == t.need,
   fun c => let s := t.ap c.tv; { c with ty := s.ty, lost := s.lost, abP := if s.lost then none else c.abP }⟩

/-- rank 2 (layer 2) `[obj, 2, md, pl, ts, end, cda, src, need, tail...]` -/
def uC (g : Game) : List Int → Option URow
  | obj :: r :: _md :: v :: ts :: st :: cda :: src :: need :: rest =>
    if r == 2 && lsLive g st then
      some ⟨.control, obj, ts.toNat, cda != 0, src == 0, srcLive (cda != 0) src.toNat,
        fun c => selU rest c && (decide (need < 0) || c.ctrl == need.toNat),
        fun c => if ctlIn g v.toNat then { c with ctrl := v.toNat } else c⟩
    else none
  | _ => none

/-- 612 (layer 3, 613.1c) on the pass: the substitution w = (use, a, b) is recorded in the text list, and every
keyword parameter of the CURRENT value (the printed / copied parameters: layer 3 comes before any layer-6 grant, so a
granted keyword keeps its words) whose keyword is `use` and whose word is a becomes b ("protection from red" ->
"protection from blue", "swampwalk" -> "islandwalk"); the use code of a keyword parameter is its keyword flag -/
def txK (w : Nat × Nat × Nat) (c : CV) : CV :=
  { c with txt := c.txt ++ [w], kwp := c.kwp.map fun x => if x.1 == w.1 && x.2 == w.2.1 then (x.1, w.2.2) else x }

/-- rank 3 (layer 3) `[obj, 3, use, a, b, ts, end, cda, src, tail...]`: word a used as `use` becomes b -/
def uX (g : Game) : List Int → Option URow
  | obj :: r :: u :: a :: b :: ts :: st :: cda :: src :: rest =>
    if r == 3 && lsLive g st then
      some ⟨.text, obj, ts.toNat, cda != 0, src == 0, srcLive (cda != 0) src.toNat, selU rest,
        txK (u.toNat, a.toNat, b.toNat)⟩
    else none
  | _ => none

/-- ranks 5 / 6 (bits of one field): `[obj, rk, md, v, ts, end]` or `[obj, rk, md, v, ts, end, cda, src, need, tail...]` -/
def uN (g : Game) (rk : Int) (L : Layer) (get : CV → Nat) (put : CV → Nat → CV) : List Int → Option URow
  | [obj, r, md, v, ts, st] =>
    if r == rk && lsLive g st then some ⟨L, obj, ts.toNat, false, true, fun _ => true, fun _ => true,
      fun c => put c (lsBits md v.toNat (get c))⟩ else none
  | obj :: r :: md :: v :: ts :: st :: cda :: src :: need :: rest =>
    if r == rk && lsLive g st then
      some ⟨L, obj, ts.toNat, cda != 0, src == 0, srcLive (cda != 0) src.toNat,
        fun c => selU rest c && (get c &&& need.toNat) == need.toNat, fun c => put c (lsBits md v.toNat (get c))⟩
    else none
  | _ => none

/-- rank 12 (layer 6, keyword parameters) `[obj, 12, md, k, p, ts, end, cda, src, tail...]` -/
def uP (g : Game) : List Int → Option URow
  | obj :: r :: md :: k :: p :: ts :: st :: cda :: src :: rest =>
    if r == 12 && lsLive g st then
      some ⟨.ability, obj, ts.toNat, cda != 0, src == 0, srcLive (cda != 0) src.toNat, selU rest,
        fun c => { c with kwp := if md == 2 then c.kwp.filter (·.1 != k.toNat) else c.kwp ++ [(k.toNat, p.toNat)] }⟩
    else none
  | _ => none

/-- the ability-instance change of a rank-13 row: 0 gains instance (nm, k), 1 loses all, 2 loses (nm, k) -/
def abF (md nm k : Nat) (c : CV) : CV :=
  match md with
  | 0 => { c with abG := c.abG ++ [(nm, k)] }
  | 1 => { c with abP := none, abG := [] }
  | _ => { c with abX := c.abX ++ [(nm, k)], abG := c.abG.filter (· != (nm, k)) }

/-- rank 13 (layer 6, abilities) `[obj, 13, md, nm, ts, end, k, ...]` -/
def uA (g : Game) : List Int → Option URow
  | obj :: r :: md :: nm :: ts :: st :: k :: _ =>
    if r == abRk && lsLive g st then
      some ⟨.ability, obj, ts.toNat, false, false, fun _ => true, fun _ => false, abF md.toNat nm.toNat k.toNat⟩
    else none
  | _ => none

/-- General printed sticker abilities feed the same layer-six row decoder
as other granted abilities, using the sticker's current holder and timestamp. -/
def stickerAbilityLine (g : Game) (record : List Int) : Option (List Int) := do
  let holder := StickerTrace.holder g.evs record
  if record.getD 2 0 == 1 && 0 ≤ holder &&
      (2 ≤ record.getD 8 0 || holder != record.getD 3 (-1)) then
    let (template, index) ← StickerTrace.printedAbilityRef (record.getD 5 0) (record.getD 6 0)
    some [holder, abRk, 0, Int.ofNat template, record.getD 4 0, -1, Int.ofNat index]
  else none

def classLevels (p : SB.Perm) : List Nat := p.des.filterMap fun
  | .classLevel level => some level
  | _ => none

def levelGrantTag : Nat := 141

/-- Leveler rows check level counters against an inclusive range.
Class rows end in `[0, 1]` and check the Class designation against a minimum. -/
def levelAbilityLine (g : Game) (o : GO) : List Int → Option (List Int)
  | [name, low, high, template, index] =>
    let levels := (o.p.ctrs.count SB.CK.level : Int)
    if onBf o && !(g.out.any (·.1 == o.p.id)) && (l1 g o.p).name == name.toNat &&
      0 ≤ low && low ≤ levels && (high < 0 || levels ≤ high) then
      some [(o.p.id : Int), abRk, 0, template, (o.p.ts : Int), -1, index]
    else none
  | [name, low, template, index, 0, 1] =>
    let level := (classLevels o.p).head?.getD 1
    if onBf o && !(g.out.any (·.1 == o.p.id)) && (l1 g o.p).name == name.toNat &&
      0 ≤ low && low ≤ (level : Int) then
      some [(o.p.id : Int), abRk, 0, template, (o.p.ts : Int), -1, index]
    else none
  | _ => none

def levelAbilityLines (g : Game) : List (List Int) :=
  match g.ext levelGrantTag with
  | [] => []
  | rows => g.objs.flatMap fun o => rows.filterMap (levelAbilityLine g o)

def abilityLines (g : Game) : List (List Int) :=
  (g.ext lsTag ++ levelAbilityLines g) ++ (g.ext StickerTrace.tag).filterMap (stickerAbilityLine g)

/-- every live store row, type rows first -/
def uRows (g : Game) : List URow :=
  (rowsT g).map uTr ++ ((g.ext lsTag).filterMap (uC g) ++ (g.ext lsTag).filterMap (uX g) ++
    (g.ext lsTag).filterMap (uN g 5 .color (·.col) fun c v => { c with col := v }) ++
    (g.ext lsTag).filterMap (uN g 6 .ability (·.kw) fun c v => { c with kw := v }) ++
    (g.ext lsTag).filterMap (uP g) ++ (abilityLines g).filterMap (uA g))

/-! ## Own effects and the start -/

/-- an effect on one field, put in its layer -/
def onF {β : Type} (L : Layer) (get : CV → β) (put : CV → β → CV) (e : CEff β) : CEff CV :=
  ⟨L, e.ts, e.ap, min e.pos (rowKey - 1), fun c => put c (e.f (get c))⟩

/-- o's own effects: control records, text changes, colour effects, designation grants and keyword effects
(each keyword effect carries its "for as long as" test, 611.2b) -/
def uOwnOf (g : Game) (x : GO) : List (CEff CV) :=
  (ctlEffs g x).map (onF .control (·.ctrl) fun c v => { c with ctrl := v }) ++
  (g.txt.filter (·.1 == x.p.id)).map (fun e => ⟨.text, 0, 0, 0, txK e.2⟩) ++
  (colEffs g x.p).map (onF .color (·.col) fun c v => { c with col := v }) ++
  (desEff x ++ kwEffsOf g x).map (onF .ability (·.kw) fun c v => { c with kw := v }) ++
  (kwPEffsOf g x).map (onF .ability (·.kwp) fun c v => { c with kwp := v })

/-- 613.7 keys of an own effect on the pass: `ap` doubled, odd exactly for the READ object's own effects (so a reader
can pick its own effects out of the shared pass; the order of keys is unchanged) -/
def mark (b : Bool) (e : CEff (M CV)) : CEff (M CV) := ⟨e.layer, e.ts, 2 * e.ap + (if b then 1 else 0), e.pos, e.f⟩

def uOwn (g : Game) (o : GO) : List (CEff (M CV)) :=
  (uOwnOf g o).map (fun e => mark true (lift o.p.id e)) ++
    (g.objs.filter (·.p.id != o.p.id)).flatMap fun x => (uOwnOf g x).map (fun e => mark false (lift x.p.id e))

def baseTypeLine (tb : Nat → TyV) (g : Game) (o : GO) : TyV :=
  if blankCommandCard g o then ⟨0, false, []⟩ else tyOld tb g (keyT g o)

/-- Layer 1 (copy, face down) of one object as the pass's start. -/
def cvOf (tb : Nat → TyV) (g : Game) (x : GO) : CV :=
  ⟨ctlBase g x, [], baseTypeLine tb g x, x.zone == .battlefield, false, (l1 g x.p).color, (l1 g x.p).kw,
   kwpBase g x, if downNow g x.p.id then none else some (l1 g x.p).name, [], []⟩

/-- 315.5b: the base of the layer pass omits the hidden conspiracy's type line and printed abilities. -/
theorem cvOf_facedown_conspiracy (tb : Nat → TyV) (g : Game) (o : GO)
    (zone : o.zone = .command)
    (down : downNow g o.p.id = true) :
    (cvOf tb g o).ty = ⟨0, false, []⟩ ∧ (cvOf tb g o).abP = none := by
  simp [cvOf, baseTypeLine, blankCommandCard, zone, down]

#guard
  let printed : Perm :=
    { id := 2, ctrl := 0, name := 19, tough := 0, damage := 0, dt := false,
      legend := false, creatureOrBattle := false,
      ctype := 2 ^ CT.conspiracy }
  let card : GO := { p := printed, zone := .command, owner := 0 }
  let faceUp : Game := { objs := [card], pls := [], fresh := 3 }
  let faceDown := { faceUp with down := [(2, (0, 0), 0)] }
  let table := fun name => if name == 19 then ⟨2 ^ CT.conspiracy, false, []⟩ else ⟨0, false, []⟩
  let hidden := cvOf table faceDown card
  let shown := cvOf table faceUp card
  hidden.ty.ctype == 0 && !hidden.ty.cre && hidden.ty.subs.isEmpty &&
    hidden.abP.isNone && shown.ty.ctype == 2 ^ CT.conspiracy && shown.abP == some 19

def uBase (tb : Nat → TyV) (g : Game) (o : GO) : M CV := fun j =>
  if j == o.p.id then cvOf tb g o else
  match g.objs.find? (·.p.id == j) with
  | some x => cvOf tb g x
  | none => cv0

/-- THE ONE PASS -/
def uNow (tb : Nat → TyV) (g : Game) (o : GO) : M CV := uPass (objIds g) (uBase tb g o) (uOwn g o) (uRows g)

/-! ## Readers = projections -/
def tyU (tb : Nat → TyV) (g : Game) (o : GO) : TyV := (uNow tb g o o.p.id).ty
def ctlU (tb : Nat → TyV) (g : Game) (o : GO) : Nat := (uNow tb g o o.p.id).ctrl
def colU (tb : Nat → TyV) (g : Game) (o : GO) : Nat := (uNow tb g o o.p.id).col
def kwU (tb : Nat → TyV) (g : Game) (o : GO) : Nat := (uNow tb g o o.p.id).kw
def kwpU (tb : Nat → TyV) (g : Game) (o : GO) : List (Nat × Nat) := (uNow tb g o o.p.id).kwp

/-- 612/613.1c: a word (use code, value) after the object's text substitutions, in the pass's order -/
def wordOf (v : CV) (u w : Nat) : Nat := v.txt.foldl (fun w s => if s.1 == u && s.2.1 == w then s.2.2 else w) w

/-- 113/613.1f: the ability instances of a value: the printed abilities of its layer-1 name (unless lost or
removed), then the granted instances; each with the text substitutions that apply to it (layer 3 feeds the
lookup: an ability reads its words through `wordOf`) -/
def abOf {β : Type} (tab : Nat → List β) (v : CV) : List (Nat × Nat × β) :=
  ((match v.abP with
    | some nm => (tab nm).zipIdx.map fun (x : β × Nat) => (nm, x.2, x.1)
    | none => []).filter fun (x : Nat × Nat × β) => !v.abX.contains (x.1, x.2.1)) ++
  v.abG.filterMap fun e => ((tab e.1)[e.2]?).map fun a => (e.1, e.2, a)

def abU {β : Type} (tab : Nat → List β) (tb : Nat → TyV) (g : Game) (o : GO) : List β :=
  (abOf tab (uNow tb g o o.p.id)).map (·.2.2)


/-! ## Structure of the effect list -/

theorem mem_uCes (rs : List URow) (e : CEff (M CV)) (h : e ∈ uCes rs) : ∃ k r, rs[k]? = some r ∧ e = URow.ce k r := by
  unfold uCes at h; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  exact ⟨p.2, p.1, List.mem_zipIdx_iff_getElem?.1 hp, rfl⟩

theorem uRowOf_ce (rs : List URow) (k : Nat) (r : URow) (h : rs[k]? = some r) : uRowOf rs (URow.ce k r) = some r := by
  simp [uRowOf, URow.ce, h]

theorem filter_flatMap_range (own : List (CEff (M CV))) (rs : List URow) (r : Nat) (hr : r ∈ List.range' 1 10) :
    (uEs own rs).filter (·.layer.rank == r) = order ((own ++ uCes rs).filter (·.layer.rank == r)) := by
  unfold uEs; rw [List.filter_flatMap]
  have key : ∀ q, (order ((own ++ uCes rs).filter (·.layer.rank == q))).filter (·.layer.rank == r) =
      if q = r then order ((own ++ uCes rs).filter (·.layer.rank == r)) else [] := by
    intro q; split
    · subst q; apply List.filter_eq_self.2; intro e he
      have := (List.mem_filter.1 ((order_perm _).mem_iff.1 he)).2; exact this
    · rename_i hq; apply List.filter_eq_nil_iff.2; intro e he
      have := (List.mem_filter.1 ((order_perm _).mem_iff.1 he)).2
      simp at this ⊢; omega
  simp only [key]
  have hn : (List.range' 1 10).Nodup := List.nodup_range' ..
  generalize List.range' 1 10 = l at hr hn
  induction l with
  | nil => simp at hr
  | cons a t ih =>
    rw [List.flatMap_cons]; rw [List.nodup_cons] at hn
    by_cases ha : a = r
    · subst ha; simp only [ite_true]
      have : t.flatMap (fun q => if q = a then order ((own ++ uCes rs).filter (·.layer.rank == a)) else []) = [] := by
        apply List.flatMap_eq_nil_iff.2; intro q hq; have : q ≠ a := fun h => hn.1 (h ▸ hq); simp [this]
      rw [this, List.append_nil]
    · simp only [ha, ite_false, List.nil_append]
      exact ih (List.mem_of_ne_of_mem (fun h => ha h.symm) hr) hn.2

theorem filter_out_range (own : List (CEff (M CV))) (rs : List URow) (r : Nat) (hr : r ∉ List.range' 1 10) :
    (uEs own rs).filter (·.layer.rank == r) = [] := by
  apply List.filter_eq_nil_iff.2; intro e he
  unfold uEs at he; obtain ⟨q, hq, he⟩ := List.mem_flatMap.1 he
  have := (List.mem_filter.1 ((order_perm _).mem_iff.1 he)).2
  have hb := LayerPass.rank_range e.layer
  simp at this hr ⊢; intro h; rw [h] at hb; omega

/-! ## What touches the layer-4 view -/

/-- a row of the store other than a type row is not in layer 4 and keeps the type view -/
def KeepsTv (r : URow) : Prop := r.layer.rank ≠ 4 ∧ ∀ c, (r.f c).tv = c.tv

theorem uC_keeps (g : Game) (r : URow) (h : r ∈ (g.ext lsTag).filterMap (uC g)) : KeepsTv r := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uC at h; split at h
  · split at h
    · cases h; refine ⟨by simp [Layer.rank], fun c => ?_⟩; simp only; split <;> rfl
    · cases h
  · cases h

theorem uX_keeps (g : Game) (r : URow) (h : r ∈ (g.ext lsTag).filterMap (uX g)) : KeepsTv r := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uX at h; split at h
  · split at h
    · cases h; exact ⟨by simp [Layer.rank], fun c => rfl⟩
    · cases h
  · cases h

theorem uN_keeps (g : Game) (rk : Int) (L : Layer) (get : CV → Nat) (put : CV → Nat → CV) (hL : L.rank ≠ 4)
    (hp : ∀ c v, (put c v).tv = c.tv) (r : URow) (h : r ∈ (g.ext lsTag).filterMap (uN g rk L get put)) : KeepsTv r := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uN at h; split at h
  · split at h
    · cases h; exact ⟨hL, fun c => hp _ _⟩
    · cases h
  · split at h
    · cases h; exact ⟨hL, fun c => hp _ _⟩
    · cases h
  · cases h

theorem uP_keeps (g : Game) (r : URow) (h : r ∈ (g.ext lsTag).filterMap (uP g)) : KeepsTv r := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uP at h; split at h
  · split at h
    · cases h; exact ⟨by simp [Layer.rank], fun c => rfl⟩
    · cases h
  · cases h

theorem abF_tv (md nm k : Nat) (c : CV) : (abF md nm k c).tv = c.tv := by
  unfold abF; split <;> rfl

theorem uA_keeps (g : Game) (r : URow) (h : r ∈ (abilityLines g).filterMap (uA g)) : KeepsTv r := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uA at h; split at h
  · split at h
    · cases h; exact ⟨by simp [Layer.rank], fun c => abF_tv _ _ _ c⟩
    · cases h
  · cases h

/-- every non-type row of the store keeps the type view -/
theorem rest_keeps (g : Game) (r : URow)
    (h : r ∈ (g.ext lsTag).filterMap (uC g) ++ (g.ext lsTag).filterMap (uX g) ++
    (g.ext lsTag).filterMap (uN g 5 .color (·.col) fun c v => { c with col := v }) ++
    (g.ext lsTag).filterMap (uN g 6 .ability (·.kw) fun c v => { c with kw := v }) ++
    (g.ext lsTag).filterMap (uP g) ++ (abilityLines g).filterMap (uA g)) : KeepsTv r := by
  simp only [List.mem_append] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact uC_keeps g r h
  · exact uX_keeps g r h
  · exact uN_keeps g 5 .color (·.col) (fun c v => { c with col := v }) (by simp [Layer.rank]) (fun _ _ => rfl) r h
  · exact uN_keeps g 6 .ability (·.kw) (fun c v => { c with kw := v }) (by simp [Layer.rank]) (fun _ _ => rfl) r h
  · exact uP_keeps g r h
  · exact uA_keeps g r h

theorem onF_tv {β : Type} (L : Layer) (get : CV → β) (put : CV → β → CV) (hp : ∀ c v, (put c v).tv = c.tv)
    (e : CEff β) (c : CV) : ((onF L get put e).f c).tv = c.tv := hp _ _

/-- every own effect is outside layer 4 and keeps the type view -/
theorem own_keeps (g : Game) (x : GO) (e : CEff CV) (h : e ∈ uOwnOf g x) : e.layer.rank ≠ 4 ∧ ∀ c, (e.f c).tv = c.tv := by
  unfold uOwnOf at h; simp only [List.mem_append, List.mem_map] at h
  rcases h with ((((⟨e0, _, rfl⟩ | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩)
  all_goals exact ⟨by simp [Layer.rank, onF], fun c => rfl⟩

theorem uOwn_keeps (g : Game) (o : GO) (e : CEff (M CV)) (h : e ∈ uOwn g o) :
    e.layer.rank ≠ 4 ∧ ∀ m, tsV (e.f m) = tsV m := by
  have lk : ∀ (b : Bool) (i : Nat) (e0 : CEff CV), (e0.layer.rank ≠ 4 ∧ ∀ c, (e0.f c).tv = c.tv) →
      (mark b (lift i e0)).layer.rank ≠ 4 ∧ ∀ m, tsV ((mark b (lift i e0)).f m) = tsV m := by
    intro b i e0 ⟨h1, h2⟩; refine ⟨h1, fun m => ?_⟩; funext j; simp only [tsV, lift, mark]; split
    · exact h2 _
    · rfl
  unfold uOwn at h; rcases List.mem_append.1 h with h | h
  · obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 h; exact lk _ _ _ (own_keeps g o e0 h0)
  · obtain ⟨x, _, h⟩ := List.mem_flatMap.1 h
    obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 h; exact lk _ _ _ (own_keeps g x e0 h0)

/-- a type row on the type view IS the TRow effect (`TRow.f`) -/
theorem tsV_uTr (t : TRow) (m : M CV) : tsV ((uTr t).g m) = t.f (tsV m) := by
  funext j
  have hv : ∀ s : TS, (⟨(t.ap s).ty, s.bf, (t.ap s).lost⟩ : TS) = t.ap s := by
    intro s; unfold TRow.ap; split
    · rfl
    · split <;> rfl
  have hh : (uTr t).hits m j = t.hits (tsV m) j := by
    simp only [URow.hits, TRow.hits, uTr, tsV, CV.tv]; rfl
  have key : ∀ b : Bool, CV.tv (if b = true then (uTr t).f (m j) else m j) = if b = true then t.ap (m j).tv else (m j).tv := by
    intro b; cases b
    · rfl
    · exact hv _
  show CV.tv (if ((uTr t).alive m && (uTr t).hits m j) = true then (uTr t).f (m j) else m j) = TRow.f t (tsV m) j
  rw [key]; simp only [hh, TRow.f]; rfl


theorem mem_uEs (own : List (CEff (M CV))) (rs : List URow) (e : CEff (M CV)) (h : e ∈ uEs own rs) : e ∈ own ++ uCes rs := by
  unfold uEs at h; obtain ⟨q, _, he⟩ := List.mem_flatMap.1 h
  exact (List.mem_filter.1 ((order_perm _).mem_iff.1 he)).1

theorem g_keeps (r : URow) (h : ∀ c, (r.f c).tv = c.tv) (m : M CV) : tsV (r.g m) = tsV m := by
  funext j; simp only [tsV, URow.g]; split
  · exact h _
  · rfl

theorem uRows_get (g : Game) (k : Nat) (r : URow) (h : (uRows g)[k]? = some r) :
    (∃ t ∈ rowsT g, r = uTr t) ∨ KeepsTv r := by
  have hm := List.mem_of_getElem? h
  unfold uRows at hm; rcases List.mem_append.1 hm with h1 | h1
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h1; exact Or.inl ⟨t, ht, rfl⟩
  · exact Or.inr (rest_keeps g r h1)


theorem fold_one {β : Type} (step : β → Nat → β) (P : β → γ) (k : Nat) (F : γ → γ)
    (hk : ∀ c, P (step c k) = F (P c)) (hs : ∀ c r, r ≠ k → P (step c r) = P c) :
    ∀ (l : List Nat) (c : β), l.Nodup → k ∈ l → P (l.foldl step c) = F (P c)
  | [], _, _, h => absurd h (List.not_mem_nil)
  | a :: t, c, hn, h => by
    rw [List.foldl_cons]; rw [List.nodup_cons] at hn
    by_cases ha : a = k
    · subst ha
      have : ∀ (l : List Nat) (c : β), a ∉ l → P (l.foldl step c) = P c := by
        intro l; induction l with
        | nil => intro c _; rfl
        | cons b u ih => intro c hb; simp only [List.mem_cons, not_or] at hb; rw [List.foldl_cons, ih _ hb.2, hs c b (Ne.symm hb.1)]
      rw [this t _ hn.1, hk]
    · have hkt : k ∈ t := List.mem_of_ne_of_mem (fun e => ha e.symm) h
      rw [fold_one step P k F hk hs t _ hn.2 hkt, hs c a ha]

theorem own_pos (g : Game) (x : GO) (e : CEff CV) (h : e ∈ uOwnOf g x) : e.pos < rowKey := by
  unfold uOwnOf at h; simp only [List.mem_append, List.mem_map] at h
  rcases h with ((((⟨e0, _, rfl⟩ | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩)
  all_goals simp [onF, rowKey]; try omega

theorem uRowOf_own (rs : List URow) (e : CEff (M CV)) (h : e.pos < rowKey) : uRowOf rs e = none := by
  simp [uRowOf]; omega


variable {β : Type}

/-- what an own effect does to one field, as a function of that field -/
def phiF (get : CV → β) (put : CV → β → CV) (e : CEff CV) (v : β) : β := get (e.f (put cv0 v))

theorem order_mark (i : Nat) (X : List (CEff CV)) :
    order (X.map (fun e => mark true (lift i e))) = (order X).map (fun e => mark true (lift i e)) := by
  have e1 : ∀ a b : Nat, decide (2 * a + 1 < 2 * b + 1) = decide (a < b) := by intro a b; simp only [decide_eq_decide]; omega
  have e2 : ∀ a b : Nat, (2 * a + 1 == 2 * b + 1) = (a == b) := by
    intro a b; by_cases h : a = b
    · subst h; simp
    · have h3 : (2 * a + 1 == 2 * b + 1) = false := by simp; omega
      have h4 : (a == b) = false := by simp [h]
      rw [h3, h4]
  unfold order; rw [List.map_mergeSort]; intro a _ b _
  simp only [before, mark, lift, ite_true, e1, e2]

theorem mem_uOwn (g : Game) (o : GO) (e : CEff (M CV)) (h : e ∈ uOwn g o) :
    (∃ e0 ∈ uOwnOf g o, e = mark true (lift o.p.id e0)) ∨
    (∃ x ∈ g.objs, x.p.id ≠ o.p.id ∧ ∃ e0 ∈ uOwnOf g x, e = mark false (lift x.p.id e0)) := by
  unfold uOwn at h; rcases List.mem_append.1 h with h | h
  · obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 h; exact Or.inl ⟨e0, h0, rfl⟩
  · obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
    obtain ⟨e0, h0, rfl⟩ := List.mem_map.1 h
    have := (List.mem_filter.1 hx); exact Or.inr ⟨x, this.1, by simpa using this.2, e0, h0, rfl⟩

/-- THEOREM (one field of the read object out of the one pass): no store row touches the field, o's own
effects outside layer r0 do not touch it, and o's own effects read only the field: then the field after the WHOLE
pass is o's start value with o's own layer-r0 effects folded in 613.7 order -/
theorem view_marked (tb : Nat → TyV) (g : Game) (o : GO) (r0 : Nat) (get : CV → β) (put : CV → β → CV)
    (gp : ∀ c v, get (put c v) = v)
    (hrow : ∀ r ∈ uRows g, ∀ c, get (r.f c) = get c)
    (hoth : ∀ e ∈ uOwnOf g o, e.layer.rank ≠ r0 → ∀ c, get (e.f c) = get c)
    (hloc : ∀ e ∈ uOwnOf g o, ∀ c c', get c = get c' → get (e.f c) = get (e.f c'))
    (hr0 : r0 ∈ List.range' 1 10) :
    get (uNow tb g o o.p.id) =
      (order ((uOwnOf g o).filter (·.layer.rank == r0))).foldl (fun v e => phiF get put e v) (get (cvOf tb g o)) := by
  let i := o.p.id
  let P : M CV → β := fun m => get (m i)
  let X := (uOwnOf g o).filter (·.layer.rank == r0)
  have hP0 : P (uBase tb g o) = get (cvOf tb g o) := by simp [P, uBase, i]
  -- every effect of the pass outside layer r0, and every non-own effect, keeps P
  have rowK : ∀ e ∈ uCes (uRows g), ∀ m, P (e.f m) = P m := by
    intro e he m; obtain ⟨k, r, hk, rfl⟩ := mem_uCes _ e he
    show get (URow.g r m i) = get (m i); simp only [URow.g]; split
    · exact hrow r (List.mem_of_getElem? hk) _
    · rfl
  have othK : ∀ x : GO, x.p.id ≠ o.p.id → ∀ (e0 : CEff CV) b m, P ((mark b (lift x.p.id e0)).f m) = P m := by
    intro x hx e0 b m; show get ((lift x.p.id e0).f m i) = get (m i)
    simp only [lift]; split
    · rename_i h; simp at h; exact absurd h.symm hx
    · rfl
  have ownF : ∀ e0 ∈ uOwnOf g o, ∀ m, P ((mark true (lift o.p.id e0)).f m) = phiF get put e0 (P m) := by
    intro e0 h0 m; show get ((lift o.p.id e0).f m o.p.id) = _
    simp only [lift, beq_self_eq_true, ite_true, phiF]
    exact hloc e0 h0 _ _ (by rw [gp])
  have keep : ∀ e ∈ uEs (uOwn g o) (uRows g), e.layer.rank ≠ r0 → ∀ m, P (e.f m) = P m := by
    intro e he hr m
    rcases List.mem_append.1 (mem_uEs _ _ e he) with h1 | h1
    · rcases mem_uOwn g o e h1 with ⟨e0, h0, rfl⟩ | ⟨x, _, hx, e0, _, rfl⟩
      · show get ((lift o.p.id e0).f m o.p.id) = _
        simp only [lift, beq_self_eq_true, ite_true]; exact hoth e0 h0 hr _
      · exact othK x hx e0 false m
    · exact rowK e h1 m
  have ownPos : ∀ e ∈ uOwn g o, e.pos < rowKey := by
    intro e he; rcases mem_uOwn g o e he with ⟨e0, h0, rfl⟩ | ⟨x, _, _, e0, h0, rfl⟩
    · exact own_pos g o e0 h0
    · exact own_pos g x e0 h0
  unfold uNow uPass LayerPass.charPass
  show P _ = _
  rw [← hP0]
  apply fold_one _ P r0 (fun v => (order X).foldl (fun v e => phiF get put e v) v)
  · -- layer r0
    intro c
    unfold LayerPass.stepL
    simp only []
    rw [filter_flatMap_range _ _ r0 hr0]
    generalize hL : order ((uOwn g o ++ uCes (uRows g)).filter (·.layer.rank == r0)) = L
    have memL : ∀ e ∈ L, e ∈ uOwn g o ∨ e ∈ uCes (uRows g) := by
      intro e he; rw [← hL] at he
      exact List.mem_append.1 (List.mem_filter.1 ((order_perm _).mem_iff.1 he)).1
    have rowKe : ∀ e ∈ L, e ∈ uCes (uRows g) → ∀ m, P (e.f m) = P m := fun e _ h m => rowK e h m
    have cdaOwn : ∀ e ∈ uOwn g o, cdaU (uRows g) e = false := by
      intro e he; simp [cdaU, uRowOf_own _ e (ownPos e he)]
    -- the CDA group holds rows only
    have g1 : P (LayerPass.grp (LayerPass.depA (depU (objIds g) (uRows g)) (cdaU (uRows g))) c (L.filter (cdaU (uRows g)))) = P c := by
      apply PassSim.grp_pres; intro e he m
      have h2 := List.mem_filter.1 he
      rcases memL e h2.1 with h | h
      · rw [cdaOwn e h] at h2; cases h2.2
      · exact rowK e h m
    let mt : CEff CV → CEff (M CV) := fun e => mark true (lift o.p.id e)
    have oddOwn : ∀ e, e ∈ uOwn g o ++ uCes (uRows g) → (e.ap % 2 == 1) = true → ∃ e0 ∈ uOwnOf g o, e = mt e0 := by
      intro e he hodd
      rcases List.mem_append.1 he with h | h
      · rcases mem_uOwn g o e h with ⟨e0, h0, rfl⟩ | ⟨x, _, _, e0, _, rfl⟩
        · exact ⟨e0, h0, rfl⟩
        · simp [mark, lift] at hodd
      · obtain ⟨k, r, _, rfl⟩ := mem_uCes _ e h
        simp only [URow.ce] at hodd; split at hodd <;> simp at hodd
    have evenK : ∀ e, e ∈ uOwn g o ++ uCes (uRows g) → (e.ap % 2 == 1) = false → ∀ m, P (e.f m) = P m := by
      intro e he hev m
      rcases List.mem_append.1 he with h | h
      · rcases mem_uOwn g o e h with ⟨e0, h0, rfl⟩ | ⟨x, _, hx, e0, _, rfl⟩
        · simp [mark, lift] at hev
        · exact othK x hx e0 false m
      · exact rowK e h m
    have memY : ∀ e ∈ L, e ∈ uOwn g o ++ uCes (uRows g) := by
      intro e he; rw [← hL] at he; exact (List.mem_filter.1 ((order_perm _).mem_iff.1 he)).1
    let φ' : CEff (M CV) → β → β := fun e v => get (e.f (fun _ => put cv0 v) o.p.id)
    have hφ : ∀ e0, φ' (mt e0) = phiF get put e0 := by
      intro e0; funext v; simp [φ', mt, mark, lift, phiF]
    rw [PassRel.grp_rel P _ (fun e => e.ap % 2 == 1) φ' _ _ ?r1 ?r2 ?r3 ?r4, g1]
    case r1 =>
      intro e he hrel x
      obtain ⟨e0, h0, rfl⟩ := oddOwn e (memY e (List.mem_filter.1 he).1) hrel
      rw [hφ]; exact ownF e0 h0 x
    case r2 =>
      intro e he hrel x; exact evenK e (memY e (List.mem_filter.1 he).1) hrel x
    case r3 =>
      intro e he hrel x o'
      obtain ⟨e0, h0, rfl⟩ := oddOwn e (memY e (List.mem_filter.1 he).1) hrel
      have hp : (mt e0).pos < rowKey := own_pos g o e0 h0
      simp [LayerPass.depA, depU, uRowOf_own _ _ hp]
    case r4 =>
      have srt : L.Pairwise (fun a b => before a b = true) := by rw [← hL]; exact order_sorted _
      have rk : ∀ e ∈ L, e.layer.rank = r0 := by
        intro e he; rw [← hL] at he; have := (List.mem_filter.1 ((order_perm _).mem_iff.1 he)).2; simpa using this
      have s2 := (srt.filter (fun x => !cdaU (uRows g) x)).filter (fun e => e.ap % 2 == 1)
      apply s2.imp_of_mem; intro a b ha hb hab
      have ra := rk a (List.mem_filter.1 (List.mem_filter.1 ha).1).1
      have rb := rk b (List.mem_filter.1 (List.mem_filter.1 hb).1).1
      simp [before, ra, rb] at hab; omega
    -- the marked effects of the layer are o's own layer-r0 effects, in 613.7 order
    have fl : (L.filter (fun x => !cdaU (uRows g) x)).filter (fun e => e.ap % 2 == 1) = L.filter (fun e => e.ap % 2 == 1) := by
      rw [List.filter_filter]; apply List.filter_congr; intro e he
      cases hr : (e.ap % 2 == 1)
      · simp
      · obtain ⟨e0, h0, rfl⟩ := oddOwn e (memY e he) hr
        have hp : (mt e0).pos < rowKey := by simpa [mt, mark, lift] using own_pos g o e0 h0
        simp [cdaU, uRowOf_own _ _ hp]
    have fY : ((uOwn g o ++ uCes (uRows g)).filter (·.layer.rank == r0)).filter (fun e => e.ap % 2 == 1) = X.map mt := by
      rw [List.filter_filter]
      unfold uOwn; rw [List.filter_append, List.filter_append]
      have hA : ((uOwnOf g o).map (fun e => mark true (lift o.p.id e))).filter (fun e => e.ap % 2 == 1 && e.layer.rank == r0) = X.map mt := by
        rw [List.filter_map]; congr 1; apply List.filter_congr; intro e _; simp [mark, lift] <;> omega
      have hB : ((g.objs.filter (·.p.id != o.p.id)).flatMap fun x => (uOwnOf g x).map (fun e => mark false (lift x.p.id e))).filter
          (fun e => e.ap % 2 == 1 && e.layer.rank == r0) = [] := by
        apply List.filter_eq_nil_iff.2; intro e he
        obtain ⟨x, _, h⟩ := List.mem_flatMap.1 he; obtain ⟨e0, _, rfl⟩ := List.mem_map.1 h
        simp [mark, lift] <;> omega
      have hC : (uCes (uRows g)).filter (fun e => e.ap % 2 == 1 && e.layer.rank == r0) = [] := by
        apply List.filter_eq_nil_iff.2; intro e he
        obtain ⟨k, r, _, rfl⟩ := mem_uCes _ e he
        simp only [URow.ce]; split <;> simp
      rw [hA, hB, hC]; simp
    rw [fl, ← hL, SortFilter.filter_order, fY, order_mark, List.foldl_map]
    congr 1; funext v e; rw [hφ]
  · intro c r hr
    unfold LayerPass.stepL; simp only []
    have kr : ∀ e ∈ (uEs (uOwn g o) (uRows g)).filter (·.layer.rank == r), ∀ m, P (e.f m) = P m :=
      fun e he m => keep e (List.mem_filter.1 he).1 (by have := (List.mem_filter.1 he).2; simp at this; omega) m
    rw [PassSim.grp_pres P _ _ _ (fun e he => kr e (List.mem_filter.1 he).1), PassSim.grp_pres P _ _ _ (fun e he => kr e (List.mem_filter.1 he).1)]
  · exact List.nodup_range' ..
  · exact hr0

/-! ## Which field each store row and each own effect changes -/

theorem uC_form (g : Game) (r : URow) (h : r ∈ (g.ext lsTag).filterMap (uC g)) : ∀ c, r.f c = c ∨ ∃ v, r.f c = { c with ctrl := v } := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uC at h; split at h
  · split at h
    · cases h; intro c; simp only; split
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl rfl
    · cases h
  · cases h

theorem uX_form (g : Game) (r : URow) (h : r ∈ (g.ext lsTag).filterMap (uX g)) : ∀ c, ∃ s l, r.f c = { c with txt := s, kwp := l } := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uX at h; split at h
  · split at h
    · cases h; intro c; exact ⟨_, _, rfl⟩
    · cases h
  · cases h

theorem uN_form (g : Game) (rk : Int) (L : Layer) (get : CV → Nat) (put : CV → Nat → CV) (r : URow)
    (h : r ∈ (g.ext lsTag).filterMap (uN g rk L get put)) : ∀ c, ∃ v, r.f c = put c v := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uN at h; split at h
  · split at h
    · cases h; intro c; exact ⟨_, rfl⟩
    · cases h
  · split at h
    · cases h; intro c; exact ⟨_, rfl⟩
    · cases h
  · cases h

theorem uP_form (g : Game) (r : URow) (h : r ∈ (g.ext lsTag).filterMap (uP g)) : ∀ c, ∃ l, r.f c = { c with kwp := l } := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uP at h; split at h
  · split at h
    · cases h; intro c; exact ⟨_, rfl⟩
    · cases h
  · cases h

theorem uA_form (g : Game) (r : URow) (h : r ∈ (abilityLines g).filterMap (uA g)) :
    ∀ c, ∃ a b x, r.f c = { c with abP := a, abG := b, abX := x } := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uA at h; split at h
  · split at h
    · cases h; intro c; simp only [abF]; split
      · exact ⟨_, _, _, rfl⟩
      · exact ⟨_, _, _, rfl⟩
      · exact ⟨_, _, _, rfl⟩
    · cases h
  · cases h

/-- the rows of the store, by kind -/
theorem uRows_kinds (g : Game) (r : URow) (h : r ∈ uRows g) :
    (∃ t ∈ rowsT g, r = uTr t) ∨ r ∈ (g.ext lsTag).filterMap (uC g) ∨ r ∈ (g.ext lsTag).filterMap (uX g) ∨
    r ∈ (g.ext lsTag).filterMap (uN g 5 .color (·.col) fun c v => { c with col := v }) ∨
    r ∈ (g.ext lsTag).filterMap (uN g 6 .ability (·.kw) fun c v => { c with kw := v }) ∨
    r ∈ (g.ext lsTag).filterMap (uP g) ∨ r ∈ (abilityLines g).filterMap (uA g) := by
  unfold uRows at h; simp only [List.mem_append] at h
  rcases h with h | (((((h | h) | h) | h) | h) | h)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h; exact Or.inl ⟨t, ht, rfl⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- the same live lines decode as rows of the old per-characteristic readers and of the one pass -/
theorem uN_nil (g : Game) (rk : Nat) (L : Layer) (get : CV → Nat) (put : CV → Nat → CV) (h : lsAll g rk L = []) :
    (g.ext lsTag).filterMap (uN g rk L get put) = [] := by
  unfold lsAll at h; rw [List.filterMap_eq_nil_iff] at h ⊢; intro row hr
  have := h row hr; unfold lsRowN at this; unfold uN
  split <;> split at this <;> simp_all

theorem uC_nil (g : Game) (h : lsAllC g = []) : (g.ext lsTag).filterMap (uC g) = [] := by
  unfold lsAllC at h; rw [List.filterMap_eq_nil_iff] at h ⊢; intro row hr
  have := h row hr; unfold lsRowC at this; unfold uC
  split <;> split at this <;> simp_all

theorem uP_nil (g : Game) (h : lsAllP g = []) : (g.ext lsTag).filterMap (uP g) = [] := by
  unfold lsAllP at h; rw [List.filterMap_eq_nil_iff] at h ⊢; intro row hr
  have := h row hr; unfold lsRowP at this; unfold uP
  split <;> split at this <;> simp_all

theorem filt_map_layer {β : Type} (r : Nat) (L : Layer) (l : List β) (f : β → CEff CV) (hf : ∀ b, (f b).layer = L) :
    (l.map f).filter (·.layer.rank == r) = if r = L.rank then l.map f else [] := by
  split
  · rename_i h; apply List.filter_eq_self.2; intro e he; obtain ⟨b, _, rfl⟩ := List.mem_map.1 he; simp [hf, h]
  · rename_i h; apply List.filter_eq_nil_iff.2; intro e he; obtain ⟨b, _, rfl⟩ := List.mem_map.1 he; simp [hf]; omega

/-- o's own effects by layer -/
theorem own_rank (g : Game) (x : GO) (r : Nat) : (uOwnOf g x).filter (·.layer.rank == r) =
    (if r = 2 then (ctlEffs g x).map (onF .control (·.ctrl) fun c v => { c with ctrl := v }) else []) ++
    (if r = 3 then (g.txt.filter (·.1 == x.p.id)).map (fun e => (⟨.text, 0, 0, 0, txK e.2⟩ : CEff CV)) else []) ++
    (if r = 5 then (colEffs g x.p).map (onF .color (·.col) fun c v => { c with col := v }) else []) ++
    (if r = 6 then (desEff x ++ kwEffsOf g x).map (onF .ability (·.kw) fun c v => { c with kw := v }) else []) ++
    (if r = 6 then (kwPEffsOf g x).map (onF .ability (·.kwp) fun c v => { c with kwp := v }) else []) := by
  unfold uOwnOf; simp only [List.filter_append]
  rw [filt_map_layer r .control _ _ (fun _ => rfl), filt_map_layer r .text _ _ (fun _ => rfl),
    filt_map_layer r .color _ _ (fun _ => rfl), filt_map_layer r .ability _ _ (fun _ => rfl),
    filt_map_layer r .ability _ _ (fun _ => rfl)]
  rfl

theorem own_cases (g : Game) (x : GO) (e : CEff CV) (h : e ∈ uOwnOf g x) :
    (∃ e0, e = onF .control (·.ctrl) (fun c v => { c with ctrl := v }) e0) ∨
    (∃ w ∈ g.txt.filter (·.1 == x.p.id), e = ⟨.text, 0, 0, 0, txK w.2⟩) ∨
    (∃ e0, e = onF .color (·.col) (fun c v => { c with col := v }) e0) ∨
    (∃ e0, e = onF .ability (·.kw) (fun c v => { c with kw := v }) e0) ∨
    (∃ e0, e = onF .ability (·.kwp) (fun c v => { c with kwp := v }) e0) := by
  unfold uOwnOf at h; simp only [List.mem_append, List.mem_map] at h
  rcases h with ((((⟨e0, _, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩)
  · exact Or.inl ⟨e0, rfl⟩
  · exact Or.inr (Or.inl ⟨w, hw, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e0, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e0, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e0, rfl⟩)))

/-- onF keeps the 613.7 order of effects already in its layer with small text positions -/
theorem order_onF {β : Type} (L : Layer) (get : CV → β) (put : CV → β → CV) (X : List (CEff β))
    (h : ∀ e ∈ X, e.layer = L ∧ e.pos < rowKey) : order (X.map (onF L get put)) = (order X).map (onF L get put) := by
  unfold order; rw [List.map_mergeSort]; intro a ha b hb
  obtain ⟨h1, h2⟩ := h a ha; obtain ⟨h3, h4⟩ := h b hb
  have e1 : min a.pos (rowKey - 1) = a.pos := by omega
  have e2 : min b.pos (rowKey - 1) = b.pos := by omega
  simp only [before, onF, e1, e2, h1, h3]

theorem fold_onF {β : Type} (get : CV → β) (put : CV → β → CV) (gp : ∀ c v, get (put c v) = v) (L : Layer)
    (X : List (CEff β)) (v : β) :
    ((X.map (onF L get put)).foldl (fun v e => phiF get put e v) v) = X.foldl (fun c e => e.f c) v := by
  induction X generalizing v with
  | nil => rfl
  | cons e X ih => simp only [List.map_cons, List.foldl_cons]; rw [ih]; simp [phiF, onF, gp]

theorem fold_drop {β κ : Type} (φ : κ → β → β) (q : κ → Bool) :
    ∀ (l : List κ) (v : β), (∀ e ∈ l, q e = false → ∀ v, φ e v = v) → l.foldl (fun v e => φ e v) v = (l.filter q).foldl (fun v e => φ e v) v
  | [], _, _ => rfl
  | e :: l, v, h => by
    rw [List.foldl_cons]; cases hq : q e
    · rw [h e (List.mem_cons_self ..) hq, List.filter_cons_of_neg (by simp [hq])]
      exact fold_drop φ q l v (fun x hx => h x (List.mem_cons_of_mem _ hx))
    · rw [List.filter_cons_of_pos hq, List.foldl_cons]
      exact fold_drop φ q l _ (fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- two kinds of own effects in one layer, the second invisible in the field read: the field sees the first kind
alone, in 613.7 order -/
theorem fold_two {β : Type} (get : CV → β) (put : CV → β → CV) (A B : List (CEff CV)) (v : β)
    (hB : ∀ e ∈ B, ∀ w, phiF get put e w = w) :
    (order (A ++ B)).foldl (fun v e => phiF get put e v) v = (order A).foldl (fun v e => phiF get put e v) v := by
  classical
  let q : CEff CV → Bool := fun e => decide (e ∉ B)
  have d1 := fold_drop (phiF get put) q (order (A ++ B)) v (by
    intro e he hq; simp [q] at hq; exact hB e hq)
  have d2 := fold_drop (phiF get put) q (order A) v (by
    intro e he hq; simp [q] at hq; exact hB e hq)
  rw [d1, d2, SortFilter.filter_order, SortFilter.filter_order, List.filter_append]
  have : B.filter q = [] := List.filter_eq_nil_iff.2 (fun e he => by simp [q, he])
  rw [this, List.append_nil]

theorem fold_two' {β : Type} (get : CV → β) (put : CV → β → CV) (A B : List (CEff CV)) (v : β)
    (hA : ∀ e ∈ A, ∀ w, phiF get put e w = w) :
    (order (A ++ B)).foldl (fun v e => phiF get put e v) v = (order B).foldl (fun v e => phiF get put e v) v := by
  classical
  let q : CEff CV → Bool := fun e => decide (e ∉ A)
  have d1 := fold_drop (phiF get put) q (order (A ++ B)) v (by
    intro e he hq; simp [q] at hq; exact hA e hq)
  have d2 := fold_drop (phiF get put) q (order B) v (by
    intro e he hq; simp [q] at hq; exact hA e hq)
  rw [d1, d2, SortFilter.filter_order, SortFilter.filter_order, List.filter_append]
  have : A.filter q = [] := List.filter_eq_nil_iff.2 (fun e he => by simp [q, he])
  rw [this, List.nil_append]

theorem uC_ctl (g : Game) (r : URow) (h : r ∈ (g.ext lsTag).filterMap (uC g)) (c : CV) :
    (r.f c).ctrl = c.ctrl ∨ ctlIn g (r.f c).ctrl = true := by
  obtain ⟨l, _, h⟩ := List.mem_filterMap.1 h
  unfold uC at h; split at h
  · split at h
    · cases h; simp only; split
      · rename_i hc; exact Or.inr hc
      · exact Or.inl rfl
    · cases h
  · cases h

/-- the field a row changes, for the fields controller / colour / keyword bits / keyword parameters -/
theorem rows_keep (g : Game) (r : URow) (hr : r ∈ uRows g) (c : CV) :
    (r ∈ (g.ext lsTag).filterMap (uC g) ∨ (r.f c).ctrl = c.ctrl) ∧
    (r ∈ (g.ext lsTag).filterMap (uN g 5 .color (·.col) fun c v => { c with col := v }) ∨ (r.f c).col = c.col) ∧
    (r ∈ (g.ext lsTag).filterMap (uN g 6 .ability (·.kw) fun c v => { c with kw := v }) ∨ (r.f c).kw = c.kw) ∧
    (r ∈ (g.ext lsTag).filterMap (uP g) ∨ r ∈ (g.ext lsTag).filterMap (uX g) ∨ (r.f c).kwp = c.kwp) := by
  rcases uRows_kinds g r hr with ⟨t, _, rfl⟩ | h1 | h1 | h1 | h1 | h1 | h1
  · exact ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl, Or.inr (Or.inr rfl)⟩
  · refine ⟨Or.inl h1, ?_, ?_, Or.inr (Or.inr ?_)⟩ <;> rcases uC_form g r h1 c with e | ⟨v, e⟩ <;> first | (right; rw [e]) | rw [e]
  · obtain ⟨s, l, e⟩ := uX_form g r h1 c; exact ⟨Or.inr (by rw [e]), Or.inr (by rw [e]), Or.inr (by rw [e]), Or.inr (Or.inl h1)⟩
  · obtain ⟨v, e⟩ := uN_form g _ _ _ _ r h1 c; exact ⟨Or.inr (by rw [e]), Or.inl h1, Or.inr (by rw [e]), Or.inr (Or.inr (by rw [e]))⟩
  · obtain ⟨v, e⟩ := uN_form g _ _ _ _ r h1 c; exact ⟨Or.inr (by rw [e]), Or.inr (by rw [e]), Or.inl h1, Or.inr (Or.inr (by rw [e]))⟩
  · obtain ⟨l, e⟩ := uP_form g r h1 c; exact ⟨Or.inr (by rw [e]), Or.inr (by rw [e]), Or.inr (by rw [e]), Or.inl h1⟩
  · obtain ⟨a, b, x, e⟩ := uA_form g r h1 c; exact ⟨Or.inr (by rw [e]), Or.inr (by rw [e]), Or.inr (by rw [e]), Or.inr (Or.inr (by rw [e]))⟩

end CR.UNow

namespace CR.Gm
open CR.SB


/-! ## THE LOOP'S LAYER READERS = PROJECTIONS OF THE ONE PASS (core item 1, increment C)
Every characteristic the loop reads is one field of `UNow.uNow g.tbase g o` at o's id: controller (layer 2),
colour (5), keyword bits and parameters (6), types (4: LayerType.tyG). The old per-characteristic passes are gone;
what they computed survives as BRIDGES (with no store row on that characteristic the reader is the old fold). -/

/-- the object a Perm-reader is asked about: the game's object with that id, wearing the record given -/
def goOf (g : Game) (s : Perm) : GO :=
  match g.objs.find? (·.p.id == s.id) with
  | some x => { x with p := s }
  | none => { zone := .battlefield, p := s }

theorem goOf_p (g : Game) (s : Perm) : (goOf g s).p = s := by unfold goOf; split <;> rfl

/-- 613.1b layer 2 NOW: the controller projection of the one pass -/
def ctlLive (g : Game) (o : GO) : Nat := (UNow.uNow g.tbase g o o.p.id).ctrl
def keywordBanTag : Nat := 155

/-- 113.11: the keyword flags forbidden on this object. A cleanup
deadline uses the same duration convention as the other layer rows. -/
def keywordBanMask (g : Game) (id : Nat) : Nat :=
  (g.ext keywordBanTag).foldl (fun mask row => match row with
    | [obj, flag, expires] =>
      if obj == (id : Int) && 0 ≤ flag && lsLive g expires then mask ||| 2 ^ flag.toNat else mask
    | _ => mask) 0

/-- 613.1f and 113.11: read the computed keywords with all prohibited
flags removed, including flags granted by an effect with a later timestamp. -/
def kw6 (g : Game) (o : GO) : Nat :=
  lsBits 2 (keywordBanMask g o.p.id) (UNow.uNow g.tbase g o o.p.id).kw

/-- A restriction removes every parameterized instance of the selected
keyword, including abilities from sticker or keyword counters. -/
def kwP6 (g : Game) (o : GO) : List (Nat × Nat) :=
  (UNow.uNow g.tbase g o o.p.id).kwp.filter fun k => !(keywordBanMask g o.p.id).testBit k.1

/-- Capture the parameterized abilities that the permanent actually had
when it left, including continuous grants and removals. -/
def lastKnownPerm (g : Game) (o : GO) : SB.Perm :=
  { o.p with kwp := kwP6 g o }

/-- 613.1e layer 5 NOW: the colour projection of the one pass -/
def colNow (g : Game) (s : SB.Perm) : Nat := (UNow.uNow g.tbase g (goOf g s) s.id).col

theorem kw6_eq (g : Game) (o : GO) (clear : keywordBanMask g o.p.id = 0) :
    kw6 g o = (UNow.uNow g.tbase g o o.p.id).kw := by
  simp [kw6, lsBits, clear]

theorem kw6_banned (g : Game) (o : GO) (flag : Nat)
    (banned : (keywordBanMask g o.p.id).testBit flag = true) :
    (kw6 g o).testBit flag = false := by
  simp [kw6, lsBits, Nat.testBit_xor, Nat.testBit_and, banned]

theorem kwP6_banned (g : Game) (o : GO) (flag param : Nat)
    (banned : (keywordBanMask g o.p.id).testBit flag = true) :
    (flag, param) ∉ kwP6 g o := by
  simp [kwP6, banned]

open UNow in
/-- BRIDGE: with no rank-5 store rows, colNow is the old fold over the layer-1 colour -/
theorem colNow_pre (g : Game) (s : SB.Perm) (h : lsAll g 5 .color = []) : colNow g s = chars (l1 g s).color (colEffs g s) := by
  have h5 : (g.ext lsTag).filterMap (uN g 5 .color (·.col) fun c v => { c with col := v }) = [] := uN_nil g 5 .color _ _ h
  have hrow : ∀ r ∈ uRows g, ∀ c, (r.f c).col = c.col := by
    intro r hr c
    rcases uRows_kinds g r hr with ⟨t, _, rfl⟩ | h1 | h1 | h1 | h1 | h1 | h1
    · rfl
    · rcases uC_form g r h1 c with e | ⟨v, e⟩ <;> rw [e]
    · obtain ⟨s, l, e⟩ := uX_form g r h1 c; rw [e]
    · rw [h5] at h1; cases h1
    · obtain ⟨v, e⟩ := uN_form g _ _ _ _ r h1 c; rw [e]
    · obtain ⟨l, e⟩ := uP_form g r h1 c; rw [e]
    · obtain ⟨a, b, x, e⟩ := uA_form g r h1 c; rw [e]
  have v := view_marked g.tbase g (goOf g s) 5 (·.col) (fun c v => { c with col := v }) (fun _ _ => rfl) hrow
    (by intro e he hr c
        rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩
        all_goals first | rfl | (exfalso; exact hr rfl))
    (by intro e he c c' hcc
        rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩
        all_goals simp [onF, txK, hcc])
    (by simp)
  unfold colNow; rw [show s.id = (goOf g s).p.id by rw [goOf_p], v, own_rank]
  simp only [ite_true, show ¬ (5 = 2) from by omega, show ¬ (5 = 3) from by omega, show ¬ (5 = 6) from by omega,
    ite_false, List.nil_append, List.append_nil]
  rw [order_onF _ _ _ _ (by intro e he; simp only [colEffs, List.mem_map] at he; obtain ⟨x, _, rfl⟩ := he; exact ⟨rfl, by simp [LayerMap.rowKey]⟩)]
  rw [List.foldl_map]
  simp only [cvOf, goOf_p, chars]
  rw [← fold_onF (·.col) (fun c v => { c with col := v }) (fun _ _ => rfl) .color, List.foldl_map]


open UNow in
/-- BRIDGE: with no rank-2 store rows, the controller projection is the old reader -/
theorem ctlLive_old (g : Game) (o : GO) (h : lsAllC g = []) : ctlLive g o = ctlOld g o := by
  have h2 := uC_nil g h
  have v := view_marked g.tbase g o 2 (·.ctrl) (fun c v => { c with ctrl := v }) (fun _ _ => rfl)
    (by intro r hr c; rcases (rows_keep g r hr c).1 with h1 | h1
        · rw [h2] at h1; cases h1
        · exact h1)
    (by intro e he hr c
        rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩
        all_goals first | rfl | (exfalso; exact hr rfl))
    (by intro e he c c' hcc
        rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩
        all_goals simp [onF, txK, hcc])
    (by simp)
  unfold ctlLive; rw [v, own_rank]
  simp only [ite_true, show ¬ (2 = 3) from by omega, show ¬ (2 = 5) from by omega, show ¬ (2 = 6) from by omega,
    ite_false, List.nil_append, List.append_nil]
  rw [order_onF _ _ _ _ (by intro e he; simp only [ctlEffs, List.mem_map] at he; obtain ⟨x, _, rfl⟩ := he; exact ⟨rfl, by simp [LayerMap.rowKey]⟩)]
  rw [fold_onF (·.ctrl) (fun c v => { c with ctrl := v }) (fun _ _ => rfl) .control]
  simp only [cvOf, ctlEffs, ctl_order, ctl_fold, ctlOld, ctlBase]

open UNow in
/-- BRIDGE: with no rank-6 keyword rows, the keyword projection is the old fold over the layer-1 value -/
theorem kw6_old (g : Game) (o : GO) (h : lsAll g 6 .ability = []) :
    kw6 g o = lsBits 2 (keywordBanMask g o.p.id) (chars (l1 g o.p).kw (desEff o ++ kwEffsOf g o)) := by
  have h6 : (g.ext lsTag).filterMap (uN g 6 .ability (·.kw) fun c v => { c with kw := v }) = [] := uN_nil g 6 .ability _ _ h
  have v := view_marked g.tbase g o 6 (·.kw) (fun c v => { c with kw := v }) (fun _ _ => rfl)
    (by intro r hr c; rcases (rows_keep g r hr c).2.2.1 with h1 | h1
        · rw [h6] at h1; cases h1
        · exact h1)
    (by intro e he hr c
        rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩
        all_goals first | rfl | (exfalso; exact hr rfl))
    (by intro e he c c' hcc
        rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩
        all_goals simp [onF, txK, hcc])
    (by simp)
  unfold kw6; rw [v, own_rank]
  simp only [ite_true, show ¬ (6 = 2) from by omega, show ¬ (6 = 3) from by omega, show ¬ (6 = 5) from by omega,
    ite_false, List.nil_append]
  rw [fold_two _ _ _ _ _ (by intro e he w; obtain ⟨e0, _, rfl⟩ := List.mem_map.1 he; rfl)]
  rw [order_onF _ _ _ _ (kw_ok g o), fold_onF (·.kw) (fun c v => { c with kw := v }) (fun _ _ => rfl) .ability]
  rfl

open UNow in
/-- BRIDGE: with no rank-12 rows, no rank-3 (text) rows and no text change on o, the keyword-parameter projection
is the old fold -/
theorem kwP6_eq (g : Game) (o : GO) (h : lsAllP g = []) (hx : (g.ext lsTag).filterMap (uX g) = [])
    (htx : g.txt.filter (·.1 == o.p.id) = []) :
    kwP6 g o = (chars (kwpBase g o) (kwPEffsOf g o)).filter
      (fun k => !(keywordBanMask g o.p.id).testBit k.1) := by
  have h12 := uP_nil g h
  have v := view_marked g.tbase g o 6 (·.kwp) (fun c v => { c with kwp := v }) (fun _ _ => rfl)
    (by intro r hr c; rcases (rows_keep g r hr c).2.2.2 with h1 | h1 | h1
        · rw [h12] at h1; cases h1
        · rw [hx] at h1; cases h1
        · exact h1)
    (by intro e he hr c
        rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩
        all_goals first | rfl | (exfalso; exact hr rfl) | (exfalso; rw [htx] at hw; cases hw))
    (by intro e he c c' hcc
        rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩
        all_goals simp [onF, txK, hcc])
    (by simp)
  unfold kwP6; rw [v, own_rank]
  simp only [ite_true, show ¬ (6 = 2) from by omega, show ¬ (6 = 3) from by omega, show ¬ (6 = 5) from by omega,
    ite_false, List.nil_append]
  rw [fold_two' _ _ _ _ _ (by intro e he w; obtain ⟨e0, _, rfl⟩ := List.mem_map.1 he; rfl)]
  rw [order_onF _ _ _ _ (kwp_ok g o), fold_onF (·.kwp) (fun c v => { c with kwp := v }) (fun _ _ => rfl) .ability]
  rfl


/-- 709.4c / 709.5: a split object's printed ability table can come
from two profiles or from the unlocked doors of a battlefield Room. -/
def splitAbilityNames (g : Game) (o : GO) : Option (List Nat) := do
  let normal ← o.nrm
  if l1Hit g o.p.id then none
  else if o.lay == Lay.split && onBf o then
    some (([roomLeftUnlocked, roomRightUnlocked].zip (o.alt.take 2)).filterMap
      (fun (door, face) => if o.p.des.contains door then some face.name else none))
  else if (o.lay == Lay.split || o.lay == Lay.fuse) && o.p.name == normal.name then
    some ((o.alt.take 2).map (·.name))
  else o.prototypeBase.map (fun base => [base.name])

open UNow in
def abOfObject {β : Type} (tab : Nat → List β) (g : Game) (o : GO) (v : CV) : List (Nat × Nat × β) :=
  match splitAbilityNames g o with
  | none => abOf tab v
  | some names =>
    (if v.abP.isSome then names.flatMap (fun name => abOf tab { v with abP := some name, abG := [] })
      else []) ++ abOf tab { v with abP := none }

open UNow in
/-- 113 / 613.1f / 612 (core item 3): the abilities object s has NOW = the ability instances of the ONE pass's value
of s (UNow.abOf: its layer-1 name's printed abilities unless face down, lost by 305.7 in layer 4 or by a
"loses all abilities" row, then the granted instances, in 613.7 order inside layer 6); card table `tab` by name -/
def abNow {β : Type} (tab : Nat → List β) (g : Game) (s : SB.Perm) : List β :=
  (abOfObject tab g (goOf g s) (UNow.uNow g.tbase g (goOf g s) s.id)).map (·.2.2)

/-- the ability fields of a value -/
def abF3 (c : UNow.CV) : Option Nat × List (Nat × Nat) × List (Nat × Nat) := (c.abP, c.abG, c.abX)

theorem fold_keep {β κ : Type} (φ : κ → β → β) (X : List κ) (h : ∀ e ∈ X, ∀ v, φ e v = v) (v : β) :
    X.foldl (fun v e => φ e v) v = v := by
  induction X generalizing v with
  | nil => rfl
  | cons e X ih => simp only [List.foldl_cons]; rw [h e (by simp) v]; exact ih (fun e he => h e (by simp [he])) v

open UNow in
/-- BRIDGE: with no rank-13 store row and no type row that removes rules-text abilities (305.7), s has the
abilities of its layer-1 value (none face down) -/
theorem abNow_base {β : Type} (tab : Nat → List β) (g : Game) (s : SB.Perm)
    (ha : (abilityLines g).filterMap (uA g) = []) (hl : ∀ t ∈ rowsT g, ∀ v, (t.ap v).lost = false) :
    abNow tab g s = (abOfObject tab g (goOf g s) (cvOf g.tbase g (goOf g s))).map (·.2.2) := by
  have keepO : ∀ e ∈ uOwnOf g (goOf g s), ∀ c, abF3 (e.f c) = abF3 c := by
    intro e he c
    rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ <;> rfl
  have v := view_marked g.tbase g (goOf g s) 6 abF3 (fun c v => { c with abP := v.1, abG := v.2.1, abX := v.2.2 })
    (fun _ _ => rfl)
    (by intro r hr c
        rcases uRows_kinds g r hr with ⟨t, ht, rfl⟩ | h1 | h1 | h1 | h1 | h1 | h1
        · simp [abF3, uTr, hl t ht]
        · rcases uC_form g r h1 c with e | ⟨v, e⟩ <;> rw [e] <;> rfl
        · obtain ⟨s, l, e⟩ := uX_form g r h1 c; rw [e]; rfl
        · obtain ⟨v, e⟩ := uN_form g _ _ _ _ r h1 c; rw [e]; rfl
        · obtain ⟨v, e⟩ := uN_form g _ _ _ _ r h1 c; rw [e]; rfl
        · obtain ⟨l, e⟩ := uP_form g r h1 c; rw [e]; rfl
        · rw [ha] at h1; cases h1)
    (fun e he _ c => keepO e he c)
    (fun e he c c' hcc => by rw [keepO e he c, keepO e he c', hcc])
    (by simp)
  have hv : abF3 (uNow g.tbase g (goOf g s) s.id) = abF3 (cvOf g.tbase g (goOf g s)) := by
    rw [show s.id = (goOf g s).p.id by rw [goOf_p], v]
    apply fold_keep
    intro e he w
    have hm : e ∈ uOwnOf g (goOf g s) := by
      have := (List.mem_filter.1 ((List.Perm.mem_iff (List.mergeSort_perm _ _)).1 he)).1; exact this
    simp only [phiF, keepO e hm]; rfl
  unfold abNow
  have e1 : ∀ c c' : UNow.CV, abF3 c = abF3 c' →
      abOfObject tab g (goOf g s) c = abOfObject tab g (goOf g s) c' := by
    intro c c' h
    simp only [abF3, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    unfold abOfObject
    split <;> simp only [abOf, h1, h2, h3]
  rw [e1 _ _ hv]

open UNow in
/-- THEOREM (113.3 + 613.1f on the one pass): s not face down, no rank-13 row, no 305.7 loss: s has the abilities
of its layer-1 name (a copy has the copied card's abilities) -/
theorem abNow_l1 {β : Type} (tab : Nat → List β) (g : Game) (s : SB.Perm) (hd : downNow g s.id = false)
    (ordinary : splitAbilityNames g (goOf g s) = none) (ha : (abilityLines g).filterMap (uA g) = []) (hl : ∀ t ∈ rowsT g, ∀ v, (t.ap v).lost = false) :
    abNow tab g s = tab (l1 g s).name := by
  rw [abNow_base tab g s ha hl]
  simp only [abOfObject, ordinary, abOf, cvOf, goOf_p, hd]
  simp [List.filter_eq_self.2 (fun _ _ => rfl), List.map_map, Function.comp_def, List.zipIdx_map_fst]

open UNow in
/-- THEOREM (708.2a on the one pass): a face-down object with no rank-13 row has no abilities -/
theorem abNow_down {β : Type} (tab : Nat → List β) (g : Game) (s : SB.Perm) (hd : downNow g s.id = true)
    (ha : (abilityLines g).filterMap (uA g) = []) (hl : ∀ t ∈ rowsT g, ∀ v, (t.ap v).lost = false) :
    abNow tab g s = [] := by
  rw [abNow_base tab g s ha hl]
  unfold abOfObject
  split <;> simp [abOf, cvOf, goOf_p, hd]

open UNow in
private theorem projected_abOf_mem {β : Type} (tab : Nat → List β) (v : CV) (a : β)
    (h : a ∈ (abOf tab v).map (·.2.2)) : ∃ n, a ∈ tab n := by
  unfold abOf at h
  simp only [List.map_append, List.mem_append, List.mem_map, List.mem_filter, List.mem_filterMap] at h
  rcases h with ⟨x, ⟨hx, _⟩, rfl⟩ | ⟨x, ⟨e, _, he⟩, rfl⟩
  · split at hx
    · rename_i nm _
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      exact ⟨nm, by have := List.mem_zipIdx' hz; rw [this.2]; exact List.getElem_mem _⟩
    · simp at hx
  · cases hk : (tab e.1)[e.2]? with
    | none => rw [hk] at he; cases he
    | some b => rw [hk] at he; cases he; exact ⟨e.1, List.mem_of_getElem? hk⟩

open UNow in
theorem abNow_mem {β : Type} (tab : Nat → List β) (g : Game) (s : SB.Perm) (a : β)
    (h : a ∈ abNow tab g s) : ∃ n, a ∈ tab n := by
  unfold abNow abOfObject at h
  split at h
  · exact projected_abOf_mem tab _ a h
  · rw [List.map_append, List.mem_append] at h
    rcases h with before | granted
    · split at before
      · obtain ⟨ability, found, rfl⟩ := List.mem_map.mp before
        obtain ⟨name, _, inFace⟩ := List.mem_flatMap.mp found
        apply projected_abOf_mem tab _ _ (List.mem_map.mpr ⟨ability, inFace, rfl⟩)
      · simp at before
    · exact projected_abOf_mem tab _ a granted

open UNow in
theorem own_ctl (g : Game) (x : GO) (e : CEff CV) (h : e ∈ uOwnOf g x) :
    (∀ c, ctlIn g (e.f c).ctrl = true) ∨ ∀ c, (e.f c).ctrl = c.ctrl := by
  unfold uOwnOf at h; simp only [List.mem_append, List.mem_map] at h
  rcases h with ((((⟨e0, h0, rfl⟩ | ⟨w, _, rfl⟩) | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩) | ⟨e0, _, rfl⟩)
  · left; intro c
    unfold ctlEffs at h0; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h0
    simp only [List.mem_filter, Bool.and_eq_true] at hy
    exact hy.2.2
  all_goals exact Or.inr (fun c => rfl)

open UNow in
/-- every value the controller projection can take is the base controller, o's stored controller, a player in
the game (ctlIn), or 0: every record and row sets a player in the game or changes nothing -/
theorem ctlLive_cases (g : Game) (o : GO) (P : Nat → Prop) (hin : ∀ pl, ctlIn g pl = true → P pl)
    (ho : P o.p.ctrl) (hx : ∀ x ∈ g.objs, P x.p.ctrl) (h0 : P 0) : P (ctlLive g o) := by
  have base : ∀ x : GO, P x.p.ctrl → P (ctlBase g x) := by
    intro x hxc; unfold ctlBase; split
    · exact hin _ (by assumption)
    · exact hxc
  unfold ctlLive uNow uPass
  apply LayerMap.charPass_inv (fun m : LayerMap.M CV => ∀ j, P (m j).ctrl) _ _ _ _ ?_ ?_ o.p.id
  · intro j; unfold uBase; split
    · exact base o ho
    · split
      · rename_i x hf; exact base x (hx x (List.mem_of_find?_eq_some hf))
      · exact h0
  · intro e he m hm j
    rcases List.mem_append.1 (mem_uEs _ _ e he) with h1 | h1
    · rcases mem_uOwn g o e h1 with ⟨e0, h0', rfl⟩ | ⟨x, _, _, e0, h0', rfl⟩
      · show P (((LayerMap.lift o.p.id e0).f m) j).ctrl
        simp only [LayerMap.lift]; split
        · rcases own_ctl g o e0 h0' with k | k
          · exact hin _ (k _)
          · rw [k]; exact hm j
        · exact hm j
      · show P (((LayerMap.lift x.p.id e0).f m) j).ctrl
        simp only [LayerMap.lift]; split
        · rcases own_ctl g x e0 h0' with k | k
          · exact hin _ (k _)
          · rw [k]; exact hm j
        · exact hm j
    · obtain ⟨k, r, hk, rfl⟩ := mem_uCes _ e h1
      show P (URow.g r m j).ctrl
      simp only [URow.g]; split
      · rcases (rows_keep g r (List.mem_of_getElem? hk) (m j)).1 with h2 | h2
        · rcases uC_ctl g r h2 (m j) with h3 | h3
          · rw [h3]; exact hm j
          · exact hin _ h3
        · rw [h2]; exact hm j
      · exact hm j


/-- 701.54a: another player gaining control removes the Ring-bearer
designation. Regaining control does not restore the old designation. -/
def removeRingBearer (p : SB.Perm) : SB.Perm :=
  { p with des := p.des.filter (· != .ringBearer) }

@[simp] theorem removeRingBearer_has (p : SB.Perm) :
    (removeRingBearer p).des.contains .ringBearer = false := by
  simp [removeRingBearer, List.contains_iff_mem]

/-- layer 2 written into a permanent (base remembered first) -/
def ctlO (g : Game) (o : GO) : GO :=
  if o.zone == .battlefield then
    let p' : Perm := { o.p with bctl := some (baseCtl o), ctrl := ctlLive g o }
    -- 302.6: a new controller has not controlled it continuously since its turn began
    { o with p := if ctlLive g o == o.p.ctrl then p' else (removeRingBearer p').setF SB.Flag.sick }
  else o

theorem ctlO_loses_ring_bearer (g : Game) (o : GO) (battlefield : o.zone = .battlefield)
    (changed : ctlLive g o ≠ o.p.ctrl) : (ctlO g o).p.des.contains .ringBearer = false := by
  simp [ctlO, battlefield, changed, SB.Perm.setF, removeRingBearer]

/-- recompute layer 2 for every permanent -/
def setCtl (g : Game) : Game := { g with objs := g.objs.map (ctlO g) }

theorem colEffs_fold (i : Nat) : ∀ (l : List (Nat × Bool × Nat × Bool)) (c : Nat),
    ((l.filter (·.1 == i)).map (fun e => (⟨.color, 0, 0, 0, if e.2.1 then fun _ => e.2.2.1 else (· ||| e.2.2.1)⟩ : CEff Nat))).foldl
      (fun c e => e.f c) c = l.foldl (fun c e => if e.1 == i then (if e.2.1 then e.2.2.1 else c ||| e.2.2.1) else c) c
  | [], _ => rfl
  | e :: l, c => by
    by_cases h : e.1 == i
    · simp only [List.filter_cons, h, if_true, List.map_cons, List.foldl_cons]
      rw [colEffs_fold i l]; congr 1; by_cases h2 : e.2.1 <;> simp [h2]
    · simp only [List.filter_cons, h, List.foldl_cons]; simp only [Bool.false_eq_true, if_false]; exact colEffs_fold i l c

/-- BRIDGE: with no store rows on s, colNow is the old reader (Game.ceffs folded in list order) -/
theorem colOld_chars (g : Game) (s : SB.Perm) : chars s.color (colEffs g s) = colOld g s := by
  unfold chars order colEffs colOld
  rw [List.mergeSort_of_pairwise]
  · exact colEffs_fold s.id g.ceffs s.color
  · have hm : ∀ a ∈ (g.ceffs.filter (·.1 == s.id)).map (fun e => (⟨.color, 0, 0, 0, if e.2.1 then fun _ => e.2.2.1 else (· ||| e.2.2.1)⟩ : CEff Nat)),
        a.layer = .color ∧ a.ts = 0 ∧ a.ap = 0 ∧ a.pos = 0 := by
      intro a ha; obtain ⟨x, _, rfl⟩ := List.mem_map.1 ha; exact ⟨rfl, rfl, rfl, rfl⟩
    apply List.Pairwise.imp_of_mem _ (List.pairwise_of_forall (R := fun _ _ => True) (fun _ _ => trivial))
    intro a b ha hb _; obtain ⟨h1, h2, h3, h4⟩ := hm a ha; obtain ⟨h5, h6, h7, h8⟩ := hm b hb
    simp [before, h1, h2, h3, h4, h5, h6, h7, h8]
/-- BRIDGE: with no rank-5 store rows, colNow is the old reader over the layer-1 value (copy, face-down) -/
theorem colNow_old (g : Game) (s : SB.Perm) (h : lsAll g 5 .color = []) : colNow g s = colOld g (l1 g s) := by
  rw [colNow_pre g s h, show colEffs g s = colEffs g (l1 g s) by simp [colEffs, l1_id], colOld_chars]

/-- 105.4: how many of the five colours a colour value has -/
def nCol (c : Nat) : Nat := (List.range 5).countP fun i => c.testBit i

/-! ## W1b: further qualities (code 0 with q / 8 = k ≥ 1; code 0 with q / 8 = 0 stays "everything") -/

/-- subtype ids read by the further qualities (card data uses the same codes; Equipment is 9001, GameAttach) -/
def Sub.saga : Nat := 9010
def Sub.villain : Nat := 9016
def Sub.outlaws : List Nat := [9011, 9012, 9013, 9014, 9015]   -- 700.12: Assassin, Mercenary, Pirate, Rogue, Warlock
def Sub.basics : List Nat := [9020, 9021, 9022, 9023, 9024]    -- 305.6: Plains, Island, Swamp, Mountain, Forest

/-- 105.5: the ten colour pairs as colour values (Col bits): WU WB UB UR BR BG RG RW GW GU -/
def colPairs : List Nat := [3, 5, 6, 10, 12, 20, 24, 9, 17, 18]

/-- 700.9: s has a counter on it, or is equipped, or is enchanted by an Aura its controller controls -/
def modifiedQ (g : Game) (s : SB.Perm) : Bool :=
  decide (0 < s.plus + s.minus + s.capped + s.lore + s.ctrs.length + s.loyalty + s.defense) || s.kwc != 0 ||
  g.objs.any (fun x => x.zone == .battlefield && x.p.attached == some s.id && (x.p.subs.contains 9001 || (x.p.aura && x.p.ctrl == s.ctrl)))

/-- the further qualities: 1 historic (700.6), 2 outlaw (700.12), 3 modified (700.9), 4 basic land (305.8),
5 has a basic land type (305.6), 6 worthy (700.16), 7..16 exactly the colour pair colPairs[k-7] (105.5) -/
def Qual.x (g : Game) (k : Nat) (s : SB.Perm) : Bool :=
  if k = 1 then s.isLegendary || s.hasType SB.CT.artifact || s.subs.contains Sub.saga
  else if k = 2 then s.subs.any (fun t => Sub.outlaws.contains t)
  else if k = 3 then modifiedQ g s
  else if k = 4 then s.sup.testBit SB.Sup.basic && s.hasType SB.CT.land
  else if k = 5 then s.subs.any (fun t => Sub.basics.contains t)
  else if k = 6 then s.isLegendary && !s.subs.contains Sub.villain && ((colNow g s).testBit SB.Col.red || (colNow g s).testBit SB.Col.white)
  else if 7 ≤ k && k < 17 then (colPairs[k - 7]?).any (fun c => colNow g s == c)
  else false

/-- 702.16a/702.14a: THE quality-matching function. A quality code q (the parameter of a
protection or landwalk instance) names a class of objects by their current characteristics:
q % 8 = 0 everything (702.16j), 1 card type q/8 (Perm.hasType), 2 subtype q/8 (landwalk types,
creature types), 3 controlled by player q/8 (702.16k), 4 named q/8, 5 colour q/8 (colNow,
layer 5), 6 colourless, 7 multicoloured (q/8 = 0) / monocoloured (q/8 ≠ 0) (105.4). Every protection/landwalk check in the loop reads only this. -/
def Qual.hits (g : Game) (q : Nat) (s : SB.Perm) : Bool :=
  match q % 8 with
  | 0 => q / 8 == 0 || Qual.x g (q / 8) s   -- W1b: q / 8 = 0 everything (702.16j); else a further quality (Qual.x)
  | 1 => s.hasType (q / 8)
  | 2 => s.subs.contains (q / 8)
  | 3 => s.ctrl == q / 8
  | 4 => s.name == q / 8
  | 5 => (colNow g s).testBit (q / 8)      -- 702.16a "from [colour]" (105.1 Col bits)
  | 6 => colNow g s == 0                    -- 105.2c "from colourless"
  | 7 => if q / 8 == 0 then decide (2 ≤ nCol (colNow g s)) else nCol (colNow g s) == 1   -- 105.4 q/8 = 0 multicoloured, else monocoloured
  | _ => false

/-- 702.16: o has protection (live layer 6, kwP6) from a quality that source s has -/
def protFrom (g : Game) (o : GO) (s : SB.Perm) : Bool :=
  (kwP6 g o).any fun v => v.1 == SB.Flag.protection && Qual.hits g v.2 s

/-- 702.14c: o has a landwalk (live, kwP6) whose land quality some land player dp controls on
the battlefield has -/
def walksVs (g : Game) (o : GO) (dp : Nat) : Bool :=
  (kwP6 g o).any fun v => v.1 == SB.Flag.landwalk &&
    g.objs.any fun l => l.zone == .battlefield && l.p.ctrl == dp && l.p.hasType SB.CT.land && Qual.hits g v.2 l.p

/-- 702.21a: ward costs of o now (one per ward instance in kwP6) -/
def wardCosts (g : Game) (o : GO) : List Nat :=
  ((kwP6 g o).filter fun v => v.1 == SB.Flag.ward).map (·.2)

/-- the store's player-stage rows on player pl (613.10): add / remove a protection quality -/
def lsPl (g : Game) (pl : Nat) : List (CEff (List Nat)) :=
  (g.ext lsTag).filterMap fun row => match row with
    | [p, rk, md, v, ts, st] =>
      if p.toNat == pl && rk == 11 && lsLive g st then
        some ⟨.copy, ts.toNat, 0, 0, if md = 2 then (·.filter (· != v.toNat)) else (· ++ [v.toNat])⟩ else none
    | _ => none

/-- the store's player rows (rank 11, 613.10) as map-pass rows over seats: `[pl, 11, md, q, ts, end]` (md 2
removes quality q, else adds it), or with `cda, src, need` appended: pl < 0 = every player whose current
protection list has quality need; exists while src is on the battlefield -/
def lsRowPl (g : Game) : List Int → Option (LayerMap.Row (List Nat))
  | [p, r, md, v, ts, st] =>
    if r == 11 && lsLive g st then
      some ⟨.copy, p, ts.toNat, false, true, fun _ => true, fun _ => true,
        if md = 2 then (·.filter (· != v.toNat)) else (· ++ [v.toNat]), true⟩ else none
  | p :: r :: md :: v :: ts :: st :: _ :: src :: need :: _ =>
    if r == 11 && lsLive g st then
      some ⟨.copy, p, ts.toNat, false, lsOnBf g src.toNat, fun j => decide (j < g.pls.length), (·.contains need.toNat),
        if md = 2 then (·.filter (· != v.toNat)) else (· ++ [v.toNat]), src == 0⟩ else none
  | _ => none

def lsAllPl (g : Game) : List (LayerMap.Row (List Nat)) := (g.ext lsTag).filterMap (lsRowPl g)

/-- 613.10: player pl's protection qualities NOW: the general pass over every seat's stored qualities
with the store's player rows in timestamp/dependency order (613.8 among player effects) -/
def protQ (g : Game) (pl : Nat) : List Nat :=
  LayerMap.pass (List.range g.pls.length) (fun j => ((g.pls[j]?).map (·.prot)).getD []) pl [] (lsAllPl g) pl
def protPl (g : Game) (pl : Nat) (s : SB.Perm) : Bool :=
  (protQ g pl).any fun q => Qual.hits g q s

/-- 702.11 player hexproof from a quality source s has (live, like Pl.prot) -/
def hexPl (g : Game) (pl : Nat) (s : SB.Perm) : Bool :=
  ((g.pls[pl]?).map (·.hexq)).getD [] |>.any fun q => Qual.hits g q s

/-- 702.18 player shroud -/
def shroudPl (g : Game) (pl : Nat) : Bool := ((g.pls[pl]?).map (·.shroud)).getD false

/-- 702.21a ward triggers as stack keys (object id, wardRaw sid k): the ward of an object for
the targeting spell/ability sid with cost k. Ward keys are 2 modulo 4 and above every card
ability index (an object has fewer than wardN printed abilities; costs below wardN - 1); cost wardN - 1 marks "paid" -/
def wardN : Nat := 1024
def wardRaw (sid k : Nat) : Nat := 4 * (wardN + sid * wardN + k) + 2
def wardKey (sid k : Nat) : Nat := wardRaw sid (min k (wardN - 2))
/-- 701.6a/702.21a: the entry a ward trigger names, as one number (injective, no cap): a target
event carries (sid, ix) with ix = 0 for a spell (sid = its unique object id) and ix = u + 1 for an
ability entry with unique entry id u (113.7a: each ability on the stack is its own object) -/
def ecode (y : Nat × Nat) : Nat := if y.2 = 0 then 2 * y.1 else 2 * (y.2 - 1) + 1
def isWard (x : Nat × Nat) : Bool := x.2 % 4 == 2 && 4 * wardN + 2 ≤ x.2
/-- 702.85a cascade triggers as stack keys (spell id, cascKey): odd (no activated ability has an
index of wardN or more), so neither a spell (0), a printed trigger (even) nor a ward key -/
def cascKey : Nat := 2 * wardN + 1
def isCasc (x : Nat × Nat) : Bool := x.2 == cascKey
/-- 702.85b: the cascade instances an object has now (layer 6, kwP6) -/
def cascN (g : Game) (o : GO) : Nat := ((kwP6 g o).filter fun v => v.1 == SB.Flag.cascade).length
def wardSid (x : Nat × Nat) : Nat := ((x.2 - 2) / 4 - wardN) / wardN
def wardCostOf (x : Nat × Nat) : Nat := ((x.2 - 2) / 4 - wardN) % wardN
/-- the entry a ward trigger counters: (spell id, 0) or (ability entry id, 1) -/
def wardTgt (x : Nat × Nat) : Nat × Nat := if wardSid x % 2 = 0 then (wardSid x / 2, 0) else (wardSid x / 2, 1)

/-! ## W3: stack keys of triggered keywords (KT rows) and game-inherent triggers (Game.gT)
Odd and above cascKey, so never a spell (0), a printed trigger (even), a ward key (even) or a cascade
key. Keyword key: row j (< 64), parameter p (< 1024), controller c (< 64), subject x; inherent key:
row j, controller c, subject x (the stack entry's source number is x: such an ability has no source). -/
def ktBase : Nat := 2 * wardN + 3
def kwKey (j p c x : Nat) : Nat := ktBase + 4 * (j + 64 * (c + 64 * (p + 1024 * x)))
def gtKey (j c x : Nat) : Nat := ktBase + 2 + 4 * (j + 64 * (c + 64 * x))
/-- the entry is a triggered keyword or a game-inherent trigger -/
def isKT (k : Nat × Nat) : Bool := k.2 % 2 == 1 && ktBase ≤ k.2
/-- the entry is a game-inherent trigger (Game.gT) -/
def isGT (k : Nat × Nat) : Bool := isKT k && (k.2 - ktBase) % 4 == 2
def ktJ (k : Nat × Nat) : Nat := (k.2 - ktBase) / 4 % 64
def ktC (k : Nat × Nat) : Nat := (k.2 - ktBase) / 4 / 64 % 64
def ktP (k : Nat × Nat) : Nat := (k.2 - ktBase) / 4 / 64 / 64 % 1024
def ktX (k : Nat × Nat) : Nat := if isGT k then (k.2 - ktBase) / 4 / 64 / 64 else (k.2 - ktBase) / 4 / 64 / 64 / 1024

/-- The spell's current type, including cast marks and continuous type effects.
Use the object's printed profile when the game has no type-table entry for it. -/
def stackCreatureNow (g : Game) (id : Nat) : Option Bool :=
  (g.objs.find? (fun o => o.p.id == id && o.zone == .stack)).map fun o =>
    let profile := l1 g o.p
    let printed := fun name =>
      let types := g.tbase name
      if name == profile.name && types.ctype == 0 && !types.cre && types.subs.isEmpty then
        ⟨profile.ctype, profile.isCreature, profile.subs⟩
      else types
    (UNow.tyU printed g o).cre

/-- W3: the view a trigger condition reads -/
def Game.view (g : Game) : GV :=
  ⟨g.objs, g.pls, g.evs, g.tst, g.apl, g.ext, fun i => ((g.objs.find? (·.p.id == i)).map (kwP6 g)).getD [],
   fun i => ((g.objs.find? (·.p.id == i)).map (kw6 g)).getD 0, g.pctr, g.cleanups, seatAllowed g, stackCreatureNow g, fun id => (g.addp.lookup id).getD []⟩

/-- the object with id i anywhere in the game -/
def objById (g : Game) (i : Nat) : Option GO := g.objs.find? fun o => o.p.id == i

/-- R9 (616.1c): the entry record says o enters as a copy of object (value - 1) (row slot 3; 0 = not) -/
def Game.entCp (g : Game) (o : GO) : Nat :=
  match (g.ext 91).find? (fun r => r.head? == some ((o.p.id : Nat) : Int) && r.getD 3 0 != 0) with
  | some r => (r.getD 3 0).toNat
  | none => 0

/-- R9 (616.1d): the entry record says o enters with its back face up (row slot 4) -/
def Game.entBk (g : Game) (o : GO) : Bool :=
  (g.ext 91).any (fun r => r.head? == some ((o.p.id : Nat) : Int) && r.getD 4 0 != 0)

/-- R9 (616.1c / 707.2): the entering permanent's values as a copy of the recorded object (all its copiable
values through layer 1, as CovW1_K11.cpH); no record or no such object: unchanged -/
def entCopy (g : Game) (o : GO) (p : Perm) : Perm :=
  if g.entCp o = 0 then p else
  match objById g (g.entCp o - 1) with
  | some s => wear (cvKey s (l1k g s)) p
  | none => p

@[simp] theorem entCopy_id (g : Game) (o : GO) (p : Perm) : (entCopy g o p).id = p.id := by
  unfold entCopy; split
  · rfl
  · split <;> simp [wear]
@[simp] theorem entCopy_ctrl (g : Game) (o : GO) (p : Perm) : (entCopy g o p).ctrl = p.ctrl := by
  unfold entCopy; split
  · rfl
  · split <;> simp [wear]
@[simp] theorem entCopy_attached (g : Game) (o : GO) (p : Perm) : (entCopy g o p).attached = p.attached := by
  unfold entCopy; split
  · rfl
  · split <;> simp [wear]
@[simp] theorem entCopy_tapped (g : Game) (o : GO) (p : Perm) : (entCopy g o p).tapped = p.tapped := by
  unfold entCopy; split
  · rfl
  · split <;> simp [wear]
@[simp] theorem entCopy_plus (g : Game) (o : GO) (p : Perm) : (entCopy g o p).plus = p.plus := by
  unfold entCopy; split
  · rfl
  · split <;> simp [wear]
@[simp] theorem entCopy_ctrs (g : Game) (o : GO) (p : Perm) : (entCopy g o p).ctrs = p.ctrs := by
  unfold entCopy; split
  · rfl
  · split <;> simp [wear]
@[simp] theorem entCopy_lore (g : Game) (o : GO) (p : Perm) : (entCopy g o p).lore = p.lore := by
  unfold entCopy; split
  · rfl
  · split <;> simp [wear]
/-- no copy record: nothing changes -/
theorem entCopy_none (g : Game) (o : GO) (p : Perm) (h : g.entCp o = 0) : entCopy g o p = p := by
  simp [entCopy, h]

/-- R9: the copy record applies only to a move onto the battlefield (616.1c is about entering) -/
def entCopyZ (g : Game) (o : GO) (z : Zone) (p : Perm) : Perm := if z = .battlefield then entCopy g o p else p
@[simp] theorem entCopyZ_id (g : Game) (o : GO) (z : Zone) (p : Perm) : (entCopyZ g o z p).id = p.id := by
  unfold entCopyZ; split <;> simp
@[simp] theorem entCopyZ_ctrl (g : Game) (o : GO) (z : Zone) (p : Perm) : (entCopyZ g o z p).ctrl = p.ctrl := by
  unfold entCopyZ; split <;> simp
@[simp] theorem entCopyZ_bctl (g : Game) (o : GO) (z : Zone) (p : Perm) :
    (entCopyZ g o z p).bctl = p.bctl := by
  unfold entCopyZ entCopy
  split
  · split
    · rfl
    · split <;> simp [wear]
  · rfl
@[simp] theorem entCopyZ_attached (g : Game) (o : GO) (z : Zone) (p : Perm) : (entCopyZ g o z p).attached = p.attached := by
  unfold entCopyZ; split <;> simp
@[simp] theorem entCopyZ_tapped (g : Game) (o : GO) (z : Zone) (p : Perm) : (entCopyZ g o z p).tapped = p.tapped := by
  unfold entCopyZ; split <;> simp
@[simp] theorem entCopyZ_plus (g : Game) (o : GO) (z : Zone) (p : Perm) : (entCopyZ g o z p).plus = p.plus := by
  unfold entCopyZ; split <;> simp
@[simp] theorem entCopyZ_ctrs (g : Game) (o : GO) (z : Zone) (p : Perm) : (entCopyZ g o z p).ctrs = p.ctrs := by
  unfold entCopyZ; split <;> simp
@[simp] theorem entCopyZ_off (g : Game) (o : GO) (z : Zone) (p : Perm) (hz : z ≠ .battlefield) : entCopyZ g o z p = p := by
  simp [entCopyZ, hz]
@[simp] theorem entCopy_ts (g : Game) (o : GO) (p : Perm) : (entCopy g o p).ts = p.ts := by
  unfold entCopy; split
  · rfl
  · split <;> simp [wear]
@[simp] theorem entCopyZ_ts (g : Game) (o : GO) (z : Zone) (p : Perm) : (entCopyZ g o z p).ts = p.ts := by
  unfold entCopyZ; split <;> simp
theorem entCopyZ_none (g : Game) (o : GO) (z : Zone) (p : Perm) (h : g.entCp o = 0) : entCopyZ g o z p = p := by
  unfold entCopyZ; split <;> simp [entCopy_none _ _ _ h]

/-- R9 (616.1d / 712.8): the back-face record for the new object n -/
def entTb (g : Game) (o : GO) (n : Nat) : List (Nat × Nat) := if g.entBk o then (n, 0) :: g.tback else g.tback

/-- 702.16d: damage from source id src to object id t is prevented by protection -/
def protDmg (g : Game) (src t : Nat) : Bool :=
  match objById g t, objById g src with
  | some o, some s => protFrom g o s.p
  | _, _ => false

/-- 702.16d for a player: damage from source id src to player pl is prevented -/
def protDmgPl (g : Game) (src pl : Nat) : Bool :=
  match objById g src with
  | some s => protPl g pl s.p
  | none => false

/-- 603.7b: a delayed trigger with a stated duration triggers each time -/
def DT.lasting (d : DT) : Bool := !d.dur.isOnce

/-- 611.2b: the duration has not ended: its "for as long as" condition still holds -/
def DT.alive (g : Game) (d : DT) : Bool :=
  match d.dur with
  | .while c => c (liveObjs g) g.pls
  | .eot => g.cleanups == d.tag   -- 514.2: over once a cleanup has happened since it was created
  | _ => true

/-- 603.7c: a resolving delayed trigger with stack key y may act on object i only if every
reference it made to i still finds i in the expected zone (else it does nothing to it) -/
def refOk (g : Game) (y : Nat × Nat) (i : Nat) : Bool :=
  g.drefs.all (fun r => !(r.1 == y && r.2.1 == i) || g.objs.any (fun x => x.p.id == i && x.zone == r.2.2))

def battleProtectorTag : Nat := 183

def setBattleProtector (g : Game) (battle player : Nat) : Game :=
  { g with ext := fun tag => if tag = battleProtectorTag then
      [(battle : Int), (player : Int)] :: (g.ext tag).filter (·.head? != some (battle : Int))
    else g.ext tag }

def battleProtectorFromRow (battle : Nat) : List Int → Option Nat
  | [id, player] => if id = Int.ofNat battle then some player.toNat else none
  | _ => none

def recordedBattleProtector (g : Game) (battle : Nat) : Option Nat :=
  (g.ext battleProtectorTag).findSome? (battleProtectorFromRow battle)

@[simp] theorem recordedBattleProtector_set (g : Game) (battle player : Nat) :
    recordedBattleProtector (setBattleProtector g battle player) battle = some player := by
  simp [recordedBattleProtector, setBattleProtector, battleProtectorFromRow]

private def protectorPermanent (g : Game) (battle : Nat) : Option SB.Perm :=
  (g.objs.find? fun o => o.p.id == battle && onBf o).map (·.p)

def battleProtectorLegal (g : Game) (battle player : Nat) : Bool :=
  ((g.pls[player]?).any (!·.lost)) && (protectorPermanent g battle).all fun permanent =>
    if permanent.siege then teamOf g permanent.ctrl != teamOf g player
    else if permanent.battleNS then permanent.ctrl == player else true

def battleProtectorChoiceKey : Nat := 2 ^ 42

def chooseBattleProtector (g : Game) (battle : Nat) : Option Nat :=
  match (List.range g.pls.length).filter (battleProtectorLegal g battle) with
  | [] => none
  | player :: rest =>
    let controller := ((protectorPermanent g battle).map (·.ctrl)).getD 0
    some ((player :: rest).getD (g.picks (controller, battleProtectorChoiceKey + battle)) player)

def currentBattleProtector (g : Game) (designated : Option Nat) (battle : Nat) : Option Nat :=
  match designated with
  | some player =>
    if battleProtectorLegal g battle player then some player
    else if (allAttackedBattleIds g).contains battle then none else chooseBattleProtector g battle
  | none => if (allAttackedBattleIds g).contains battle then none else chooseBattleProtector g battle

/-- 801.2d: a permanent is in range through its controller and a
battle can also be reached through its protector. -/
def battlefieldPermanentInRange (g : Game) (controller : Nat) (target : SB.Perm) : Bool :=
  combatSeatInRange g controller target.ctrl ||
    (target.hasType SB.CT.battle &&
      let designated := recordedBattleProtector g target.id
      (!target.siege || designated.isSome) &&
        (currentBattleProtector g designated target.id).any (combatSeatInRange g controller))

/-- An attachment on a Siege waiting for its entry choice is checked
once the protector is selected. -/
def attachmentHostInRange (g : Game) (attachment host : SB.Perm) : Bool :=
  battlefieldPermanentInRange g attachment.ctrl host ||
    (host.hasType SB.CT.battle && host.siege && (recordedBattleProtector g host.id).isNone)

theorem battlefieldPermanentInRange_retire (g : Game) :
    battlefieldPermanentInRange (retireBattleAttacks g) = battlefieldPermanentInRange g := by
  funext controller target
  unfold battlefieldPermanentInRange
  dsimp only
  have current (choice : Option Nat) :
      currentBattleProtector (retireBattleAttacks g) choice target.id =
        currentBattleProtector g choice target.id := by
    unfold currentBattleProtector
    rw [allAttackedBattleIds_retire]
    rfl
  rw [show recordedBattleProtector (retireBattleAttacks g) target.id =
      recordedBattleProtector g target.id from rfl, current]
  rfl

/-- Each row exempts one protection instance from removing the named
attachment. Each grant has its own timestamp. An attachment of -1
allows all Auras. -/
def attachmentProtectionTag : Nat := 191

def attachmentProtectionExemptions (g : Game) (host attachment : GO) (quality : Nat) : Nat :=
  (g.ext attachmentProtectionTag).eraseDups.countP fun
    | [permanent, except, protection, source, ending, _] =>
      permanent == (host.p.id : Int) && protection == (quality : Int) &&
        (except == (attachment.p.id : Int) || (except == -1 && attachment.p.aura)) &&
        (source < 0 || lsOnBf g source.toNat) && lsLive g ending
    | _ => false

/-- Exemptions only affect an attachment already on this host. Every
other active instance of the same quality continues to apply. -/
def protFromAttachment (g : Game) (host attachment : GO) : Bool :=
  if (g.ext attachmentProtectionTag).isEmpty || attachment.p.attached != some host.p.id then
    protFrom g host attachment.p
  else
    let keywords := kwP6 g host
    keywords.any fun (flag, quality) =>
      flag == SB.Flag.protection && Qual.hits g quality attachment.p &&
        attachmentProtectionExemptions g host attachment quality <
          keywords.countP (· == (SB.Flag.protection, quality))

/-- Attachment restriction for state-based actions (702.16c, 801.8, 801.9). -/
def shieldAtt (g : Game) (t a : Nat) : Bool :=
  match objById g t, objById g a with
  | some h, some x => protFromAttachment g h x || !attachmentHostInRange g x.p h.p
  | _, _ => false

/-- Attachment restriction for an Aura enchanting a player (702.16c/e, 801.8). -/
def shieldPlAtt (g : Game) (pl a : Nat) : Bool :=
  match objById g a with
  | some x => protPl g pl x.p || !combatSeatInRange g x.p.ctrl pl
  | none => false

/-! ## 810.8 (R104, GAPS 373): team-aware loss checks -/

/-- the seats on seat k's team (k included) -/
def mates (g : Game) (k : Nat) : List Nat := (List.range g.pls.length).filter (fun j => teamOf g j == teamOf g k)

/-- 810.4/810.9: the team's shared life total (sum of its members' life changes, CR/TeamR103) -/
def teamLife (g : Game) (k : Nat) : Int := ((mates g k).map (fun j => (g.pls[j]?.map (·.life)).getD 0)).sum

/-- 810.10: the team's shared poison counters -/
def teamPoison (g : Game) (k : Nat) : Nat := ((mates g k).map (fun j => (g.pls[j]?.map (·.poison)).getD 0)).sum

/-- 810.8d/810.11: poison counters that make a team lose: 15 for two players, +5 per extra member -/
def poisonCap (g : Game) (k : Nat) : Nat := 5 * (mates g k).length + 5

/-- 810.8a: some player of seat k's team has lost -/
def mateLost (g : Game) (k : Nat) : Bool := (mates g k).any (fun j => (g.pls[j]?.map (·.lost)).getD false)

/-- the record SB.loses reads for seat k in a shared-team game: 704.5a/c read the TEAM's life
(<= 0, 810.8c) and poison (>= cap, 810.8d); a lost teammate counts as a loss (810.8a) -/
def tv (g : Game) (k : Nat) (p : Pl) : Pl :=
  { p with life := (if teamLife g k ≤ 0 then 0 else 1), poison := (if sharedPoison g then (if poisonCap g k ≤ teamPoison g k then 10 else 0) else p.poison),
           drewEmpty := p.drewEmpty || mateLost g k }

def tvl (g : Game) : Nat → List Pl → List Pl
  | _, [] => []
  | k, p :: ps => tv g k p :: tvl g (k+1) ps

/-- 809.5 (R106): the Emperor variant is in force (teams with an emperor each; not with shared life) -/
def empG (g : Game) : Bool := g.emp.isSome && g.team.isSome && !shared g

/-- 809.5b/104.3i: the emperor of seat k's team has lost (none = no emperor) -/
def empLost (g : Game) (k : Nat) : Bool :=
  match g.emp with
  | none => false
  | some E => (g.pls[E (teamOf g k)]?.map (·.lost)).getD false

/-- the record SB.loses reads for seat k in an Emperor game: a lost emperor counts as a loss (809.5b) -/
def ev (g : Game) (k : Nat) (p : Pl) : Pl := { p with drewEmpty := p.drewEmpty || empLost g k }

def evl (g : Game) : Nat → List Pl → List Pl
  | _, [] => []
  | k, p :: ps => ev g k p :: evl g (k+1) ps

/-- the player records the SBA check reads: the real ones, or the team view in a shared-team game -/
def plView (g : Game) : List Pl := if shared g then tvl g 0 g.pls else if empG g then evl g 0 g.pls else g.pls

/-- 810.9a/119 (R106): the life total a cost or effect reads for seat k: the team's in a shared-team game -/
def lifeV (g : Game) (k : Nat) : Int := if shared g then teamLife g k else (g.pls[k]?.map (·.life)).getD 0

/-- 810.10a (R106): the poison counters an effect reads for seat k: the team's in a shared-team game -/
def poisonV (g : Game) (k : Nat) : Nat := if sharedPoison g then teamPoison g k else (g.pls[k]?.map (·.poison)).getD 0

def emk (g : Game) : Nat → List Pl → List Pl
  | _, [] => []
  | k, p :: ps => (if loses (ev g k p) then { p with lost := true } else p) :: emk g (k+1) ps

theorem emk_live_le (g : Game) : ∀ (k : Nat) (ps : List Pl),
    ((emk g k ps).filter fun p => !p.lost).length ≤ (ps.filter fun p => !p.lost).length
  | _, [] => by simp [emk]
  | k, p :: ps => by
    have ih := emk_live_le g (k+1) ps
    simp only [emk, List.filter_cons]
    by_cases hl : loses (ev g k p) = true
    · have : p.lost = false := by simp [loses, ev] at hl; exact hl.1
      simp [hl, this]; omega
    · simp only [hl]; simp; cases hp : p.lost <;> simp [hp] <;> omega

theorem emk_live_lt (g : Game) : ∀ (k : Nat) (ps : List Pl), (evl g k ps).any loses = true →
    ((emk g k ps).filter fun p => !p.lost).length < (ps.filter fun p => !p.lost).length
  | _, [], h => by simp [evl] at h
  | k, p :: ps, h => by
    have hle := emk_live_le g (k+1) ps
    simp only [emk, List.filter_cons]
    by_cases hl : loses (ev g k p) = true
    · have : p.lost = false := by simp [loses, ev] at hl; exact hl.1
      simp [hl, this]; omega
    · have h' : (evl g (k+1) ps).any loses = true := by simp [evl] at h; simp_all
      have := emk_live_lt g (k+1) ps h'
      simp only [hl]; simp; cases hp : p.lost <;> simp [hp] <;> omega

/-- 704.5a-c / 810.8a,c,d: mark the losers of a shared-team game -/
def tmk (g : Game) : Nat → List Pl → List Pl
  | _, [] => []
  | k, p :: ps => (if loses (tv g k p) then { p with lost := true } else p) :: tmk g (k+1) ps

@[simp] theorem tv_lost (g : Game) (k : Nat) (p : Pl) : (tv g k p).lost = p.lost := rfl

theorem tvl_length (g : Game) : ∀ (k : Nat) (ps : List Pl), (tvl g k ps).length = ps.length
  | _, [] => rfl
  | k, _ :: ps => by simp [tvl, tvl_length g (k+1) ps]

theorem tmk_live_le (g : Game) : ∀ (k : Nat) (ps : List Pl),
    ((tmk g k ps).filter fun p => !p.lost).length ≤ (ps.filter fun p => !p.lost).length
  | _, [] => by simp [tmk]
  | k, p :: ps => by
    have ih := tmk_live_le g (k+1) ps
    simp only [tmk, List.filter_cons]
    by_cases hl : loses (tv g k p) = true
    · have : p.lost = false := by simp [loses] at hl; exact hl.1
      simp [hl, this]; omega
    · simp only [hl]; simp; cases hp : p.lost <;> simp [hp] <;> omega

theorem tmk_live_lt (g : Game) : ∀ (k : Nat) (ps : List Pl), (tvl g k ps).any loses = true →
    ((tmk g k ps).filter fun p => !p.lost).length < (ps.filter fun p => !p.lost).length
  | _, [], h => by simp [tvl] at h
  | k, p :: ps, h => by
    have hle := tmk_live_le g (k+1) ps
    simp only [tmk, List.filter_cons]
    by_cases hl : loses (tv g k p) = true
    · have : p.lost = false := by simp [loses] at hl; exact hl.1
      simp [hl, this]; omega
    · have h' : (tvl g (k+1) ps).any loses = true := by simp [tvl] at h; simp_all
      have := tmk_live_lt g (k+1) ps h'
      simp only [hl]; simp; cases hp : p.lost <;> simp [hp] <;> omega

/-- the new player records of an SBA round -/
def markPls (g : Game) : List Pl :=
  if shared g then tmk g 0 g.pls else if empG g then emk g 0 g.pls else g.pls.map (fun p => if loses p then { p with lost := true } else p)

/-- the SBA view depends only on the players, the teams, shared life and the emperors -/
theorem plView_congr4 {g g' : Game} (h1 : g'.pls = g.pls) (h2 : g'.team = g.team) (h3 : g'.tshare = g.tshare) (h4 : g'.emp = g.emp) :
    plView g' = plView g := by
  have e0 : teamOf g' = teamOf g := by funext k; simp only [teamOf, h2]
  have em : mates g' = mates g := by funext k; simp only [mates, e0, h1]
  have eL : teamLife g' = teamLife g := by funext k; unfold teamLife; rw [em, h1]
  have eP : teamPoison g' = teamPoison g := by funext k; unfold teamPoison; rw [em, h1]
  have eC : poisonCap g' = poisonCap g := by funext k; unfold poisonCap; rw [em]
  have eM : mateLost g' = mateLost g := by funext k; unfold mateLost; rw [em, h1]
  have eShare : sharedPoison g' = sharedPoison g := by
    simp only [sharedPoison, shared, h1, h2, h3]
  have ht : tv g' = tv g := by funext k p; unfold tv; rw [eL, eP, eC, eM, eShare]
  have hl : ∀ i ps, tvl g' i ps = tvl g i ps := by
    intro i ps; induction ps generalizing i with
    | nil => rfl
    | cons p ps ih => simp only [tvl, ht, ih]
  have eE : empLost g' = empLost g := by funext k; unfold empLost; rw [h4, e0, h1]
  have he : ev g' = ev g := by funext k p; unfold ev; rw [eE]
  have hl2 : ∀ i ps, evl g' i ps = evl g i ps := by
    intro i ps; induction ps generalizing i with
    | nil => rfl
    | cons p ps ih => simp only [evl, he, ih]
  unfold plView empG shared; rw [h2, h3, h4, h1, hl, hl2]

end CR.Gm

/-! # R7 (core item 2): the replacement event type and the game's rows live HERE, below the SBA round, so
that state-based zone changes are events of the one step (hoisted from GameEff, DmgLoop, GameMove,
ReplOne, ReplGame; same names) -/
namespace CR.Gm
open CR.SB

inductive Prim where
  | dmg (tgt n : Nat)          -- object id
  | dmgPl (pl n : Nat) (cmb : Bool := false)   -- cmb: combat damage (510.2)
  | plus (tgt n : Nat) | minus (tgt n : Nat)
  | life (pl : Nat) (d : Int)
  | poison (pl n : Nat)          -- 122.1/104.3d: pl gets n poison counters (702.70 poisonous, 702.164 toxic, 702.90 infect)
  | ctr (tgt k n : Nat)          -- 122.1 (R17): put n counters of kind k (Perm.ctrs code SB.CK.*: level 711, keyword CK.kw b 122.1b) on tgt
  | unctr (tgt k n : Nat)        -- 122.1/122.1b (R18): remove up to n counters of kind k (Perm.ctrs) from tgt; a keyword counter kind keeps its keyword while one is left
  | loy (tgt n : Nat)           -- 122.1/701.71a (R26, GAPS 329): put n loyalty counters on tgt (Perm.loyalty; "empower")
  | heal (tgt n : Nat)          -- 701.69a (R24, GAPS 319): remove up to n marked damage from tgt ("is healed" = n large enough)
deriving Repr

/-- 614.7/614.7a (R24): an instruction with amount 0 is no event (120.8, 119.9, 122.1): there is
nothing for a replacement effect to replace -/
def nullP : Prim → Bool
  | .dmg _ n | .dmgPl _ n _ | .plus _ n | .minus _ n | .ctr _ _ n | .unctr _ _ n | .heal _ n | .loy _ n => n == 0
  | .life _ d => d == 0
  | .poison _ _ => false

/-- W1: the amount of an event (damage, counters, life change); poison: 0 -/
def Prim.amt : Prim → Nat
  | .dmg _ n | .dmgPl _ n _ | .plus _ n | .minus _ n | .ctr _ _ n | .unctr _ _ n | .heal _ n | .loy _ n => n
  | .life _ d => d.natAbs
  | .poison _ _ => 0

/-- 120.1a (R34): damage can be dealt only to a creature, planeswalker or battle (on the battlefield) -/
def dmgAt (g : Game) (i : Nat) : Bool := g.objs.any fun o => o.p.id == i && o.zone == .battlefield && (o.p.creatureOrBattle || o.p.pw)

/-- 701.19c: a prohibition applies to regeneration, while creating a
regeneration shield is still possible. Rows store the identity and end. -/
def noRegenerationTag : Nat := 123

def regenerationForbidden (g : Game) (target : Nat) : Bool :=
  (g.ext noRegenerationTag).any fun
    | [id, endAt] => id == (target : Int) && lsLive g endAt
    | _ => false

/-- Identities that actually regenerated, in execution order. -/
def regeneratedTag : Nat := 124

def regeneratedSince (before after : Game) (target : Nat) : Bool :=
  ((after.ext regeneratedTag).drop (before.ext regeneratedTag).length).contains [(target : Int)]

/-- W1 (701.19a): x has a regeneration shield made this turn (Game.cleanups = c) -/
def regAlive (c : Nat) (x : GO) : Bool := x.rgn.contains c

def regenerationShieldApplies (g : Game) (o : GO) : Bool :=
  regAlive g.cleanups o && !regenerationForbidden g o.p.id

end CR.Gm

namespace CR.ReplOne
open CR CR.Gm


/-- 614.1c/614.12/616.1b: what an entering object's replacement effects changed: enters tapped, with
`p1` +1/+1 counters (122.6), under the control of player `ctl - 1` (0 = unchanged) -/
structure EntM where
  tap : Bool := false
  p1 : Nat := 0
  ctl : Nat := 0
  cp : Nat := 0      -- R8 616.1c: enters as a copy of object cp - 1 (0 = not)
  back : Bool := false   -- R8 616.1d: enters with its back face up

/-- the one replacement-event type -/
inductive REv where
  | prim (src : Nat) (q : Prim)                 -- 120/615 damage, 614.16 counters, 119 life, poison (src: the source)
  | draw (pl : Nat)                             -- 121.1/614.11: one card drawn
  | drawBatch (pl n : Nat)                      -- 121.2a/616.1g: the count of a multiple-draw instruction
  | move (i : Nat) (fr to : Zone) (m : EntM)    -- 400.7/614.6/614.12: object i from zone fr to zone to
  | destroy (i : Nat)                           -- 701.8: destruction (701.19 regeneration, 122.1c shield)
  | create (pl n : Nat)                         -- 111.1/614.16: n tokens for pl
  | skip (pl step : Nat)                        -- 614.10: a step / phase / turn of pl
  | tap (i : Nat) (on : Bool)                   -- R8 701.26a: object i becomes tapped (on) / untapped
  | attach (a t : Nat) (pl : Bool)             -- R8 701.3a: a becomes attached to object t (pl: to player t)
  | lose (pl : Nat)                            -- R8 104.3: player pl loses the game
  | act (i k : Nat)                             -- a replacement's own result on object i: 0 regenerate (701.19a), 1 shield counter off (122.1c)
/-- THE ONE replacement step -/
def repl (pick : List (Rep REv) → REv → Nat) (rs : List (Rep REv)) (e : REv) : Option REv × List (Rep REv) :=
  replace pick rs e

end CR.ReplOne

namespace CR.ReplGame
open CR CR.Gm CR.ReplOne


def zc : Zone → Nat
  | .library => 0 | .hand => 1 | .battlefield => 2 | .graveyard => 3 | .stack => 4 | .exile => 5
  | .command => 6 | .outside => 7 | .phased => 8 | .ante => 9

def zd : Nat → Zone
  | 0 => .library | 1 => .hand | 2 => .battlefield | 3 => .graveyard | 4 => .stack | 5 => .exile
  | 6 => .command | 7 => .outside | 9 => .ante | _ => .phased

end CR.ReplGame
namespace CR.Gm
/-- R9 (item F, 614.1 / 601.2h / 118, HOLES R9): the COST RECORD (ext 93), written by the loop around the
payment of a cost only (GameValidAllP2.costIn / costOut, from the one replacement step on the game's rows):
rows [0, id] = tapping permanent id is replaced by nothing; [1, id, zone code] = the cost move of id
(sacrifice) goes to that zone instead; [2, id] = that move is replaced by nothing. The cost still counts as
paid (rulings: replaced cost events, HOLES R9). No row: as written. -/
def costTag : Nat := 93
def Game.costNoTap (g : Game) (t : Nat) : Bool := (g.ext 93).contains [0, (t : Int)]
def Game.costZWith (g : Game) (t : Nat) (z : Zone)
    (allowed : Zone → Prop) [DecidablePred allowed] : Option Zone :=
  if (g.ext 93).contains [2, (t : Int)] then none else
  match (g.ext 93).find? (fun r => r.take 2 == [1, (t : Int)]) with
  | some r => let dest := ReplGame.zd (r.getD 2 0).toNat
    if allowed dest then some dest else some z
  | none => some z

/-- Sacrifice keeps its graveyard or exile destination policy. -/
def Game.costZ (g : Game) (t : Nat) (z : Zone) : Option Zone :=
  g.costZWith t z (fun dest => dest = .graveyard ∨ dest = .exile)

/-- Activation source costs cannot move the card to the stack or outside the game. -/
def Game.sourceCostZ (g : Game) (t : Nat) (z : Zone) : Option Zone :=
  g.costZWith t z (fun dest => dest ≠ .stack ∧ dest ≠ .outside)

/-- No cost record leaves the payment as written. -/
theorem Game.costZ_nil (g : Game) (t : Nat) (z : Zone) (h : g.ext 93 = []) : g.costZ t z = some z := by
  simp [Game.costZ, Game.costZWith, h]

theorem Game.costZWith_allowed (g : Game) (t : Nat) (original dest : Zone)
    (allowed : Zone → Prop) [DecidablePred allowed]
    (h : g.costZWith t original allowed = some dest) (initial : allowed original) : allowed dest := by
  unfold Game.costZWith at h
  split at h
  · simp at h
  · split at h
    · dsimp only at h
      split at h
      · cases h; assumption
      · cases h; exact initial
    · cases h; exact initial

theorem Game.costZ_ge (g : Game) (t : Nat) (z0 z : Zone) (h : g.costZ t z0 = some z)
    (h0 : z0 = .graveyard ∨ z0 = .exile) : z = .graveyard ∨ z = .exile :=
  g.costZWith_allowed t z0 z _ h h0

theorem Game.sourceCostZ_allowed (g : Game) (t : Nat) (original dest : Zone)
    (h : g.sourceCostZ t original = some dest)
    (initial : original ≠ .stack ∧ original ≠ .outside) :
    dest ≠ .stack ∧ dest ≠ .outside :=
  g.costZWith_allowed t original dest _ h initial

end CR.Gm
namespace CR.ReplGame
open CR CR.Gm CR.ReplOne


/-- the extension-store tag of the replacement rows (ext-tags.md) -/
def rTag : Nat := 70

/-- one replacement / prevention effect in force (first-order data). pat (event kind): 0 damage to an
object, 1 damage to a player, 2 counters put on an object, 3 life gain, 4 life loss, 5 draw, 6 zone move,
7 destruction, 8 token creation, 9 skip, 10 any damage, 11 tap, 12 untap, 13 attach, 14 lose the game, 15 counters removed (R11), 16 a batch of draws, 17–18 chosen-source shields for damage to an object or player, 19 entry type prohibition,
20 prohibition on receiving poison counters;
a b c: filters (-1 any): object/player, source / from-zone, to-zone or chosen-source qualities; act: 0 nothing happens instead, 1 prevent up to x, 2 to zone x instead, 3 redirect to
object x (y = 0) / player x (y = 1), 4 amount * x + y, 5 regenerate, 7 enters tapped, 8 enters with x +1/+1
counters, 9 enters under player x's control, 12 enters as a copy of object x (616.1c), 13 enters back face up (616.1d), 10 "damage can't be prevented" marker (615.12, never a candidate), 11 "can't happen" (614.17; tier 1, 614.17c); fin: -1 lasting / Game.cleanups value ("this turn");
once: the row is used up by one event ("the next time") -/
structure RRow where
  src : Int
  self : Bool
  pat : Nat
  a : Int
  b : Int
  c : Int
  act : Nat
  x : Int
  y : Int
  fin : Int
  once : Bool
  controller : Option Nat := none

def parse : List Int → Option RRow
  | src :: sf :: pat :: a :: b :: c :: act :: x :: y :: fin :: once :: rest =>
    let row : RRow := ⟨src, sf != 0, pat.toNat, a, b, c, act.toNat, x, y, fin, once != 0, none⟩
    match rest with
    | [] => some row
    | [controller] => if 0 ≤ controller then some { row with controller := some controller.toNat } else none
    | _ => none
  | _ => none

/-- the source of a row is in force: no source object (a resolved effect's shield) or on the battlefield
(a static ability, 611.3a); its duration has not ended (514.2) -/
def alive (g : Game) (r : RRow) : Bool := (decide (r.src < 0) || lsOnBf g r.src.toNat) && lsLive g r.fin

def flt (f : Int) (v : Nat) : Bool := decide (f < 0) || decide (f = (v : Int))

/-- the event kind / filters of a row (614.7a: an instruction of amount 0 is no event) -/
def pmatch (r : RRow) : REv → Bool
  | .prim s q => !nullP q && match q with
      | .dmg t _ => (r.pat == 0 || r.pat == 10) && flt r.a t && flt r.b s
      | .dmgPl p _ _ => (r.pat == 1 || r.pat == 10) && flt r.a p && flt r.b s
      | .plus t _ | .ctr t _ _ | .loy t _ => r.pat == 2 && flt r.a t
      | .life p d => ((r.pat == 3 && decide (0 < d)) || (r.pat == 4 && decide (d < 0))) && flt r.a p
      | .unctr t _ _ => r.pat == 15 && flt r.a t   -- R11 (614.1a: any event): counters REMOVED from t
      | .poison p n => r.pat == 20 && r.act == 11 && n != 0 && flt r.a p
      | .minus _ _ | .heal _ _ => false
  | .draw p => r.pat == 5 && flt r.a p
  | .drawBatch p n => r.pat == 16 && flt r.a p && n != 0
  | .move i fr to _ => r.pat == 6 && flt r.a i && flt r.b (zc fr) && flt r.c (zc to)
  | .destroy i => r.pat == 7 && flt r.a i
  | .create p _ => r.pat == 8 && flt r.a p
  | .skip p st => r.pat == 9 && flt r.a p && flt r.b st
  | .tap i on => (if on then r.pat == 11 else r.pat == 12) && flt r.a i
  | .attach a t _ => r.pat == 13 && flt r.a a && flt r.b t
  | .lose p => r.pat == 14 && flt r.a p
  | .act _ _ => false

def _root_.CR.Gm.Prim.setAmt : Prim → Nat → Prim
  | .dmg t _, m => .dmg t m | .dmgPl p _ c, m => .dmgPl p m c | .plus t _, m => .plus t m
  | .minus t _, m => .minus t m | .life p d, m => .life p (if d < 0 then -(m : Int) else m)
  | .poison p n, _ => .poison p n | .ctr t k _, m => .ctr t k m | .unctr t k _, m => .unctr t k m
  | .loy t _, m => .loy t m | .heal t _, m => .heal t m

/-- A hand move redirected together with a public reveal of the moved card. -/
def revealRedirectAct : Nat := 15

/-- what the row does to the event (none: the event does not happen) -/
def rw (r : RRow) (e : REv) : Option REv :=
  match r.act, e with
    | 0, _ => none                                                     -- 614.17 / 615.1 / 614.10
    | 11, _ => none                                                    -- R7 614.17: the event can't happen (tier 1: 614.17c)
    | 1, .prim s q => if q.amt ≤ r.x.toNat then none else some (.prim s (q.setAmt (q.amt - r.x.toNat)))   -- 615.6/615.7
    | 2, .move i fr _ m => some (.move i fr (zd r.x.toNat) m)            -- 614.6
    | 2, .destroy i => some (.move i .battlefield (zd r.x.toNat) {})
    | 15, .move i .hand _ m => some (.move i .hand (zd r.x.toNat) m) -- 701.9c
    | 3, .prim s (.dmg _ n) => some (.prim s (if r.y = 1 then .dmgPl r.x.toNat n else .dmg r.x.toNat n))   -- 614.9
    | 3, .prim s (.dmgPl _ n cb) => some (.prim s (if r.y = 1 then .dmgPl r.x.toNat n cb else .dmg r.x.toNat n))
    | 4, .prim s q => let m := (q.amt * r.x + r.y).toNat; if m = 0 then none else some (.prim s (q.setAmt m))   -- 614.1a / 614.16
    | 4, .drawBatch p n =>
      let count := (n * r.x + r.y).toNat
      if count = 0 then none else some (.drawBatch p count)    -- 121.2a
    | 4, .create p n => let m := (n * r.x + r.y).toNat; if m = 0 then none else some (.create p m)   -- 614.16
    | 5, .destroy i => some (.act i 3)                                  -- 701.19b / 614.8
    | 7, .move i fr .battlefield m => some (.move i fr .battlefield { m with tap := true })   -- 614.1c / 614.12
    | 8, .move i fr .battlefield m => some (.move i fr .battlefield { m with p1 := m.p1 + r.x.toNat })   -- 614.1c / 122.6
    | 9, .move i fr .battlefield m => some (.move i fr .battlefield { m with ctl := r.x.toNat + 1 })   -- 616.1b / 110.2
    | 12, .move i fr .battlefield m => some (.move i fr .battlefield { m with cp := r.x.toNat + 1 })   -- R8 616.1c / 707.2: enters as a copy of x
    | 13, .move i fr .battlefield m => some (.move i fr .battlefield { m with back := true })   -- R8 616.1d: enters back face up
    | _, e => some e

/-- R11 (614.10b): a skip-then-act row (act 14) replaces the skip by its source's pending action (.act src 2,
read by ReplGame.skd / thenOf); every other row as `rw` -/
def rwT (r : RRow) (e : REv) : Option REv :=
  if r.act = 14 then (match e with | .skip _ _ => some (.act r.src.toNat 2) | e => some e) else rw r e

theorem rwT_eq (r : RRow) (h : r.act ≠ 14) : rwT r = rw r := by funext e; simp [rwT, h]

/-- 616.1a-e: the tier is the RULE's: a self-replacement (614.15) first, then control on entry (616.1b),
then every other one (616.1e). R7 (614.17c): a "can't" row (act 11) comes right after the
self-replacements, so only those can modify an event that can't happen -/
def tierOf (r : RRow) : Nat := if r.self then 0 else if r.act = 11 then 1 else if r.act = 9 then 2 else if r.act = 12 then 3 else if r.act = 13 then 4 else 5

/-- 615.1a: a prevention effect on a damage event (an amount shield act 1, or prevent-all act 0) -/
def isDmg : REv → Bool
  | .prim _ (.dmg _ _) | .prim _ (.dmgPl _ _ _) => true
  | _ => false

def prevK (r : RRow) (e : REv) : Bool := isDmg e && (r.act == 0 || r.act == 1)

/-- 615.12: a "damage can't be prevented" row (act 10) in force matches the event -/
def noPrev (g : Game) (e : REv) : Bool :=
  (g.ext rTag).any fun l => match parse l with
    | some r => r.act == 10 && alive g r && pmatch r e
    | none => false

private def redirectablePlayer (g : Game) (player : Nat) : Bool :=
  (g.pls[player]?).any (fun p => !p.lost)

private def redirectableRecipient (g : Game) : REv → Bool
  | .prim _ (.dmg target _) => dmgAt g target
  | .prim _ (.dmgPl player _ _) => redirectablePlayer g player
  | _ => false

/-- Redirection applies only while the original and new recipients
can receive damage. A player who left cannot be either recipient. -/
def redirOK (g : Game) (r : RRow) (event : REv) : Bool :=
  r.act != 3 || (redirectableRecipient g event &&
    (if r.y == 1 then redirectablePlayer g r.x.toNat else dmgAt g r.x.toNat))

theorem redirect_from_lost (g : Game) (r : RRow) (source player amount : Nat) (combat : Bool)
    (redirect : r.act = 3) (left : (g.pls[player]?).any (fun p => !p.lost) = false) :
    redirOK g r (.prim source (.dmgPl player amount combat)) = false := by
  simp [redirOK, redirect, redirectableRecipient, redirectablePlayer, left]

theorem redirect_to_lost (g : Game) (r : RRow) (event : REv)
    (redirect : r.act = 3) (player : r.y = 1)
    (left : (g.pls[r.x.toNat]?).any (fun p => !p.lost) = false) :
    redirOK g r event = false := by
  simp [redirOK, redirect, player, redirectablePlayer, left]

/-- 615.9: resolve a chosen damage source's type and color at the damage
event. If the source left, use the last characteristics it had. -/
def shieldSourceMask (g : Game) (source : Nat) : Option (Nat × Nat) :=
  match g.objs.find? (·.p.id == source) with
  | some o =>
    let live := UNow.uNow g.tbase g o source
    some (live.ty.ctype, live.col)
  | none => (g.lki.reverse.find? (·.id == source)).map fun p => (p.ctype, p.color)

/-- A rechecking shield uses pattern 17 (object) or 18 (player).
The source must be the chosen object. The quality encodes required type
bits above eight required color bits. -/
def chosenShieldSource (g : Game) (r : RRow) (source : Nat) : Bool :=
  decide (0 ≤ r.b) && r.b == (source : Int) && decide (0 ≤ r.c) &&
    (shieldSourceMask g source).any fun (types, colors) =>
      let wantTypes := r.c.toNat / 256
      let wantColors := r.c.toNat % 256
      (types &&& wantTypes) == wantTypes && (colors &&& wantColors) == wantColors

/-- Layer 1 supplies the copied name and any represented type profile.
When layer 1 leaves the type mask empty, use the copied name's type table. -/
def copiedEntryTypes (g : Game) (original : GO) : Nat :=
  let profile := l1k g original
  if profile.ctype == 0 then (g.tbase profile.name).ctype else profile.ctype

/-- The type mask for a proposed battlefield entry, including the
copiable profile selected by an entry replacement. An entry record already
on the game has the same precedence as in entCopy. -/
def proposedEntryTypes (g : Game) (object : Nat) (entry : EntM) : Option Nat :=
  (objById g object).map fun o =>
    let recorded := g.entCp o
    let copy := if recorded == 0 then entry.cp else recorded
    let normal := o.p.reborn.ctype
    if copy == 0 then normal
    else ((objById g (copy - 1)).map (copiedEntryTypes g)).getD normal

/-- Pattern 19 prohibits a battlefield entry with all of the type bits in
the quality mask. The selectors optionally name the object and its zone. -/
def entryTypeProhibited (g : Game) (r : RRow) (object : Nat) (origin : Zone) (entry : EntM) : Bool :=
  r.pat == 19 && r.act == 11 && flt r.a object && flt r.b (zc origin) &&
    decide (0 < r.c) && (proposedEntryTypes g object entry).any (fun types =>
      types &&& r.c.toNat == r.c.toNat)

theorem entry_copy_type_mask (g : Game) (object original : GO) (entry : EntM)
    (found : objById g object.p.id = some object) (noEarlierCopy : g.entCp object = 0)
    (copied : entry.cp = original.p.id + 1) (sourceFound : objById g original.p.id = some original) :
    proposedEntryTypes g object.p.id entry = some (copiedEntryTypes g original) := by
  simp [proposedEntryTypes, found, noEarlierCopy, copied, sourceFound]

/-- 810.9g–h: an explicit life-gain or life-loss prohibition for one
player also covers that player’s teammates when life is shared. -/
def pmatchG (g : Game) (r : RRow) (e : REv) : Bool :=
  match e with
  | .prim _ (.life p _) =>
    pmatch r e || (shared g && r.act == 11 && decide (0 ≤ r.a) &&
      decide (r.a.toNat < g.pls.length) && teamOf g r.a.toNat == teamOf g p &&
      pmatch { r with a := -1 } e)
  | .prim _ (.poison p _) =>
    pmatch r e || (sharedPoison g && decide (0 ≤ r.a) &&
      decide (r.a.toNat < g.pls.length) && teamOf g r.a.toNat == teamOf g p &&
      pmatch { r with a := -1 } e)
  | .prim source (.dmg _ _) =>
    pmatch r e || (r.pat == 17 && (r.act == 0 || r.act == 1) &&
      chosenShieldSource g r source && pmatch { r with pat := 0 } e)
  | .prim source (.dmgPl _ _ _) =>
    pmatch r e || (r.pat == 18 && (r.act == 0 || r.act == 1) &&
      chosenShieldSource g r source && pmatch { r with pat := 1 } e)
  | .move object origin .battlefield entry =>
    pmatch r e || entryTypeProhibited g r object origin entry
  | _ => pmatch r e

def damageObjectController (g : Game) (source : Nat) : Option Nat :=
  ((objById g source).map (ctlLive g)).or
    ((g.lki.reverse.find? (·.id == source)).map (·.ctrl))

private def preventionParticipantsInRange (g : Game) (r : RRow) (controller source : Nat)
    (recipientInRange : Bool) : Bool :=
  let specifiesSource := decide (0 ≤ r.b)
  let specifiesRecipient := decide (0 ≤ r.a)
  let sourceInRange := (damageObjectController g source).any (combatSeatInRange g controller)
  (if specifiesSource || !specifiesRecipient then sourceInRange else true) &&
    (if specifiesRecipient || !specifiesSource then recipientInRange else true)

private def preventionController (g : Game) (r : RRow) : Option Nat :=
  r.controller.or (if r.src < 0 then none else (objById g r.src.toNat).map (ctlLive g))

/-- 801.13b: the prevention controller must be in range of the
participants specified by the effect, or both if neither is specified. -/
def preventionInRange (g : Game) (r : RRow) (event : REv) : Bool :=
  if !prevK r event then true
  else
    (preventionController g r).all fun controller =>
      if (combatRange g controller).isNone then true
      else
        match event with
        | .prim source (.dmg target _) =>
          preventionParticipantsInRange g r controller source
            ((objById g target).any fun o => combatSeatInRange g controller (ctlLive g o))
        | .prim source (.dmgPl player _ _) =>
          preventionParticipantsInRange g r controller source (combatSeatInRange g controller player)
        | _ => true

@[simp] theorem preventionInRange_not_damage (g : Game) (r : RRow) (event : REv)
    (notDamage : isDmg event = false) : preventionInRange g r event = true := by
  simp [preventionInRange, prevK, notDamage]

/-- a row of the game's store as a replacement of the one step. act 10 rows ("can't be prevented") are
markers, never candidates; 615.12: while one matches a damage event, no prevention row applies to it -/
def rowRep (g : Game) (tag : Nat) (r : RRow) : Rep REv :=
  { tag := tag, tier := tierOf r,
    applies := fun e => alive g r && pmatchG g r e && r.act != 10 && !(prevK r e && noPrev g e) &&
      redirOK g r e && (match e with
        | .destroy id => r.act != 5 || !regenerationForbidden g id
        | _ => true) && preventionInRange g r e,
    rewrite := rwT r }

/-- the rows stored on the game (tag = 3 * position; rows read off objects take 3 * id + 1 / + 2: all distinct) -/
def stored (g : Game) : List (Rep REv) :=
  ((g.ext rTag).zipIdx.filterMap fun p => (parse p.1).map (rowRep g (3 * p.2)))


/-- 701.19a / 122.1c: the rules' own destruction replacements as rows: a regeneration shield made this turn,
a shield counter -/
def regRow (g : Game) (o : GO) : Rep REv :=
  { tag := 3 * o.p.id + 1, tier := 5,
    applies := fun e => match e with | .destroy i => i == o.p.id && onBf o && regenerationShieldApplies g o | _ => false,
    rewrite := fun e => match e with | .destroy i => some (.act i 0) | e => some e }

def shRow (o : GO) : Rep REv :=
  { tag := 3 * o.p.id + 2, tier := 5,
    applies := fun e => match e with | .destroy i => i == o.p.id && onBf o && o.p.ctrs.contains SB.CK.shield | _ => false,
    rewrite := fun e => match e with | .destroy i => some (.act i 1) | e => some e }

def derived (g : Game) : List (Rep REv) := g.objs.map (regRow g) ++ g.objs.map shRow

/-- THE replacement list of the game -/
def rows (g : Game) : List (Rep REv) := stored g ++ derived g

/-! ## the chooser (616.1) and the write-back -/

/-- the affected player (616.1): the player, or the controller of the affected object -/
def who (g : Game) : REv → Nat
  | .prim _ q => match q with
      | .dmgPl p _ _ | .life p _ | .poison p _ => p
      | .dmg t _ | .plus t _ | .minus t _ | .ctr t _ _ | .unctr t _ _ | .loy t _ | .heal t _ =>
          ((g.objs.find? (·.p.id == t)).map (·.p.ctrl)).getD 0
  | .draw p | .drawBatch p _ | .create p _ | .skip p _ | .lose p => p
  | .tap i _ | .attach i _ _ => ((g.objs.find? (·.p.id == i)).map (·.p.ctrl)).getD 0
  | .move i _ _ _ | .destroy i | .act i _ => ((g.objs.find? (·.p.id == i)).map (·.p.ctrl)).getD 0

/-- choice key of a replacement choice: one per moment of the game (the event log's length) -/
def rKey : Nat := 2 ^ 41

/-- A multiple-draw replacement uses a separate choice from the first
individual draw, even when the instruction itself produces no event. -/
def drawBatchKey : Nat := 2 ^ 43

def pickG (g : Game) (_ : List (Rep REv)) (e : REv) : Nat :=
  let key := match e with | .drawBatch _ _ => drawBatchKey | _ => rKey
  g.picks (who g e, key + g.evs.length)

def _root_.CR.ReplOne.REv.amt : REv → Nat
  | .prim _ q => q.amt | .create _ n | .drawBatch _ n => n | _ => 1

/-- the 616.1 loop's trace on event e: (tag, amount before, amount after; 0 = replaced by nothing) -/
def traceF (pick : List (Rep REv) → REv → Nat) : Nat → List (Rep REv) → REv → List (Nat × Nat × Nat)
  | 0, _, _ => []
  | n + 1, rs, e =>
    match cands rs e with
    | [] => []
    | c :: cs =>
      let r := (c :: cs).getD (pick (c :: cs) e) c
      match r.rewrite e with
      | none => [(r.tag, e.amt, 0)]
      | some e' => (r.tag, e.amt, e'.amt) :: traceF pick n (rs.filter (·.tag != r.tag)) e'

/-- one stored row after the event: a used one-shot row goes; an amount shield (act 1) shrinks by what it
prevented and goes at 0 (615.7) -/
def wbRow (tr : List (Nat × Nat × Nat)) (p : List Int × Nat) : Option (List Int) :=
  match tr.find? (·.1 == 3 * p.2), parse p.1 with
  | some (_, bef, aft), some r =>
      if r.act = 1 then
        let left := r.x - ((bef - aft : Nat) : Int)
        if left ≤ 0 then none
        else some ([r.src, if r.self then 1 else 0, r.pat, r.a, r.b, r.c, r.act,
          left, r.y, r.fin, if r.once then 1 else 0] ++ r.controller.toList.map Int.ofNat)
      else if r.once then none else some p.1
  | _, _ => some p.1

def wbG (tr : List (Nat × Nat × Nat)) (g : Game) : Game :=
  if tr.isEmpty then g else { g with ext := fun s => if s = rTag then (g.ext rTag).zipIdx.filterMap (wbRow tr) else g.ext s }

/-- 718.1: a card back belongs to the physical card, independently of
the current object's copiable characteristics. Rows name original IDs. -/
def astrotoriumBackTag : Nat := 221

private def earlierCardId (events : List Event) (card : Nat) : Option Nat :=
  events.findSome? fun
    | .zone old new _ _ => if new == card && old < new then some old else none
    | _ => none

private def originalCardId (events : List Event) : Nat → Nat → Nat
  | 0, current => current
  | remaining + 1, current =>
    match earlierCardId events current with
    | none => current
    | some old => originalCardId events remaining old

def hasAstrotoriumBack (g : Game) (o : GO) : Bool :=
  !o.token && !o.copy && !o.emblem && !(g.ext astrotoriumBackTag).isEmpty &&
    let events := g.evs ++ g.sevs
    (g.ext astrotoriumBackTag).contains [Int.ofNat (originalCardId events events.length o.p.id)]

private def junkyardDestination : Zone → Bool
  | .battlefield | .exile | .command => false
  | _ => true

def attractionRule (g : Game) : REv → Option (Rep REv)
  | .move card _ _ _ =>
    if (objById g card).any (hasAstrotoriumBack g) then
      some
        { tag := ((rows g).map (·.tag)).foldl max 0 + 1, tier := 5
          applies := fun event => match event with
            | .move id _ to _ => id == card && junkyardDestination to
            | _ => false
          rewrite := fun event => match event with
            | .move id origin _ mods => some (.move id origin .command mods)
            | _ => some event }
    else none
  | _ => none

/-- 718.6: only the Attraction rule can re-enter the candidate list.
Its own rewrite makes it inapplicable until an ordinary row redirects
the card again. All ordinary rows are still used at most once. -/
private def replaceWithAttraction (pick : List (Rep REv) → REv → Nat) (intrinsic : Rep REv) :
    Nat → List (Rep REv) → REv → Option REv × List (Nat × Nat × Nat)
  | 0, _, event => (some event, [])
  | remaining + 1, ordinary, event =>
    match cands (ordinary ++ [intrinsic]) event with
    | [] => (some event, [])
    | first :: rest =>
      let selected := (first :: rest).getD (pick (first :: rest) event) first
      match selected.rewrite event with
      | none => (none, [(selected.tag, event.amt, 0)])
      | some next =>
        let pending := ordinary.filter (·.tag != selected.tag)
        let outcome := replaceWithAttraction pick intrinsic remaining pending next
        (outcome.1, (selected.tag, event.amt, next.amt) :: outcome.2)

private def attractionReplacement (g : Game) (event : REv) (rule : Rep REv) :
    Option REv × List (Nat × Nat × Nat) :=
  let ordinary := rows g
  replaceWithAttraction (pickG g) rule (2 * ordinary.length + 1) ordinary event

/-- the trace of the one step on the game's rows -/
def traceG (g : Game) (e : REv) : List (Nat × Nat × Nat) :=
  match attractionRule g e with
  | none => traceF (pickG g) (rows g).length (rows g) e
  | some rule => (attractionReplacement g e rule).2

/-- Replacement effects use the affected player's ordinary choice,
including the rules-defined recurring Attraction replacement. -/
def replG (g : Game) (e : REv) : Option REv :=
  match attractionRule g e with
  | none => (repl (pickG g) (rows g) e).1
  | some rule => (attractionReplacement g e rule).1

/-- 718.6a: the junkyard is a face-up pile of cards in command, indexed
by owner and the new object identity produced by the move. -/
def attractionJunkyardTag : Nat := 222

theorem astrotorium_move_to_graveyard (g : Game) (card : GO) (origin : Zone)
    (found : objById g card.p.id = some card) (marked : hasAstrotoriumBack g card = true) :
    let event := REv.move card.p.id origin .graveyard {}
    ∃ rule, attractionRule g event = some rule ∧ rule.applies event = true ∧
      rule.rewrite event = some (.move card.p.id origin .command {}) := by
  dsimp only
  simp only [attractionRule, found, Option.any_some, marked, ite_true, Option.some.injEq]
  exact ⟨_, rfl, by simp <;> rfl, rfl⟩

private def toZone : REv → Option Zone
  | .move _ _ destination _ => some destination
  | _ => none

def attractionJunkyardMove (g : Game) (event : REv) : Option Nat := do
  let intrinsic ← attractionRule g event
  let ordinary := rows g
  let (result, attributed) ← (traceG g event).foldl (fun state (tag, _, _) => do
    let (previous, attributed) ← state
    let selected ← if tag == intrinsic.tag then some intrinsic else ordinary.find? (·.tag == tag)
    let next ← selected.rewrite previous
    return (next, tag == intrinsic.tag || (attributed && toZone previous == toZone next)))
    (some (event, false))
  if attributed then
    match result with
    | .move card _ .command _ => some card
    | _ => none
  else none

theorem replG_ordinary (g : Game) (e : REv) (ordinary : attractionRule g e = none) :
    replG g e = (repl (pickG g) (rows g) e).1 := by
  simp [replG, ordinary]

theorem traceG_ordinary (g : Game) (e : REv) (ordinary : attractionRule g e = none) :
    traceG g e = traceF (pickG g) (rows g).length (rows g) e := by
  simp [traceG, ordinary]

theorem attractionRule_tier (g : Game) (event : REv) (rule : Rep REv)
    (found : attractionRule g event = some rule) : rule.tier = 5 := by
  cases event <;> simp only [attractionRule, reduceCtorEq] at found
  split at found
  · cases found
    rfl
  · contradiction

theorem attractionReplacement_cancel (g : Game) (event : REv) (intrinsic : Rep REv)
    (found : attractionRule g event = some intrinsic)
    (available : ∃ row ∈ rows g ++ [intrinsic], row.applies event = true)
    (cancel : ∀ row ∈ cands (rows g ++ [intrinsic]) event, row.rewrite event = none) :
    replG g event = none := by
  obtain ⟨row, member, applies⟩ := available
  cases candidates : cands (rows g ++ [intrinsic]) event with
  | nil => exact False.elim (cands_nonempty _ _ row member applies candidates)
  | cons first rest =>
    have picked : (first :: rest).getD (pickG g (first :: rest) event) first ∈
        cands (rows g ++ [intrinsic]) event := by
      rw [candidates]
      exact getD_mem _ _ _ List.mem_cons_self
    simp only [replG, found, attractionReplacement, replaceWithAttraction, candidates, cancel _ picked]

theorem attractionCancellation_trace (g : Game) (event : REv) (intrinsic : Rep REv)
    (found : attractionRule g event = some intrinsic) (cancelled : replG g event = none) :
    (traceG g event).isEmpty = false := by
  simp only [replG, found] at cancelled
  simp only [traceG, found]
  unfold attractionReplacement at cancelled ⊢
  simp only [show 2 * (rows g).length + 1 = Nat.succ (2 * (rows g).length) from rfl,
    replaceWithAttraction] at cancelled ⊢
  split at cancelled
  · contradiction
  · split <;> rfl

theorem attractionEmpty_trace (g : Game) (event : REv) (intrinsic : Rep REv)
    (found : attractionRule g event = some intrinsic) (empty : traceG g event = []) :
    replG g event = some event := by
  simp only [traceG, found] at empty
  simp only [replG, found]
  unfold attractionReplacement at empty ⊢
  simp only [show 2 * (rows g).length + 1 = Nat.succ (2 * (rows g).length) from rfl,
    replaceWithAttraction] at empty ⊢
  split at empty
  · rfl
  · split at empty <;> contradiction

def attractionInactive (g : Game) (event : REv) : Bool :=
  (attractionRule g event).all fun rule => !rule.applies event

theorem attractionInactive_destination (g : Game) (id : Nat) (origin to : Zone) (mods : EntM)
    (allowed : to = .battlefield ∨ to = .exile ∨ to = .command) :
    attractionInactive g (.move id origin to mods) = true := by
  rcases allowed with rfl | rfl | rfl <;>
    simp [attractionInactive, attractionRule] <;> split <;> simp [junkyardDestination]

theorem idleReplacements (g : Game) (event : REv)
    (ordinary : ∀ row ∈ rows g, row.applies event = false)
    (intrinsic : attractionInactive g event = true) :
    replG g event = some event ∧ traceG g event = [] := by
  cases found : attractionRule g event with
  | none =>
    rw [replG_ordinary _ _ found, traceG_ordinary _ _ found]
    refine ⟨CR.replace_none_apply _ _ _ ordinary, ?_⟩
    have filtered : (rows g).filter (·.applies event) = [] := List.filter_eq_nil_iff.mpr (by simpa using ordinary)
    have inactive : cands (rows g) event = [] := by simp [cands, filtered]
    cases (rows g).length <;> simp [traceF, inactive]
  | some rule =>
    have ruleIdle : rule.applies event = false := by
      simp [attractionInactive, found] at intrinsic
      exact intrinsic
    have filtered : ((rows g) ++ [rule]).filter (·.applies event) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro row present
      rcases List.mem_append.mp present with inside | onlyRule
      · simpa using ordinary row inside
      · have eq : row = rule := by simpa using onlyRule
        simp [eq, ruleIdle]
    have inactive : cands (rows g ++ [rule]) event = [] := by simp [cands, filtered]
    simp [replG, traceG, found, attractionReplacement, replaceWithAttraction, inactive]

#guard
  let attraction : GO := { zone := .battlefield, p :=
    { id := 2, name := 20, ctrl := 0, tough := 1, damage := 0, dt := false, legend := false } }
  let board (isCopy : Bool) : Game :=
    { objs := [{ attraction with copy := isCopy }], pls := [], fresh := 3
      evs := [.zone 1 2 .command .battlefield]
      ext := fun tag => if tag == astrotoriumBackTag then [[1]]
        else if tag == rTag then [[-1, 0, 6, 2, zc .battlefield, zc .command, 2, zc .hand, 0, -1, 0]]
        else [] }
  let move := REv.move 2 .battlefield .graveyard {}
  let trace := (traceG (board false) move).map (·.1)
  let repeated := match trace with | [first, 0, last] => first == last && first != 0 | _ => false
  let final := match replG (board false) move with
    | some (.move 2 .battlefield .command _) => true
    | _ => false
  let copied := match replG (board true) move with
    | some (.move 2 .battlefield .graveyard _) => true
    | _ => false
  repeated && final && copied

/-- A live damage source is read through the control layer. Archived
sources can still use their recorded controller once the object is gone. -/
theorem damageObjectController_live (g : Game) (id : Nat) (o : GO)
    (found : objById g id = some o) : damageObjectController g id = some (ctlLive g o) := by
  simp [damageObjectController, found]

#guard
  let alive : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let card (id controller : Nat) : GO :=
    { zone := .battlefield, owner := controller, p :=
      { id, ctrl := controller, name := id, tough := 2, damage := 0, dt := false, legend := false } }
  let board := withCombatRanges { objs := [card 10 0, card 11 1, card 12 2], pls := List.replicate 4 alive, fresh := 13 }
    (fun _ => some 1)
  let configured (row : List Int) (control : List (List Int)) :=
    { board with ext := fun key => if key == rTag then [row]
        else if key == lsTag then control else board.ext key }
  let gain (id player : Int) : List (List Int) := [[id, 2, 0, player, 20, -1, 0, id, -1]]
  let shieldSource : List Int := [10, 0, 1, -1, 12, 0, 0, 0, 0, -1, 0]
  let shieldTarget : List Int := [10, 0, 0, 12, -1, 0, 0, 0, 0, -1, 0]
  let playerDamage : REv := .prim 12 (.dmgPl 0 2 false)
  let objectDamage : REv := .prim 10 (.dmg 12 2)
  (replG (configured shieldSource []) playerDamage).isSome &&
    (replG (configured shieldSource (gain 12 1)) playerDamage).isNone &&
    (replG (configured shieldSource (gain 10 2)) playerDamage).isNone &&
    (replG (configured shieldTarget []) objectDamage).isSome &&
    (replG (configured shieldTarget (gain 12 1)) objectDamage).isNone

/-- The disposition of an event proposed as part of a cost. -/
inductive CostEvent where
  | happens (event : REv)
  | replaced
  | prohibited

/-- 118.11 and 614.17b distinguish an ordinary replacement that cancels an
event from a prohibition. The final trace entry identifies the cancelling row. -/
def costEvent (g : Game) (e : REv) : CostEvent :=
  match replG g e with
  | some out => .happens out
  | none =>
    match (traceG g e).getLast? with
    | none => .replaced
    | some (tag, _, _) =>
      if tag % 3 = 0 && ((g.ext rTag)[tag / 3]?.bind parse).any (·.act == 11)
      then .prohibited
      else .replaced

/-- A prohibition makes the proposed payment unavailable. -/
def costProhibited (g : Game) (e : REv) : Bool :=
  match costEvent g e with
  | .prohibited => true
  | _ => false

def markJunkyardArrival (old start : Nat) (g : Game) : Game :=
  match (g.evs.drop start).findSome? (fun
      | Event.zone id next _ .command => if id == old then some next else none
      | _ => none) with
  | none => g
  | some next =>
    match objById g next with
    | none => g
    | some card =>
      if card.zone != .command then g else
        { g with ext := fun tag => if tag == attractionJunkyardTag then
            g.ext tag ++ [[Int.ofNat card.owner, Int.ofNat next]] else g.ext tag }

theorem markJunkyardArrival_extOnly (old start : Nat) (g : Game) :
    ∃ ext, markJunkyardArrival old start g = { g with ext } ∧
      ∀ tag ≠ attractionJunkyardTag, ext tag = g.ext tag := by
  unfold markJunkyardArrival
  split
  · exact ⟨g.ext, rfl, fun _ _ => rfl⟩
  · split
    · exact ⟨g.ext, rfl, fun _ _ => rfl⟩
    · split
      · exact ⟨g.ext, rfl, fun _ _ => rfl⟩
      · exact ⟨_, rfl, fun tag other => by simp [other]⟩

end CR.ReplGame

namespace CR.Gm
open CR.SB

/-- W1b: zone codes (SB.G.partDest carries a zone as a number) -/
def zcode : Zone → Nat
  | .library => 0 | .hand => 1 | .battlefield => 2 | .graveyard => 3 | .stack => 4 | .exile => 5 | .command => 6
  | .outside => 7 | .phased => 8 | .ante => 9

def zdec : Nat → Zone
  | 0 => .library | 1 => .hand | 2 => .battlefield | 3 => .graveyard | 4 => .stack | 5 => .exile | 6 => .command
  | 7 => .outside | 9 => .ante | _ => .phased

@[simp] theorem zdec_zcode (z : Zone) : zdec (zcode z) = z := by cases z <;> rfl

/-- W1b (713.8/731.3): where permanent i went when it left the battlefield: the zone of the first zone
event (moves by effects in evs, SBA moves in sevs) that took object i off the battlefield -/
def partDestOf (g : Game) (i : Nat) : Option Nat :=
  ((g.evs ++ g.sevs).find? (fun e => match e with | .zone a _ z1 _ => a == i && z1 == .battlefield | _ => false)).bind
    (fun e => match e with | .zone _ _ _ z2 => some (zcode z2) | _ => none)

def interchangeableNameTag : Nat := 135

/-- Each [name, representative] row maps one printed name to the
shared nonzero code for its interchangeable names. -/
def nameClass (g : Game) (name : Nat) : Nat :=
  ((g.ext interchangeableNameTag).findSome? fun row =>
    match row with
    | [member, representative] =>
      if member == (name : Int) && representative > 0 then some representative.toNat else none
    | _ => none).getD name

def namesMatch (g : Game) (left right : Nat) : Bool := SB.sameNmVia (nameClass g) left right

theorem namesMatch_equivalent (g : Game) (a b : Nat) (an : a ≠ 0) (bn : b ≠ 0)
    (equal : nameClass g a = nameClass g b) : namesMatch g a b = true := by
  simp [namesMatch, SB.sameNmVia, an, bn, equal]

/-- R7: the SBA view without the rows (sbaE reads it; bfView adds the rows' decisions) -/
def bfView0 (g : Game) : G := { pls := plView g, bf := (g.objs.filter onBf).map (·.p), keep := g.keep, nameClass := nameClass g, shield := shieldAtt g, shieldPl := shieldPlAtt g, turn := g.cleanups, atkB := allAttackedBattleIds g, partDest := partDestOf g, team := teamOf g, worldInRange := battlefieldPermanentInRange g, pendingCastCopies := g.fcast.map (·.2.1) }   -- W1b

def preparedDesignation : SB.Desig := .other 7233

def GO.prepareSource (o : GO) : Option Nat := do
  if o.token || !o.copy || o.zone != .exile then none else
    let (source, original) ← o.preparedLink
    if o.p.id == original then some source else none

/-- 704.5d / 704.5e -/
def ceases (o : GO) : Bool :=
  (o.token && o.zone != .battlefield && o.zone != .phased) || (o.copy && o.zone != .stack && o.zone != .battlefield && o.zone != .phased)   -- 702.26d (R32): phased-out tokens and copies continue to exist

/-- 723.3c: an exiled prepare copy survives while its linked permanent
remains on the battlefield with the prepared designation. A card copy
offered within a resolution also survives while its cast permission is pending. -/
def ceasesOn (V : G) (o : GO) : Bool :=
  ceases o && !(o.prepareSource.any (fun source =>
    V.bf.any (fun p => p.id == source && p.des.contains preparedDesignation)) ||
    (o.copy && !o.token && V.pendingCastCopies.contains o.p.id))

@[simp] theorem ceasesOn_token (V : G) (o : GO) (token : o.token = true) : ceasesOn V o = ceases o := by
  simp [ceasesOn, GO.prepareSource, token]

theorem ceasesOn_unlinked (V : G) (o : GO) (unlinked : o.prepareSource = none)
    (closed : V.pendingCastCopies.contains o.p.id = false) :
    ceasesOn V o = ceases o := by
  have missing : o.p.id ∉ V.pendingCastCopies := by simpa using closed
  simp [ceasesOn, unlinked, missing]

theorem ceasesOn_pending_copy (V : G) (o : GO) (copy : o.copy = true) (card : o.token = false)
    (pending : V.pendingCastCopies.contains o.p.id = true) : ceasesOn V o = false := by
  have listed : o.p.id ∈ V.pendingCastCopies := by simpa using pending
  simp [ceasesOn, copy, card, listed]

/-- a death can be replaced to exile, hand or library; anything else stays the graveyard -/
def deathZ : Zone → Zone
  | .exile => .exile
  | .hand => .hand
  | .library => .library
  | _ => .graveyard

/-- 400.3 + 110.2: outside the battlefield and the stack an object is in its owner's zone and
its controller is its owner; only a battlefield/stack -> battlefield/stack move (a spell resolving)
keeps the current controller; a card entering from any other zone comes in under its owner -/
def zctl (o : GO) (z : Zone) : Nat :=
  if (z == .battlefield || z == .stack) && (o.zone == .battlefield || o.zone == .stack) then o.p.ctrl else o.owner

/-- W1c (616.1b, 110.2): the controller a resolving permanent spell enters under, as written (zctl). R8: the
card-data control-changing entry hook (Game.entC) is DELETED: "enters under player x's control" is a row of the
one list (act 9, tier 2 = 616.1b), applied by the spell's move through the one step (ReplStack, ctlRow) -/
def entCtl (_g : Game) (o : GO) (z : Zone) : Nat := zctl o z

theorem entCtl_none (g : Game) (o : GO) (z : Zone) : entCtl g o z = zctl o z := rfl

theorem entCtl_nbf (g : Game) (o : GO) (z : Zone) (_h : z ≠ .battlefield) : entCtl g o z = zctl o z := rfl

theorem entCtl_cases (g : Game) (o : GO) (z : Zone) : entCtl g o z = zctl o z ∨ ∃ x ∈ g.objs, entCtl g o z = x.p.ctrl :=
  Or.inl rfl

/-- 400.3 + 108.3: whose zone an object is in. On the battlefield and the stack: its controller;
anywhere else (hand, library, graveyard, exile, command): its owner -/
def holderOf (o : GO) : Nat := if o.zone == .battlefield || o.zone == .stack then o.p.ctrl else o.owner

def anteTag : Nat := 196

def anteEnabled (g : Game) : Bool := (g.ext anteTag).contains [1]

def enableAnte (g : Game) : Game :=
  { g with ext := fun tag => if tag = anteTag then [[1]] else g.ext tag }


@[simp] theorem zctl_stack_bf (o : GO) (h : o.zone = .stack) : zctl o .battlefield = o.p.ctrl := by simp [zctl, h]
@[simp] theorem zctl_gy (o : GO) : zctl o .graveyard = o.owner := rfl
@[simp] theorem zctl_exile (o : GO) : zctl o .exile = o.owner := rfl
@[simp] theorem zctl_hand (o : GO) : zctl o .hand = o.owner := rfl
@[simp] theorem zctl_library (o : GO) : zctl o .library = o.owner := rfl

@[simp] theorem deathZ_ne_bf (z : Zone) : (deathZ z == .battlefield) = false := by cases z <;> rfl
@[simp] theorem deathZ_ne_bf' (z : Zone) : (deathZ z = .battlefield) = False := by cases z <;> simp [deathZ]
@[simp] theorem deathZ_ne_stack (z : Zone) : (deathZ z = .stack) = False := by cases z <;> simp [deathZ]
@[simp] theorem deathZ_ne_stack' (z : Zone) : (deathZ z == .stack) = false := by cases z <;> rfl

/-- 122.1h: where an SBA death goes as written: the graveyard, or exile with a finality counter. R8: the old
per-object death destination (GO.dz) is DELETED; "if it would die, put it into Z instead" is a row of the one
list (act 2 on the SBA move event, Gm.sbaZ) -/
def dieZ (o : GO) : Zone :=
  if o.p.ctrs.contains SB.CK.finality then .exile else .graveyard

@[simp] theorem dieZ_ne_bf (o : GO) : (dieZ o == .battlefield) = false := by unfold dieZ; split <;> simp
@[simp] theorem dieZ_ne_bf' (o : GO) : (dieZ o = .battlefield) = False := by unfold dieZ; split <;> simp
@[simp] theorem dieZ_ne_stack (o : GO) : (dieZ o = .stack) = False := by unfold dieZ; split <;> simp
@[simp] theorem dieZ_ne_stack' (o : GO) : (dieZ o == .stack) = false := by unfold dieZ; split <;> simp

/-- R7 (704.5g/h): o would be destroyed by the SBA only because of its damage (marked damage or
deathtouch: without them it would not die) -/
def dmgOnly (V : G) (o : GO) : Bool := !dies V { o.p with damage := 0, dt := false }

/-- R7 (614-616 on 704.3): the SBA event of a permanent the round removes: destruction (704.5g/h, lethal
damage or deathtouch: 701.8) or being put into its death zone (every other 704.5 death: 704.5f, i, j, ...) -/
def sbaE (g : Game) (o : GO) : ReplOne.REv :=
  if dmgOnly (bfView0 g) o then .destroy o.p.id else .move o.p.id .battlefield (dieZ o) {}

/-- R7: what the one step makes of an SBA event, as a code (SB.G.dout): 0 as written, 1 regenerated by
the object's own shield (701.19a, the derived row 3 * id + 1), 2 regenerated by a stored row, 3 a shield
counter removed instead (122.1c), 10 + zone code: put into that zone instead (614.6) -/
def outCode (g : Game) (e : ReplOne.REv) : Nat :=
  match ReplGame.replG g e with
  | some (.act i 0) => if (ReplGame.traceG g e).any (·.1 == 3 * i + 1) then 1 else 2
  | some (.act _ 1) => 3
  | some (.act _ 3) => 2
  | some (.move _ _ z _) => 10 + ReplGame.zc z
  | _ => 0

/-- R7: the SBA view of the game; the game's replacement rows decide (through the ONE step `replG`)
which destructions happen (nodest: replaced by nothing, 614.17) and what each SBA event becomes (dout) -/
def doutOf (g : Game) (i : Nat) : Nat :=
  match g.objs.find? (fun o => o.p.id == i && onBf o) with
  | some o => outCode g (sbaE g o)
  | none => 0

def bfViewB (g : Game) : G := { pls := plView g, bf := (g.objs.filter onBf).map (·.p), keep := g.keep, nameClass := nameClass g, shield := shieldAtt g, shieldPl := shieldPlAtt g, turn := g.cleanups, atkB := allAttackedBattleIds g, partDest := partDestOf g, team := teamOf g, worldInRange := battlefieldPermanentInRange g, pendingCastCopies := g.fcast.map (·.2.1), nodest := fun i => (ReplGame.replG g (.destroy i)).isNone, dout := doutOf g }

/-- R7 (614.6 on 704): the zone an SBA death goes to: a row's destination if it is a zone a card can be
put into from the battlefield by a death (graveyard, exile, hand, library, command), else the death zone
(OWN CALL: a row result "battlefield / stack / outside" leaves the death as written, as ReplStack does) -/
def sbaZ (o : GO) (c : Nat) : Zone :=
  if 10 ≤ c then
    match ReplGame.zd (c - 10) with
    | .graveyard => .graveyard | .exile => .exile | .hand => .hand | .library => .library | .command => .command
    | _ => dieZ o
  else dieZ o

@[simp] theorem sbaZ_ne_bf' (o : GO) (c : Nat) : (sbaZ o c = .battlefield) = False := by
  unfold sbaZ; split
  · split <;> simp
  · simp

@[simp] theorem sbaZ_zero (o : GO) : sbaZ o 0 = dieZ o := by simp [sbaZ]

/-- R11 (713.8 / 731.3 in the SAME event): the zone code a permanent o on the battlefield goes to in this SBA
round (as `act` decides: not when regenerated or its shield counter is removed instead) -/
def dyingCode (V : G) (o : GO) : Option Nat :=
  if dies V o.p then
    if (V.dout o.p.id == 1 || V.dout o.p.id == 2) && dmgOnly V o then none
    else if V.dout o.p.id == 3 && dmgOnly V o && o.p.ctrs.contains SB.CK.shield then none
    else some (zcode (sbaZ o (V.dout o.p.id)))
  else none

/-- where the permanent with id i went, or goes in this SBA round -/
def partDestNow (g : Game) (i : Nat) : Option Nat :=
  (partDestOf g i).or ((g.objs.find? (fun o => o.p.id == i && onBf o)).bind (dyingCode (bfViewB g)))

/-- the SBA view: a component goes where its permanent went or goes in this very round: one permanent leaves
the battlefield and its cards are put into that zone together (713.8, 731.3) -/
def bfView (g : Game) : G := { bfViewB g with partDest := partDestNow g }


theorem shieldAtt_retire (g : Game) : shieldAtt (retireBattleAttacks g) = shieldAtt g := by
  funext host attachment
  unfold shieldAtt
  rw [show objById (retireBattleAttacks g) host = objById g host from rfl,
      show objById (retireBattleAttacks g) attachment = objById g attachment from rfl]
  cases objById g host <;> cases objById g attachment <;> try rfl
  rename_i target source
  unfold attachmentHostInRange
  rw [battlefieldPermanentInRange_retire]
  rfl

theorem bfView0_retire (g : Game) : bfView0 (retireBattleAttacks g) = bfView0 g := by
  unfold bfView0
  rw [shieldAtt_retire, battlefieldPermanentInRange_retire, allAttackedBattleIds_retire, show plView (retireBattleAttacks g) = plView g from plView_congr4 rfl rfl rfl rfl]
  rfl

theorem bfViewB_retire (g : Game) : bfViewB (retireBattleAttacks g) = bfViewB g := by
  unfold bfViewB
  rw [shieldAtt_retire, battlefieldPermanentInRange_retire, allAttackedBattleIds_retire, show plView (retireBattleAttacks g) = plView g from plView_congr4 rfl rfl rfl rfl]
  congr 1
  funext i
  unfold doutOf
  change (match g.objs.find? _ with
    | some o => outCode (retireBattleAttacks g) (sbaE (retireBattleAttacks g) o)
    | none => 0) = _
  simp only [sbaE, bfView0_retire]
  rfl

theorem bfView_retire (g : Game) : bfView (retireBattleAttacks g) = bfView g := by
  have hpart : partDestNow (retireBattleAttacks g) = partDestNow g := by
    funext i
    unfold partDestNow
    rw [bfViewB_retire]
    rfl
  unfold bfView
  rw [bfViewB_retire, hpart]

/-- W1b: the zone a component o (in the component zone .phased) goes to: the zone its permanent went to
(never the battlefield, the stack or outside the game) -/
def pdest (V : G) (o : GO) : Option Zone :=
  if o.zone = .phased then
    match o.partOf.bind V.partDest with
    | some c => if zdec c = .battlefield ∨ zdec c = .stack ∨ zdec c = .outside then none else some (zdec c)
    | none => none
  else none

/-- W1b (713.8/731.3): o is a component of a melded/merged permanent that has left the battlefield -/
def partGo (V : G) (o : GO) : Bool := !onBf o && (pdest V o).isSome

/-- A regeneration from a static ability changes damage and orientation
while leaving the permanent's one-use regeneration shields in place. -/
@[simp] def regenStatic (o : GO) : GO :=
  { o with p := { o.p with damage := 0, dt := false, tapped := true } }

/-- per-object SBA result: `none` = ceases to exist. R7: a dying permanent's SBA event (sbaE) went through
the one step (SB.G.dout): regenerated (701.19a: damage and deathtouch mark removed, tapped; by its own
shield: that shield used), a shield counter removed instead (122.1c), or put into the zone the rows chose
(sbaZ); a component of a permanent that left the battlefield goes to the zone that permanent went to -/
def act (V : G) (o : GO) : Option GO :=
  if onBf o then
    if dies V o.p then
      if V.dout o.p.id == 1 && dmgOnly V o then some { o with rgn := o.rgn.erase V.turn, p := { o.p with damage := 0, dt := false, tapped := true } }
      else if V.dout o.p.id == 2 && dmgOnly V o then some (regenStatic o)
      else if V.dout o.p.id == 3 && dmgOnly V o && o.p.ctrs.contains SB.CK.shield then some { o with p := { o.p with ctrs := o.p.ctrs.erase SB.CK.shield } }
      else some { o with zone := sbaZ o (V.dout o.p.id), cvo := none, rgn := [], partOf := none, p := (leaveP o { o.p with ctrl := o.owner }).reborn }   -- W1: 400.7/707.2/712.6a (leaveP)
    else some { o with p := fixP V o.p }
  else if ceasesOn V o then none
  else match pdest V o with
    | some z => some { o with zone := z, partOf := none, p := ({ o.p with ctrl := o.owner }).reborn }
    | none => some o

def applies (g : Game) : Bool := SB.applies (bfView g) || g.objs.any (ceasesOn (bfView g)) || g.objs.any (partGo (bfView g))

theorem applies_retire (g : Game) : applies (retireBattleAttacks g) = applies g := by
  simp only [applies, bfView_retire]
  rfl

/-- apply `act` to every object; a zone change makes a NEW object with a fresh id
(400.7) and emits a zone event (603.6a). -/
def run (V : G) : Nat → List GO → List GO × List Event × Nat
  | f, [] => ([], [], f)
  | f, o :: os => match act V o with
    | none => run V f os
    | some o' =>
      if o'.zone = o.zone then let r := run V f os; (o' :: r.1, r.2.1, r.2.2)
      else
        let r := run V (f+1) os
        ({ o' with p := { o'.p with id := f, ts := f } } :: r.1, .zone o.p.id f o.zone o'.zone :: r.2.1, r.2.2)

/-- 104.3/603.10f (R27, GAPS 318): a "lost" event for every player the SBA round makes lose the game -/
def lostEvs (g : Game) : List Event :=
  ((List.range g.pls.length).filter (fun k => ((plView g)[k]?.map loses).getD false)).map Event.lost

/-- 704.5n/704.5p/603.10c (R30, GAPS 318): an "unattached" event for every permanent the SBA round
unattaches (it stays on the battlefield; SB.fixP clears its attachment) -/
def unattEvs (g : Game) : List Event :=
  g.objs.filterMap fun o =>
    if onBf o && !dies (bfView g) o.p && unatt (bfView g) o.p then o.p.attached.map (fun h => Event.unattached o.p.id h) else none

/-- R7 (615.7/614.5 on 704): the rows the round's SBA events used, written back through the one
write-back (one-shot rows go): the traces of every permanent that would die in the round -/
def sbaTr (g : Game) : List (Nat × Nat × Nat) :=
  (g.objs.filter fun o => onBf o && dies (bfView0 g) o.p).flatMap fun o => ReplGame.traceG g (sbaE g o)

/-- Choice key for the owner of a separating permanent. The value is the
chosen component's old ID plus one, or zero for the permanent's main card. -/
def stickerHeirKey (permanent : Nat) : Nat := 2 ^ 48 + permanent

private def stickerHeir (g : Game) (moves history : List Event) (main : Int) : Option Nat :=
  moves.findSome? fun e => match e with
    | .zone old new .phased dest =>
      if StickerTrace.keepsStickers dest then do
        let component ← g.objs.find? (·.p.id == old)
        let parent ← component.partOf
        let owner ← g.objs.find? (fun o => o.p.id == parent || (o.p.id : Int) == main)
        if g.picks (owner.owner, stickerHeirKey parent) == old + 1 &&
            history.any (fun event => match event with
              | .zone before after .battlefield z => before == parent && (after : Int) == main && z == dest
              | _ => false) then some new else none
      else none
    | _ => none

/-- State-based moves are logged separately. Fold their zone changes into
each affected sticker record before any later effect appends to the main log. -/
def sbaStickerRow (g : Game) (moves : List Event) (row : List Int) : List Int :=
  let old := StickerTrace.holder g.evs row
  let main := moves.foldl StickerTrace.followMove old
  let history := (g.evs.drop (row.getD 7 0).toNat) ++ moves
  let next := ((stickerHeir g moves history main).map Int.ofNat).getD main
  if next == old then row else StickerTrace.rebase g.evs.length next row

/-- A surviving sticker whose holder changes is re-stamped after the new
object identities are allocated. Keep the prior relative order of its effects. -/
def sbaStickerOrder (g : Game) (moves : List Event) (rows : List (List Int)) : List Nat :=
  ((rows.zipIdx.filter fun (row, _) =>
    let old := StickerTrace.holder g.evs row
    let rebased := sbaStickerRow g moves row
    let next := rebased.getD 3 (-1)
    decide (7 ≤ row.length) && decide (0 ≤ next) && rebased != row && next != old).mergeSort
    (fun a b => a.1.getD 4 0 ≤ b.1.getD 4 0)).map Prod.snd

def stampSbaStickerRow (g : Game) (moves : List Event) (start : Nat)
    (order : List Nat) (item : List Int × Nat) : List Int :=
  let row := sbaStickerRow g moves item.1
  match order.idxOf? item.2 with
  | none => row
  | some rank => row.take 4 ++ [Int.ofNat (start + rank)] ++ row.drop 5

def sbaRegenerated (g : Game) : List (List Int) :=
  let view := bfView g
  g.objs.filterMap fun o =>
    let result := view.dout o.p.id
    if onBf o && dies view o.p && dmgOnly view o && (result == 1 || result == 2) then
      some [(o.p.id : Int)]
    else none

def descentTag : Nat := 129

/-- Use the physical card's graveyard characteristics. Copy effects on
a permanent and the alternate face of a resolving spell no longer apply. -/
def descentCard (base : Nat → TyV) (o : GO) : Bool :=
  let printed := leaveP o o.p
  let permanentTypes := [CT.artifact, CT.battle, CT.creature, CT.enchantment, CT.land, CT.planeswalker]
  !o.token && !o.copy && !o.emblem &&
    (match printed.tyP with
     | some (types, creature, _) => creature || permanentTypes.any types.testBit
     | none =>
       let types := base printed.name
       if types.ctype = 0 && !types.cre then permanentTypes.any printed.hasType
       else types.cre || permanentTypes.any types.ctype.testBit)

def descentRows (base : Nat → TyV) (turn : Nat) (objects : List GO) (moves : List Event) : List (List Int) :=
  moves.filterMap fun
    | .zone _ new origin .graveyard =>
      if origin = .graveyard then none else do
        let card ← objects.find? (fun o => o.p.id == new && o.zone == .graveyard && descentCard base o)
        some [(card.owner : Int), (turn : Int), (new : Int)]
    | _ => none

/-- Store receipts at the move, before the graveyard identity can leave.
A later turn purges old receipts the next time a new one is recorded. -/
def descentExt (base : Nat → TyV) (turn : Nat) (ext : Nat → List (List Int)) (objects : List GO)
    (moves : List Event) (tag : Nat) : List (List Int) :=
  if tag = descentTag then
    match descentRows base turn objects moves with
    | [] => ext tag
    | receipts => ((ext tag).filter (fun row => row[1]? == some (turn : Int))) ++ receipts
  else ext tag

@[simp] theorem descentExt_other (base : Nat → TyV) (turn : Nat) (ext : Nat → List (List Int)) (objects : List GO)
    (moves : List Event) (tag : Nat) (different : tag ≠ descentTag) :
    descentExt base turn ext objects moves tag = ext tag := by simp [descentExt, different]

def descentCount (ext : Nat → List (List Int)) (turn player : Nat) : Nat :=
  (ext descentTag).countP (fun row => row.take 2 == [(player : Int), (turn : Int)])

def descendedThisTurn (g : Game) (player : Nat) : Bool :=
  descentCount g.ext g.cleanups player > 0

def sbaGraveyardTag : Nat := 142

def battlefieldToGraveyard : Event → Bool
  | .zone _ _ .battlefield .graveyard => true
  | _ => false

def sbaGraveyardCount (ext : Nat → List (List Int)) (turn : Nat) : Nat :=
  ((ext sbaGraveyardTag).find? (fun row => row.head? == some (turn : Int))).map
    (fun row => (row.getD 1 0).toNat) |>.getD 0

/-- SBA moves are kept apart from the ordinary event log. Keep their
battlefield-to-graveyard count alongside that log for gravestorm. -/
def sbaGraveyardRows (g : Game) (moves : List Event) : List (List Int) :=
  let added := moves.countP battlefieldToGraveyard
  if added = 0 then g.ext sbaGraveyardTag
  else [[(g.cleanups : Int), (sbaGraveyardCount g.ext g.cleanups + added : Nat)]]

/-- Graveyard pile order is a separate choice from relative timestamps. -/
def graveyardOrderTag : Nat := 173

/-- Owner-submitted rows name the card before the move and its rank in
the pile, from top to bottom. They are separate from timestamp choices. -/
def graveyardRanksTag : Nat := 174

def graveyardRank (g : Game) (owner old : Nat) : Nat :=
  ((g.ext graveyardRanksTag).findSome? fun
    | [player, id, rank] =>
      if player == (owner : Int) && id == (old : Int) then some rank.toNat else none
    | _ => none).getD 0

def sbaGraveyardOrderRows (g : Game) (moves : List Event) (objects : List GO) : List (List Int) :=
  moves.filterMap fun
    | .zone old new _ .graveyard =>
      (objects.find? (fun o => o.p.id == new)).map fun card =>
        [(new : Int), (g.fresh : Int), (graveyardRank g card.owner old : Int)]
    | _ => none

/-- 718.6a: state-based moves have a separate event batch. Record a
junkyard arrival only when the replacement produced that actual move. -/
def sbaJunkyardRows (g : Game) (moves : List Event) (objects : List GO) : List (List Int) :=
  moves.filterMap fun
    | .zone old new .battlefield .command => do
      let source ← objById g old
      let arrived ← objects.find? (fun card => card.p.id == new && card.zone == .command)
      if ReplGame.attractionJunkyardMove g (sbaE g source) == some old then
        some [Int.ofNat arrived.owner, Int.ofNat new]
      else none
    | _ => none

def sbaExt (g : Game) (moves : List Event) (objects : List GO) (start : Nat) (order : List Nat) : Nat → List (List Int) :=
  let ext := (ReplGame.wbG (sbaTr g) g).ext
  fun tag =>
    if tag = StickerTrace.tag then (ext tag).zipIdx.map (stampSbaStickerRow g moves start order)
    else if tag = regeneratedTag then ext tag ++ sbaRegenerated g
    else if tag = sbaGraveyardTag then sbaGraveyardRows g moves
    else if tag = graveyardOrderTag then sbaGraveyardOrderRows g moves objects ++ ext tag
    else if tag = ReplGame.attractionJunkyardTag then ext tag ++ sbaJunkyardRows g moves objects
    else descentExt g.tbase g.cleanups ext objects moves tag

theorem sbaExt_graveyardCount (g : Game) (moves : List Event) (objects : List GO)
    (start : Nat) (order : List Nat) (changed : moves.countP battlefieldToGraveyard ≠ 0) :
    sbaGraveyardCount (sbaExt g moves objects start order) g.cleanups =
      sbaGraveyardCount g.ext g.cleanups + moves.countP battlefieldToGraveyard := by
  simp [sbaGraveyardCount, sbaExt, sbaGraveyardTag, StickerTrace.tag, regeneratedTag,
    sbaGraveyardRows, changed] <;> omega

/-- The resolver records the order chosen by a player using the arriving object's old ID. -/
def sbaTimestampKey (old : Nat) : Nat := 2 ^ 50 + old

structure SbaArrival where
  previous : Nat
  current : Nat
  player : Nat

def sbaArrivals (moves : List Event) (objects : List GO) : List SbaArrival :=
  moves.filterMap fun
    | .zone old new _ _ => (objects.find? (fun o => o.p.id == new)).map fun o => ⟨old, new, holderOf o⟩
    | _ => none

def sbaTimestampBefore (g : Game) (a b : SbaArrival) : Bool :=
  let ra := rank g.pls.length g.apl a.player
  let rb := rank g.pls.length g.apl b.player
  ra < rb || (ra == rb &&
    g.picks (a.player, sbaTimestampKey a.previous) ≤ g.picks (b.player, sbaTimestampKey b.previous))

/-- Order simultaneous arrivals by the player who controls or owns the new object.
The assigned timestamps use the same clock slots as the moves, leaving object IDs alone. -/
def sbaTimestampPlan (g : Game) (moves : List Event) (objects : List GO) : List (Nat × Nat) :=
  let arriving := sbaArrivals moves objects
  let sorted := arriving.mergeSort (sbaTimestampBefore g)
  (sorted.map (·.current)).zip ((arriving.map (·.current)).mergeSort (· ≤ ·))

/-- When the second arrival has precedence, it receives the earlier of the allocated timestamps. -/
theorem sbaTimestampPlan_swap (g : Game) (moves : List Event) (objects : List GO)
    (a b : SbaArrival) (arrivals : sbaArrivals moves objects = [a, b])
    (slots : a.current ≤ b.current) (precedence : sbaTimestampBefore g a b = false) :
    sbaTimestampPlan g moves objects = [(b.current, a.current), (a.current, b.current)] := by
  simp [sbaTimestampPlan, arrivals, List.mergeSort, List.merge, precedence, slots]

def sbaTimestampObject (plan : List (Nat × Nat)) (o : GO) : GO :=
  { o with p := { o.p with ts := (plan.lookup o.p.id).getD o.p.ts } }

@[simp] theorem sbaTimestampObject_id (plan : List (Nat × Nat)) (o : GO) :
    (sbaTimestampObject plan o).p.id = o.p.id := rfl
@[simp] theorem sbaTimestampObject_zone (plan : List (Nat × Nat)) (o : GO) :
    (sbaTimestampObject plan o).zone = o.zone := rfl
@[simp] theorem sbaTimestampObject_token (plan : List (Nat × Nat)) (o : GO) :
    (sbaTimestampObject plan o).token = o.token := rfl

def step (g : Game) : Game :=
  if applies g then
    let r := run (bfView g) g.fresh g.objs
    let order := sbaStickerOrder g r.2.1 ((ReplGame.wbG (sbaTr g) g).ext StickerTrace.tag)
    let timestamps := sbaTimestampPlan g r.2.1 r.1
    { g with pls := markPls g, objs := r.1.map (sbaTimestampObject timestamps), fresh := r.2.2 + order.length, sevs := g.sevs ++ r.2.1 ++ lostEvs g ++ unattEvs g,
             lki := g.lki ++ (g.objs.filter onBf).map (lastKnownPerm g), ext := sbaExt g r.2.1 r.1 r.2.2 order,
             atkB := (retireBattleAttacks { g with objs := r.1 }).atkB }
  else g

theorem step_graveyard_order_rows (g : Game) (applied : applies g = true) :
    let result := run (bfView g) g.fresh g.objs
    (step g).ext graveyardOrderTag =
      sbaGraveyardOrderRows g result.2.1 result.1 ++
        (ReplGame.wbG (sbaTr g) g).ext graveyardOrderTag := by
  simp [step, applied, sbaExt, StickerTrace.tag, regeneratedTag, sbaGraveyardTag, graveyardOrderTag]

theorem step_junkyard_arrivals (g : Game) (applied : applies g = true) :
    let result := run (bfView g) g.fresh g.objs
    (step g).ext ReplGame.attractionJunkyardTag =
      g.ext ReplGame.attractionJunkyardTag ++ sbaJunkyardRows g result.2.1 result.1 := by
  simp [step, applied, sbaExt, StickerTrace.tag, regeneratedTag, sbaGraveyardTag,
    graveyardOrderTag, ReplGame.attractionJunkyardTag, ReplGame.wbG, ReplGame.rTag] <;> split <;> rfl

#guard
  let seat : SB.Pl := { life := 20, poison := 0, drewEmpty := false, lost := false }
  let attraction : GO :=
    { zone := .battlefield, owner := 1, p :=
      { id := 2, ctrl := 0, name := 20, tough := 0, damage := 0, dt := false, legend := false,
        creatureOrBattle := true, ctype := 2 ^ SB.CT.creature + 2 ^ SB.CT.artifact } }
  let game : Game :=
    { objs := [attraction], pls := [seat, seat], fresh := 3,
      ext := fun tag => if tag == ReplGame.astrotoriumBackTag then [[2]] else [] }
  let state := step game
  state.sevs.contains (.zone 2 3 .battlefield .command) &&
    state.ext ReplGame.attractionJunkyardTag == [[1, 3]]

theorem step_sticker_rows (g : Game) (applied : applies g = true) :
    let r := run (bfView g) g.fresh g.objs
    let rows := (ReplGame.wbG (sbaTr g) g).ext StickerTrace.tag
    (step g).ext StickerTrace.tag =
      rows.zipIdx.map (stampSbaStickerRow g r.2.1 r.2.2 (sbaStickerOrder g r.2.1 rows)) := by
  simp [step, applied, sbaExt]

theorem step_sticker_fresh (g : Game) (applied : applies g = true) :
    let r := run (bfView g) g.fresh g.objs
    let rows := (ReplGame.wbG (sbaTr g) g).ext StickerTrace.tag
    (step g).fresh = r.2.2 + (sbaStickerOrder g r.2.1 rows).length := by
  simp [step, applied]

/-- The next round has a subset of the recorded links, all live on the new board. -/
theorem step_attacks_live (g : Game) (ha : applies g = true) (a : BattleAttack)
    (h : a ∈ (step g).atkB) : a ∈ g.atkB ∧ a.live (step g) = true := by
  have hmem := h
  simp only [step, ha, ite_true, retireBattleAttacks, retainBattleAttacks, List.mem_filter] at hmem
  refine ⟨hmem.1, ?_⟩
  simpa only [step, ha, ite_true, BattleAttack.live, battleAttackerPresent, battleTargetPresent,
    List.any_map, Function.comp_def, sbaTimestampObject, onBf, SB.Perm.isCreature, SB.Perm.hasType] using hmem.2

/-- Removing the last attacker lets the very next SBA view see the battle as unattacked. -/
theorem step_last_attacker (g : Game) (a : BattleAttack)
    (hh : g.atkB = [a]) (ha : applies g = true)
    (hgone : battleAttackerPresent (step g) a = false)
    (noOther : a.battle ∉ attackedBattleIds (step g) (otherBattleAttacks (step g))) :
    a.battle ∉ (bfView (step g)).atkB := by
  intro h
  have both : a.battle ∈ allAttackedBattleIds (step g) := h
  have h' : a.battle ∈ attackedBattleIds (step g) (step g).atkB :=
    (List.mem_append.mp both).resolve_right noOther
  obtain ⟨l, hl, _, _⟩ := (mem_battleIds _ _ _).mp h'
  obtain ⟨hm, hv⟩ := step_attacks_live g ha l hl
  have he : l = a := by simpa [hh] using hm
  subst l
  simp [BattleAttack.live, hgone] at hv

/-! ## measure -/

/-- R7: 1 while a permanent has marked damage or a deathtouch mark (a regeneration removes them) -/
def dT (p : Perm) : Nat := if p.damage = 0 ∧ p.dt = false then 0 else 1

def m (o : GO) : Nat := (if onBf o then 2 * w o.p + o.rgn.length + dT o.p + o.p.ctrs.count SB.CK.shield else 0) + (if ceases o then 1 else 0) +
  (if !onBf o && o.partOf.isSome then 2 else 0)   -- W1b: a regeneration shield used and a component moved each decrease it
def M (l : List GO) : Nat := (l.map m).sum
def mo : Option GO → Nat | none => 0 | some o => m o

def μ (g : Game) : Nat := M g.objs + (g.pls.filter fun p => !p.lost).length

theorem w_pos (p : Perm) : 1 ≤ w p := by unfold w; omega

theorem pdest_spec (V : G) (o : GO) (z : Zone) (h : pdest V o = some z) :
    z ≠ .battlefield ∧ z ≠ .stack ∧ z ≠ .outside ∧ o.partOf.isSome = true ∧ o.zone = .phased := by
  unfold pdest at h
  by_cases hz : o.zone = .phased
  · rw [if_pos hz] at h
    cases hc : o.partOf.bind V.partDest with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h; simp only at h
      by_cases hb : zdec c = .battlefield ∨ zdec c = .stack ∨ zdec c = .outside
      · rw [if_pos hb] at h; cases h
      · rw [if_neg hb] at h; cases h
        simp only [not_or] at hb
        refine ⟨hb.1, hb.2.1, hb.2.2, ?_, hz⟩
        cases hp : o.partOf with
        | none => rw [hp] at hc; cases hc
        | some _ => rfl
  · rw [if_neg hz] at h; cases h

/-- W1b: the objects an SBA round touches -/
def touch (V : G) (o : GO) : Bool := (onBf o && (dies V o.p || chg V o.p)) || ceasesOn V o || partGo V o

theorem w_regen (p : Perm) : w { p with damage := 0, dt := false, tapped := true } = w p := by simp [w]

@[simp] theorem fixP_damage (V : G) (p : Perm) : (fixP V p).damage = p.damage := by by_cases h : unatt V p = true <;> simp [fixP, h, annihilate]
@[simp] theorem fixP_dt (V : G) (p : Perm) : (fixP V p).dt = p.dt := by by_cases h : unatt V p = true <;> simp [fixP, h, annihilate]
@[simp] theorem fixP_ctrs (V : G) (p : Perm) : (fixP V p).ctrs = p.ctrs := by by_cases h : unatt V p = true <;> simp [fixP, h, annihilate]

@[simp] theorem sbaZ_ne_bf (o : GO) (c : Nat) : (sbaZ o c == .battlefield) = false := by
  have := sbaZ_ne_bf' o c; cases h : sbaZ o c <;> simp_all

@[simp] theorem dT_fix (V : G) (p : Perm) : dT (fixP V p) = dT p := by simp [dT]

/-- R7: a permanent that dies only because of its damage has damage or a deathtouch mark -/
theorem dT_one (V : G) (o : GO) (h1 : dmgOnly V o = true) (h2 : dies V o.p = true) : dT o.p = 1 := by
  unfold dT; split
  · rename_i hc
    have e : ({ o.p with damage := 0, dt := false } : Perm) = o.p := by rw [← hc.1, ← hc.2]
    simp [dmgOnly, e, h2] at h1
  · rfl

/-- R7: every SBA death decreases the measure, whatever the rows made of it -/
theorem act_dies_lt (V : G) (o : GO) (hz : o.zone = .battlefield) (hd : dies V o.p = true) : mo (act V o) < m o := by
  have hb : onBf o = true := by simp [onBf, hz]
  have h0 : dT { o.p with damage := 0, dt := false, tapped := true } = 0 := by simp [dT]
  unfold act; rw [if_pos hb, if_pos hd]
  split
  · rename_i h; simp only [Bool.and_eq_true] at h
    have h1 := dT_one V o h.2 hd
    have := List.length_erase_le (l := o.rgn) (a := V.turn)
    simp only [mo, m, onBf, ceases, hz, w_regen, h0, h1]; simp; omega
  · split
    · rename_i _ h; simp only [Bool.and_eq_true] at h
      have h1 := dT_one V o h.2 hd
      simp only [regenStatic, mo, m, onBf, ceases, hz, w_regen, h0, h1]; simp
    · split
      · rename_i _ _ h; simp only [Bool.and_eq_true] at h
        have hc : 0 < o.p.ctrs.count SB.CK.shield := List.count_pos_iff.mpr (List.elem_iff.mp h.2)
        have := List.count_erase_self (a := SB.CK.shield) (l := o.p.ctrs)
        have h2 : dT { o.p with ctrs := o.p.ctrs.erase SB.CK.shield } = dT o.p := rfl
        have hw : w { o.p with ctrs := o.p.ctrs.erase SB.CK.shield } = w o.p := rfl
        simp only [mo, m, onBf, ceases, hz, h2, hw]; simp; omega
      · have := w_pos o.p
        simp only [mo, m, onBf]; simp [ceases, hz]; split <;> omega

theorem act_le (V : G) (o : GO) : mo (act V o) ≤ m o := by
  by_cases hb : onBf o = true
  · have hz : o.zone = .battlefield := by simpa [onBf] using hb
    by_cases hd : dies V o.p = true
    · exact Nat.le_of_lt (act_dies_lt V o hz hd)
    · unfold act; rw [if_pos hb, if_neg hd]; have := w_fix V o.p
      simp only [mo, m, onBf]; simp [ceases, hz]; have := dT_fix V o.p; omega
  · unfold act
    rw [if_neg hb]
    by_cases hc : ceasesOn V o = true
    · rw [if_pos hc]; simp [mo]
    · rw [if_neg hc]
      cases hp : pdest V o with
      | none => simp [mo]
      | some z =>
        obtain ⟨hz, -, -, hs, -⟩ := pdest_spec V o z hp
        have hb' : o.zone ≠ .battlefield := by simpa [onBf] using hb
        have hc1 : ∀ x : GO, (if ceases x = true then 1 else 0) ≤ 1 := fun x => by split <;> omega
        have := hc1 { o with zone := z, partOf := none, p := ({ o.p with ctrl := o.owner }).reborn }
        simp only [mo, m, onBf] at this ⊢; simp [hz, hb', hs] at this ⊢; omega

/-- strict decrease for every object that an SBA touches. -/
theorem act_lt (V : G) (o : GO) (h : touch V o = true) : mo (act V o) < m o := by
  unfold act
  by_cases hb : onBf o = true
  · have hz : o.zone = .battlefield := by simpa [onBf] using hb
    have hc : ceasesOn V o = false := by simp [ceasesOn, ceases, hz]
    have hpg : partGo V o = false := by simp [partGo, hb]
    rw [if_pos hb]
    by_cases hd : dies V o.p = true
    · rw [if_pos hd]
      have := act_dies_lt V o hz hd; unfold act at this; rw [if_pos hb, if_pos hd] at this; exact this
    · rw [if_neg hd]
      have hch : chg V o.p = true := by simp [touch, hb, hd, hc, hpg] at h; exact h
      have := w_fix_lt V o.p hch
      simp only [mo, m, onBf]; simp [ceases, hz]; have := dT_fix V o.p; omega
  · rw [if_neg hb]
    by_cases hc : ceasesOn V o = true
    · have raw : ceases o = true := by
        simp only [ceasesOn, Bool.and_eq_true] at hc
        exact hc.1
      rw [if_pos hc]; simp only [mo, m, raw, if_true]; omega
    · rw [if_neg hc]
      have hg : partGo V o = true := by simp [touch, hb, hc] at h; exact h
      have hb2 : onBf o = false := by simpa using hb
      cases hp : pdest V o with
      | none => simp [partGo, hp] at hg
      | some z =>
        obtain ⟨hz, -, -, hs, -⟩ := pdest_spec V o z hp
        have hb' : o.zone ≠ .battlefield := by simpa [onBf] using hb
        have hc1 : ∀ x : GO, (if ceases x = true then 1 else 0) ≤ 1 := fun x => by split <;> omega
        have := hc1 { o with zone := z, partOf := none, p := ({ o.p with ctrl := o.owner }).reborn }
        simp only [mo, m, onBf] at this ⊢; simp [hz, hb', hs] at this ⊢; omega

theorem M_le (V : G) : ∀ l : List GO, M (l.filterMap (act V)) ≤ M l
  | [] => by simp [M]
  | o :: os => by
    have h1 := act_le V o; have h2 := M_le V os
    simp only [List.filterMap_cons]
    cases ha : act V o with
    | none => simp [ha, mo] at h1; simp [M] at *; omega
    | some o' => simp [ha, mo] at h1; simp [M] at *; omega

theorem M_lt (V : G) : ∀ l : List GO, l.any (touch V) = true → M (l.filterMap (act V)) < M l
  | [], h => by simp at h
  | o :: os, h => by
    have h1 := act_le V o; have h2 := M_le V os
    simp only [List.filterMap_cons]
    by_cases ho : touch V o = true
    · have := act_lt V o ho
      cases ha : act V o with
      | none => simp [ha, mo] at this; simp [M] at *; omega
      | some o' => simp [ha, mo] at this; simp [M] at *; omega
    · have h' : os.any (touch V) = true := by
        simp only [List.any_cons, Bool.or_eq_true] at h; rcases h with h | h
        · exact absurd h ho
        · exact h
      have := M_lt V os h'
      cases ha : act V o with
      | none => simp [ha, mo] at h1; simp [M] at *; omega
      | some o' => simp [ha, mo] at h1; simp [M] at *; omega

theorem m_idts (o : GO) (i : Nat) : m { o with p := { o.p with id := i, ts := i } } = m o := by
  simp [m, onBf, ceases, w, dT]

theorem m_id (o : GO) (i : Nat) : m { o with p := { o.p with id := i } } = m o := by
  simp [m, onBf, ceases, w, dT]

theorem M_sbaTimestamp (plan : List (Nat × Nat)) (objects : List GO) :
    M (objects.map (sbaTimestampObject plan)) = M objects := by
  unfold M
  rw [List.map_map]
  rfl

theorem M_run (V : G) : ∀ (f : Nat) (l : List GO), M (run V f l).1 = M (l.filterMap (act V))
  | _, [] => by simp [run]
  | f, o :: os => by
    simp only [run, List.filterMap_cons]
    cases act V o with
    | none => exact M_run V f os
    | some o' =>
      simp only; split
      · simp [M] at *; have := M_run V f os; simp [M] at this; omega
      · have := M_run V (f+1) os; have := m_idts o' f; simp [M] at *; omega

theorem markPls_live_le (g : Game) :
    ((markPls g).filter fun p => !p.lost).length ≤ (g.pls.filter fun p => !p.lost).length := by
  unfold markPls; split
  · exact tmk_live_le g 0 g.pls
  · split
    · exact emk_live_le g 0 g.pls
    · exact live_le g.pls

theorem markPls_live_lt (g : Game) (h : (plView g).any loses = true) :
    ((markPls g).filter fun p => !p.lost).length < (g.pls.filter fun p => !p.lost).length := by
  unfold markPls; unfold plView at h; split
  · rename_i hs; rw [if_pos hs] at h; exact tmk_live_lt g 0 g.pls h
  · rename_i hs; rw [if_neg hs] at h; split
    · rename_i he; rw [if_pos he] at h; exact emk_live_lt g 0 g.pls h
    · rename_i he; rw [if_neg he] at h; exact live_lt g.pls h

theorem dec (g : Game) (h : applies g = true) : μ (step g) < μ g := by
  unfold μ step; rw [if_pos h]; simp only; rw [M_sbaTimestamp, M_run]
  have l1 := markPls_live_le g
  have m1 := M_le (bfView g) g.objs
  unfold applies SB.applies at h
  simp only [Bool.or_eq_true] at h
  rcases h with (((hp | hd) | hc) | hz) | hq
  · have := markPls_live_lt g hp; omega
  · obtain ⟨q, hq, hdq⟩ := List.any_eq_true.mp hd
    simp only [bfView, bfViewB, List.mem_map, List.mem_filter] at hq; obtain ⟨o, ⟨ho, hob⟩, rfl⟩ := hq
    have := M_lt (bfView g) g.objs (List.any_eq_true.mpr ⟨o, ho, by simp [touch, hob, hdq]⟩); omega
  · obtain ⟨q, hq, hcq⟩ := List.any_eq_true.mp hc
    simp only [bfView, bfViewB, List.mem_map, List.mem_filter] at hq; obtain ⟨o, ⟨ho, hob⟩, rfl⟩ := hq
    have := M_lt (bfView g) g.objs (List.any_eq_true.mpr ⟨o, ho, by simp [touch, hob, hcq]⟩); omega
  · obtain ⟨o, ho, hco⟩ := List.any_eq_true.mp hz
    have := M_lt (bfView g) g.objs (List.any_eq_true.mpr ⟨o, ho, by simp [touch, hco]⟩); omega
  · obtain ⟨o, ho, hqo⟩ := List.any_eq_true.mp hq
    have := M_lt (bfView g) g.objs (List.any_eq_true.mpr ⟨o, ho, by simp [touch, hqo]⟩); omega

def sys : SBASys Game where
  sba := step
  applies := applies
  μ := μ
  dec := dec
  idle := fun g h => by unfold step; rw [if_neg (by simp [h])]

/-- 704.5d/e after the loop: all remaining tokens and copies satisfy the
zone and lifetime checks, and the battlefield view satisfies the SBAs. -/
theorem settled (g : Game) :
    (sbaFix sys g).objs.all (fun o => !ceasesOn (bfView (sbaFix sys g)) o) = true ∧ SB.applies (bfView (sbaFix sys g)) = false := by
  have := sbaFix_done sys g
  change applies (sbaFix sys g) = false at this
  simp only [applies, Bool.or_eq_false_iff] at this
  refine ⟨?_, this.1.1⟩
  simp only [List.all_eq_true, Bool.not_eq_true']
  intro o ho; simpa using List.any_eq_false.mp this.1.2 o ho

/-- the fresh counter only grows. -/
theorem run_mono (V : G) : ∀ (f : Nat) (l : List GO), f ≤ (run V f l).2.2
  | _, [] => by simp [run]
  | f, o :: os => by
    simp only [run]; cases act V o with
    | none => exact run_mono V f os
    | some o' =>
      simp only; split
      · simpa using run_mono V f os
      · have := run_mono V (f+1) os; simp; omega

/-- 400.7: every zone change made by an SBA names a NEW id, never used before
(between the old counter and the new one). -/
theorem run_fresh (V : G) : ∀ (f : Nat) (l : List GO) (a n : Nat) (z1 z2 : Zone),
    Event.zone a n z1 z2 ∈ (run V f l).2.1 → f ≤ n ∧ n < (run V f l).2.2
  | _, [], _, _, _, _, h => by simp [run] at h
  | f, o :: os, a, n, z1, z2, h => by
    simp only [run] at h ⊢; cases ha : act V o with
    | none => simp only [ha] at h ⊢; exact run_fresh V f os a n z1 z2 h
    | some o' =>
      simp only [ha] at h ⊢; split at h
      · rename_i hz; simp only [hz, if_true]; exact run_fresh V f os a n z1 z2 h
      · rename_i hz; simp only [hz, if_false]
        simp only [List.mem_cons] at h; rcases h with h | h
        · cases h; exact ⟨Nat.le_refl _, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (run_mono V (f+1) os)⟩
        · have := run_fresh V (f+1) os a n z1 z2 h; omega

end CR.Gm

namespace CR.Gm
/-- 121.1/121.5 (R36, GAPS 345): "player pl draws a card" is an event of its own (Event.ext tag 13 [pl]),
emitted after the library-to-hand zone event by every draw (turn draw GameTurnLoop.drawG, EffI .draw);
a library-to-hand move that is not a draw does not emit it. -/
def drawEv (pl : Nat) : Event := .ext 13 [(pl : Int)]
def drawEvG (pl : Nat) (g : Game) : Game := { g with evs := g.evs ++ [drawEv pl] }
end CR.Gm
