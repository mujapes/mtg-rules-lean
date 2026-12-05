/-! Combined game model (core). Objects in zones, life, events, replacement of
zone moves, and triggers collected from events. Fixtures run on THIS model, so their
expected results are consequences of the rules here, not hand-written answers.
Scope now: zone moves with replacement (flashback 702.34a), life gain events
(lifelink 702.15b), "whenever you gain life" triggers (603.2). -/

inductive Zone where | library | hand | battlefield | graveyard | stack | exile
deriving DecidableEq, Repr

/-- Effect atoms of the card language, run by one interpreter (`runFx`). Any trigger can
carry any effect, so each effect is defined and proved once, not per card sentence. -/
inductive Fx where
  | damage (n : Nat) | draw (n : Nat) | gain (n : Nat) | lose (n : Nat)
  | counters (n : Nat) | destroy | pump (n : Nat) | shrink (n : Nat) | sweep (n : Nat)
  | tap | bounce | exile
deriving DecidableEq, Repr

/-- trigger events (603.2) -/
inductive When where | etb | dies | attacks
deriving DecidableEq, Repr

structure Obj where
  id : Nat
  zone : Zone
  power : Nat := 0
  lifelink : Bool := false
  flashbackCast : Bool := false    -- cast via flashback (702.34a)
  pridemate : Bool := false        -- "whenever you gain life, +1/+1 counter"
  counters : Nat := 0
  creature : Bool := false
  madness : Bool := false       -- 702.35a
  dredge : Nat := 0
  toughness : Nat := 0
  damage : Nat := 0
  minus : Nat := 0              -- minus-one counters
  absorb : Nat := 0             -- 702.64a
  wither : Bool := false        -- 702.80a
  persist : Bool := false       -- 702.79a
  modular : Bool := false       -- 702.43a
  storm : Bool := false         -- 702.40a
  permanentCard : Bool := false -- resolves onto the battlefield (608.3)
  target : Option Nat := none   -- single target (115)
  burn : Nat := 0               -- "deal N damage to target"
  diesBurn : Nat := 0           -- "when this dies, deal N to target"
  diesDraw : Nat := 0           -- "when this dies, draw N cards" (trigger on the stack)
  diesGain : Nat := 0           -- "when this dies, you gain N life" (trigger)
  diesTarget : Option Nat := none
  etbBurn : Nat := 0            -- "when this enters, it deals N damage to target" (trigger, 603.3)
  hitDraw : Nat := 0            -- "whenever this deals combat damage to a player, draw N" (510.3a; applied at once)
  etbTarget : Option Nat := none
  etbCtr : Nat := 0             -- "when this enters, put N +1/+1 counters on target creature" (trigger)
  justEntered : Bool := false   -- entered since triggers were last put on the stack
  isAbility : Bool := false     -- stack object that is an ability (no card)
  phaseTgt : Bool := false      -- "target permanent phases out"
  cycling : Bool := false       -- 702.29a activated ability
  controller : Nat := 1
  owner : Nat := 1
  attachedTo : Option Nat := none
  phasedWith : Option Nat := none  -- phased out indirectly with this id (702.26g)
  ctlWhile : Option Nat := none -- control lasts while controller controls this id
  phasedOut : Bool := false     -- 702.26b: treated as though it doesn't exist
  tapped : Bool := false
  firstStrike : Bool := false   -- 702.7
  doubleStrike : Bool := false  -- 702.4
  trample : Bool := false       -- 702.19
  deathtouch : Bool := false    -- 702.2
  flying : Bool := false        -- 702.9
  reach : Bool := false         -- 702.17
  menace : Bool := false        -- 702.111
  vigilance : Bool := false     -- 702.20
  haste : Bool := false         -- 702.10
  hexproof : Bool := false      -- 702.11
  defender : Bool := false      -- 702.3b: can't attack
  cantBlock : Bool := false     -- "this creature can't block"
  unblockable : Bool := false   -- "this creature can't be blocked"
  shrink : Nat := 0             -- spell: "target creature gets -N/-N until end of turn"
  eotShrink : Nat := 0          -- -N/-N currently applied until end of turn (514.2)
  drawN : Nat := 0              -- spell: "draw N cards" (its controller; seat 1 here)
  etbGain : Nat := 0            -- "when this enters, you gain N life" (simplified: immediate)
  etbDraw : Nat := 0            -- "when this enters, draw N cards" (simplified: immediate)
  drainN : Nat := 0             -- "each opponent loses N life" (spell or ETB; 119.3)
  sweepN : Nat := 0             -- "deals N damage to each creature" (spell)
  entersTapped : Bool := false  -- "this enters tapped" (614.1c replacement)
  uncounterable : Bool := false -- "this spell can't be countered" (101.2)
  devoid : Bool := false        -- 702.114: colorless (engine has no colors yet; kept for later)
  prowess : Bool := false       -- 702.108: noncreature spell cast -> +1/+1 until eot (trigger applied at once)
  flashbackCost : Option Nat := none -- 702.34a: may be cast from the graveyard for this cost
  fx : List Fx := []            -- effects run when this spell/ability resolves (608.2)
  trigs : List (When × Fx) := []  -- triggered abilities: event -> effect
  aura : Bool := false          -- 303.4: Aura; attaches to its target on resolution
  auraPump : Nat := 0           -- "enchanted creature gets +N/+N"
  auraBon : Nat := 0            -- bonus from attached Auras now included in power/toughness
  equipCost : Option Nat := none -- 702.6a: "Equip {N}": attach to a creature you control, sorcery speed
  indestructible : Bool := false -- 702.12b: not destroyed by lethal damage/deathtouch
  byTough : Bool := false       -- 510.1c-d: assigns combat damage equal to toughness
  byToughEot : Bool := false    -- granted until end of turn (Wild-Field Scarecrow's ability)
  alphaPump : Nat := 0          -- "whenever a creature you control becomes blocked, it gets +N/+N EOT"
  extraBlocks : Nat := 0        -- "can block an additional N creatures" (509.1a default: one)
  minBlockers : Nat := 0        -- "can't be blocked except by N or more creatures" (Underworld Cerberus)
  blockAll : Bool := false      -- "can't be blocked unless all creatures defending player controls block it"
  frozen : Bool := false        -- "doesn't untap during its controller's next untap step"
  champion : Bool := false      -- "creatures with power less than this one's can't block creatures you control"
  bower : Bool := false         -- "creatures with flying can't block creatures you control"
  dorans : Bool := false        -- static: EACH creature assigns combat damage by toughness (Doran)
  dtHit : Bool := false         -- dealt damage by a deathtouch source (704.5h)
  attackBurn : Nat := 0         -- "whenever this attacks, deal N to target"
  attackDraw : Nat := 0         -- "whenever this attacks, draw N"
  attackGain : Nat := 0         -- "whenever this attacks, you gain N life"
  attackTarget : Option Nat := none
  blockBurn : Nat := 0          -- "whenever this blocks a creature, deal N to it"
  pump : Nat := 0               -- "target creature gets +N/+N until end of turn"
  eot : Nat := 0                -- +N/+N currently applied until end of turn (514.2)
  sorcerySpeed : Bool := false
  cost : Nat := 0               -- generic mana cost (202.1)
  land : Bool := false
  sick : Bool := false          -- entered since its controller's last untap step (302.6)
  destroyT : Bool := false      -- spell: "destroy target creature" (701.8)
  putCtr : Nat := 0             -- spell: "put N +1/+1 counters on target creature" (122.1)
  manaAb : Nat := 0             -- "{T}: Add N mana" on a non-land (605.1a); 0 = none
  grantKw : Nat := 0            -- ability: target gains keyword #k until end of turn (611.2a)
  grantAb : Nat := 0            -- source: "{cost}: this gains keyword #k until end of turn"
  grantCost : Nat := 0          -- mana symbols of that cost
  eotKws : List Nat := []       -- keywords granted until end of turn, removed in cleanup (514.2)
  etbTokens : Nat := 0          -- "when this enters, create N P/T creature tokens"
  tokenP : Nat := 0
  tokenT : Nat := 0
  regen : Nat := 0              -- regeneration shields until end of turn (701.19)
  regenCost : Option Nat := none  -- source: "{cost}: regenerate this creature" (mana symbols)
  landColor : Nat := 0          -- 0 colorless, 1 green, 2 red
  costG : Nat := 0
  costR : Nat := 0  -- sorcery or non-flash permanent spell (307.1, 117.1a)
  ping : Nat := 0               -- "{T}: deal N damage to target" (602)
  firePump : Nat := 0           -- "{cost}: +N/+N until end of turn" (602, used by activatePump)
  fireCost : Nat := 0           -- total mana symbols of that cost (colour not yet tracked)
deriving Repr

structure Game where
  objs : List Obj
  life : Int                    -- player 1
  life2 : Int := 20             -- player 2 (defender in combat fixtures)
  poolG : Nat := 0
  poolR : Nat := 0
  pool : Nat := 0               -- active player's mana pool (106.4)
  landPlayed : Bool := false    -- 305.2
  drewEmpty : List Nat := []    -- players who drew from an empty library since last SBA (704.5b)
  stack : List Nat := []        -- top = head (405)
  castCount : Nat := 0          -- spells cast this turn, all players (702.40a)
deriving Repr

inductive Ev where
  | moved (id : Nat) (to : Zone)
  | gained (n : Nat)
deriving Repr

/-- replacement on zone moves: flashback spell leaving the stack -> exile -/
def destFor (o : Obj) (to : Zone) : Zone :=
  if o.flashbackCast && o.zone == .stack && to != .exile then .exile else to

def move (g : Game) (id : Nat) (to : Zone) : Game × List Ev :=
  match g.objs.find? (·.id == id) with
  | none => (g, [])
  | some o =>
    let d := destFor o to
    ({ g with objs := g.objs.map fun x => if x.id == id then { x with zone := d } else x },
     [.moved id d])

def gain (g : Game) (n : Nat) : Game × List Ev :=
  if n = 0 then (g, []) else ({ g with life := g.life + n }, [.gained n])

/-- combat damage: each unblocked attacker deals damage; lifelink -> one gain event
per source (simultaneous, 510.2 + 119.10) -/
def combatDamage (g : Game) (attackers : List Nat) : Game × List Ev :=
  attackers.foldl (fun (acc : Game × List Ev) id =>
    match acc.1.objs.find? (·.id == id) with
    | some o => if o.lifelink then let (g', es) := gain acc.1 o.power; (g', acc.2 ++ es) else acc
    | none => acc) (g, [])

/-- triggers: each pridemate on battlefield triggers once per gained event -/
def triggers (g : Game) (es : List Ev) : List Nat :=
  (g.objs.filter fun o => o.pridemate && o.zone == .battlefield).flatMap fun o =>
    (es.filter fun e => match e with | .gained _ => true | _ => false).map fun _ => o.id

/-! Fixtures, now as consequences of the model -/

def g162 : Game := { objs := [{ id := 1, zone := .stack, flashbackCast := true }], life := 20 }
-- countered = put into graveyard
theorem fx162 : ((move g162 1 .graveyard).1.objs.find? (·.id == 1)).map (·.zone) = some .exile := by
  decide

/-- 701.6a counter a spell; 101.2 "can't be countered" wins over "counter" -/
def counterSpell (g : Game) (id : Nat) : Game :=
  match g.objs.find? (·.id == id) with
  | some o => if o.uncounterable then g else (move g id .graveyard).1
  | none => g

theorem uncounterable_stays :
    let g : Game := { objs := [{ id := 1, zone := .stack, uncounterable := true }], stack := [1], life := 20 }
    ((counterSpell g 1).objs.find? (·.id == 1)).map (·.zone) = some .stack := by decide

def g144 : Game :=
  { objs := [{ id := 1, zone := .battlefield, pridemate := true },
             { id := 2, zone := .battlefield, power := 2, lifelink := true },
             { id := 3, zone := .battlefield, power := 2, lifelink := true }], life := 20 }

theorem fx144 :
    let (g', es) := combatDamage g144 [2, 3]
    g'.life = 24 ∧ (triggers g' es).length = 2 := by decide

/-! Phasing (702.26b): phased-out permanents are treated as though they don't exist.
"Destroy all creatures" and "draw a card for each creature" skip them. -/

def exists' (o : Obj) : Bool := o.zone == .battlefield && !o.phasedOut

/-- keyword codes: 1 flying, 2 first strike, 3 trample, 4 haste, 5 vigilance, 6 lifelink,
7 deathtouch, 8 reach, 9 menace, 10 indestructible, 11 hexproof, 12 double strike -/
def hasKw (o : Obj) : Nat → Bool
  | 1 => o.flying | 2 => o.firstStrike | 3 => o.trample | 4 => o.haste | 5 => o.vigilance
  | 6 => o.lifelink | 7 => o.deathtouch | 8 => o.reach | 9 => o.menace | 10 => o.indestructible
  | 11 => o.hexproof | 12 => o.doubleStrike | _ => false

def setKw (o : Obj) (v : Bool) : Nat → Obj
  | 1 => { o with flying := v } | 2 => { o with firstStrike := v } | 3 => { o with trample := v }
  | 4 => { o with haste := v } | 5 => { o with vigilance := v } | 6 => { o with lifelink := v }
  | 7 => { o with deathtouch := v } | 8 => { o with reach := v } | 9 => { o with menace := v }
  | 10 => { o with indestructible := v } | 11 => { o with hexproof := v }
  | 12 => { o with doubleStrike := v } | _ => o

/-- gain keyword k until end of turn; remembered only if it was not already there -/
def grantEot (o : Obj) (k : Nat) : Obj :=
  if k == 13 then { o with regen := o.regen + 1 } else   -- 13 = regeneration shield
  if hasKw o k then o else { setKw o true k with eotKws := k :: o.eotKws }

/-- 701.8: destroy = move to graveyard, unless indestructible (702.12b) or a regeneration
shield replaces it (701.19c) -/
def destroyObj (o : Obj) : Obj :=
  if o.indestructible then o
  else if o.regen > 0 then { o with regen := o.regen - 1, damage := 0, dtHit := false, tapped := true }
  else { o with zone := .graveyard }

def destroyAll (g : Game) : Game :=
  { g with objs := g.objs.map fun o =>
      if exists' o && o.creature then destroyObj o else o }

def countCreatures (g : Game) : Nat := (g.objs.filter fun o => exists' o && o.creature).length

def g153 : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, phasedOut := true },
             { id := 2, zone := .battlefield, creature := true }], life := 20 }

theorem fx153 :
    ((destroyAll g153).objs.map (·.zone) = [.battlefield, .graveyard]) ∧ countCreatures g153 = 1 := by
  decide

/-! Madness (702.35a): "If you would discard this card, discard it, but exile it
instead of putting it into your graveyard" — it IS still discarded, so "whenever you
discard" triggers; then the madness trigger lets you cast it. -/

inductive Ev2 where | discarded (id : Nat) | madnessExiled (id : Nat)
deriving DecidableEq

def discard (g : Game) (id : Nat) : Game × List Ev2 :=
  match g.objs.find? (·.id == id) with
  | none => (g, [])
  | some o =>
    let d := if o.madness then Zone.exile else .graveyard
    ({ g with objs := g.objs.map fun x => if x.id == id then { x with zone := d } else x },
     [.discarded id] ++ (if o.madness then [.madnessExiled id] else []))

def g163 : Game := { objs := [{ id := 1, zone := .hand, madness := true }], life := 20 }

theorem fx163 :
    let (g', es) := discard g163 1
    (g'.objs.map (·.zone) = [.exile]) ∧ es = [.discarded 1, .madnessExiled 1] := by decide

/-! 154 + 157 on the main model -/

def controls (g : Game) (p id : Nat) : Bool :=
  g.objs.any fun o => o.id == id && exists' o && o.controller == p

/-- end "for as long as" control effects whose condition fails (611.2b) -/
def checkDurations (g : Game) : Game :=
  { g with objs := g.objs.map fun o =>
      match o.ctlWhile with
      | some x => if controls g o.controller x then o else { o with controller := o.owner, ctlWhile := none }
      | none => o }

def g154 : Game :=
  { objs := [{ id := 1, zone := .battlefield, controller := 1, phasedOut := true },
             { id := 2, zone := .battlefield, creature := true, owner := 2, controller := 1, ctlWhile := some 1 }],
    life := 20 }

theorem fx154m : ((checkDurations g154).objs.map (·.controller)) = [1, 2] := by decide

/-- "creatures with activated abilities get +1/+1" -/
def anthemPower (o : Obj) : Nat := o.power + (if o.creature && o.cycling then 1 else 0)

theorem fx157m : anthemPower { id := 1, zone := .battlefield, creature := true, power := 2, cycling := true } = 3 := by decide

/-! 155: phasing out takes attached permanents with it "indirectly" (702.26g); on
phasing in they are still attached, and no "becomes attached"/enter events happen
(702.26d), so attach triggers don't fire. -/

inductive PEv where | attached (a b : Nat) | entered (id : Nat)
deriving DecidableEq

def phaseOut (g : Game) (id : Nat) : Game × List PEv :=
  ({ g with objs := g.objs.map fun o =>
      if o.id == id then { o with phasedOut := true }
      else if o.attachedTo == some id && !o.phasedOut then { o with phasedOut := true, phasedWith := some id }
      else o }, [])

/-- phases in id and exactly what phased out indirectly with it -/
def phaseIn (g : Game) (id : Nat) : Game × List PEv :=
  ({ g with objs := g.objs.map fun o =>
      if o.id == id then { o with phasedOut := false }
      else if o.phasedWith == some id then { o with phasedOut := false, phasedWith := none }
      else o }, [])

def setPhase (g : Game) (id : Nat) (v : Bool) : Game × List PEv :=
  if v then phaseOut g id else phaseIn g id

def g155 : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true },
             { id := 2, zone := .battlefield, attachedTo := some 1 }], life := 20 }

theorem fx155 :
    let (g1, e1) := setPhase g155 1 true
    let (g2, e2) := setPhase g1 1 false
    (g1.objs.map (·.phasedOut) = [true, true]) ∧
    (g2.objs.map (·.attachedTo) = [none, some 1]) ∧ (g2.objs.map (·.phasedOut) = [false, false]) ∧
    e1 ++ e2 = [] := by decide

/-- an attachment that phased out on its own stays out when its host phases in -/
def g155b : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true },
             { id := 2, zone := .battlefield, attachedTo := some 1, phasedOut := true }], life := 20 }

theorem fx155b :
    ((phaseIn (phaseOut g155b 1).1 1).1.objs.map (·.phasedOut)) = [false, true] := by decide

/-! 148: trample with damage already being assigned (702.19c, 510.1c-d). Two attackers
blocked by one 3/3; A2 (2 power) assigns first; A1 (3/3 trample) must assign only
lethal = toughness − marked − damage already assigned by others this step. -/

def lethalLeft (tough marked alreadyAssigned : Nat) : Nat := tough - marked - alreadyAssigned

def trampleSplit (power tough marked already : Nat) : Nat × Nat :=
  let l := min power (lethalLeft tough marked already)
  (l, power - l)   -- (to blocker, to player)

theorem fx148 : trampleSplit 3 3 0 2 = (1, 2) := by decide

/-! 177: Dredge N can replace a draw only if the library has at least N cards (702.52b). -/
def canDredge (n libSize : Nat) : Bool := decide (n ≤ libSize)
theorem fx177 : canDredge 3 2 = false ∧ canDredge 3 3 = true := by decide

/-! 185: Absorb N prevents N damage from EACH source (702.64a; separate prevention per
source dealing damage simultaneously). Two sources deal 2 each, absorb 1 -> 1+1 taken. -/
def absorbTaken (absorb : Nat) (perSource : List Nat) : Nat :=
  (perSource.map fun d => d - absorb).foldl (· + ·) 0
theorem fx185 : absorbTaken 1 [2, 2] = 2 := by decide

/-! 167: Storm copies = spells cast before it this turn by ALL players (702.40a). -/
def stormCopies (castThisTurnBefore : List Nat) : Nat := castThisTurnBefore.length
theorem fx167 : stormCopies [2, 2, 1] = 3 := by decide

/-! Draws on the main model, with dredge as a replacement (702.52a-b). -/

-- the active seat's library (401.1: each player has their own)
def libIds (g : Game) : List Nat := (g.objs.filter fun o => o.zone == .library && o.owner == 1).map (·.id)

def setZone (g : Game) (id : Nat) (z : Zone) : Game :=
  { g with objs := g.objs.map fun o => if o.id == id then { o with zone := z } else o }

def drawPlain (g : Game) : Game :=
  match libIds g with
  | [] => g
  | x :: _ => setZone g x .hand

def millN (g : Game) : Nat → Game
  | 0 => g
  | n + 1 => match libIds g with
    | [] => g
    | x :: _ => millN (setZone g x .graveyard) n

/-- draw, optionally replaced by dredging card `d` (player's choice) -/
def draw (g : Game) (dredgeChoice : Option Nat) : Game :=
  match dredgeChoice.bind (fun d => g.objs.find? (fun o => o.id == d && o.zone == .graveyard && o.dredge > 0)) with
  | some o => if o.dredge ≤ (libIds g).length then setZone (millN g o.dredge) o.id .hand else drawPlain g
  | none => drawPlain g

def g177 : Game :=
  { objs := [{ id := 1, zone := .graveyard, dredge := 3 },
             { id := 2, zone := .library }, { id := 3, zone := .library }], life := 20 }

theorem fx177m : (draw g177 (some 1)).objs.map (·.zone) = [.graveyard, .hand, .library] := by decide

def g177ok : Game :=
  { objs := [{ id := 1, zone := .graveyard, dredge := 2 },
             { id := 2, zone := .library }, { id := 3, zone := .library }], life := 20 }

theorem fx177ok : (draw g177ok (some 1)).objs.map (·.zone) = [.hand, .graveyard, .graveyard] := by decide

/-! Damage on the main model: simultaneous (source, target, amount) events.
Absorb prevents N from each source separately (702.64a); wither deals damage as
minus-one counters (702.80a); lifelink gains life equal to damage dealt (702.15b). -/

def find (g : Game) (id : Nat) : Option Obj := g.objs.find? (·.id == id)

def dealOne (g : Game) (src tgt amt : Nat) : Game :=
  match find g src, find g tgt with
  | some s, some t =>
    let dealt := amt - t.absorb
    let g1 := { g with objs := g.objs.map fun o =>
      if o.id == tgt then
        let o := if s.deathtouch && dealt > 0 then { o with dtHit := true } else o
        (if s.wither then { o with minus := o.minus + dealt } else { o with damage := o.damage + dealt })
      else o }
    if s.lifelink then (if s.controller == 2 then { g1 with life2 := g1.life2 + dealt } else { g1 with life := g1.life + dealt }) else g1
  | _, _ => g

def dealAll (g : Game) (evs : List (Nat × Nat × Nat)) : Game :=
  evs.foldl (fun acc (e : Nat × Nat × Nat) => dealOne acc e.1 e.2.1 e.2.2) g

def g185 : Game :=
  { objs := [{ id := 1, zone := .battlefield }, { id := 2, zone := .battlefield },
             { id := 3, zone := .battlefield, creature := true, toughness := 5, absorb := 1 }], life := 20 }

theorem fx185m : ((dealAll g185 [(1, 3, 2), (2, 3, 2)]).objs.map (·.damage)) = [0, 0, 2] := by decide

def g194 : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 2, wither := true, lifelink := true },
             { id := 2, zone := .battlefield, creature := true, toughness := 3 }], life := 20 }

theorem fx194 :
    let g' := dealAll g194 [(1, 2, 2)]
    (g'.objs.map (·.minus) = [0, 2]) ∧ (g'.objs.map (·.damage) = [0, 0]) ∧ g'.life = 22 := by decide

/-! SBAs on the main model (704.5f/g toughness and lethal damage, 704.5q counter
annihilation) and persist (702.79a) checked on the object as it last existed. -/

def tough (o : Obj) : Int := (o.toughness : Int) + o.counters - o.minus - o.eotShrink

def annihilate (o : Obj) : Obj :=
  let k := min o.counters o.minus
  { o with counters := o.counters - k, minus := o.minus - k }

def dies (o : Obj) : Bool :=
  o.zone == .battlefield && o.creature && (tough o ≤ 0 || (!o.indestructible && ((o.damage : Int) ≥ tough o || o.dtHit)))

/-- 303.4 + 613: Aura bonuses, recomputed from the Auras on the battlefield; 704.5m an Aura
attached to nothing on the battlefield goes to the graveyard -/
def auraFix (g : Game) : Game :=
  let live := fun (h : Nat) => g.objs.any fun x => x.id == h && x.zone == .battlefield
  let objs := g.objs.map fun o =>
    if o.aura && o.zone == .battlefield && !(o.attachedTo.any live) then { o with zone := .graveyard }
    else if o.equipCost.isSome && !(o.attachedTo.any live) then { o with attachedTo := none }   -- 301.5c: unattached, stays
    else o
  { g with objs := objs.map fun o =>
      let b := (objs.filter fun a => (a.aura || a.equipCost.isSome) && a.zone == .battlefield && a.attachedTo == some o.id).foldl (fun s a => s + a.auraPump) 0
      if b == o.auraBon then o
      else { o with power := o.power - o.auraBon + b, toughness := o.toughness - o.auraBon + b, auraBon := b } }

/-- 702.6a equip: attach to a creature its controller controls (mana not modelled here) -/
def equip (g : Game) (src tgt : Nat) : Game :=
  match find g src, find g tgt with
  | some e, some c =>
    if e.equipCost.isSome && e.zone == .battlefield && c.zone == .battlefield && c.creature && c.controller == e.controller then
      auraFix { g with objs := g.objs.map fun x => if x.id == src then { x with attachedTo := some tgt } else x }
    else g
  | _, _ => g

theorem equip_moves_bonus :
    let g : Game := { objs := [{ id := 1, zone := .battlefield, creature := true, power := 1, toughness := 1 },
      { id := 2, zone := .battlefield, creature := true, power := 2, toughness := 2 },
      { id := 3, zone := .battlefield, equipCost := some 1, auraPump := 1 }], life := 20 }
    let g1 := equip g 3 1
    let g2 := equip g1 3 2
    (g1.objs.map (·.power)) = [2, 2, 0] ∧ (g2.objs.map (·.power)) = [1, 3, 0] := by decide

theorem aura_pumps_then_falls_off :
    let g : Game := { objs := [{ id := 1, zone := .battlefield, creature := true, power := 2, toughness := 2 },
      { id := 2, zone := .battlefield, aura := true, auraPump := 2, attachedTo := some 1 }], life := 20 }
    let g1 := auraFix g
    let g2 := auraFix { g1 with objs := g1.objs.map fun x => if x.id == 1 then { x with zone := .graveyard } else x }
    (g1.objs.map (·.power)) = [4, 0] ∧ (g2.objs.map (·.zone)) = [.graveyard, .graveyard] := by decide

/-- one SBA pass: annihilate counters, then creatures that should die go to the
graveyard; persist returns them (as a new object, minus-one counter, damage cleared) -/
def sba (g : Game) : Game :=
  { g with objs := g.objs.map fun o0 =>
      -- all SBAs see the same state (704.3): death and persist read o0, not the annihilated copy
      if dies o0 && tough o0 > 0 && o0.regen > 0 then   -- 701.19c: regenerate instead (not for 0 toughness)
        { o0 with regen := o0.regen - 1, damage := 0, dtHit := false, tapped := true }
      else if dies o0 then
        (if o0.persist && o0.minus == 0 then { o0 with zone := .battlefield, damage := 0, counters := 0, minus := 1, dtHit := false }
         else { o0 with zone := .graveyard })
      else annihilate o0 }

/-- 193: persist 1/1 with a plus-one counter gets a minus-one counter; one SBA pass
annihilates them; later 1 damage kills it with no minus-one counter -> persist returns. -/
def g193 : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, toughness := 1,
               counters := 1, minus := 1, persist := true }], life := 20 }

def hit (g : Game) : Game := { g with objs := g.objs.map fun o => { o with damage := o.damage + 1 } }

theorem fx193 : (sba (hit (sba g193))).objs.map (fun o => (o.zone, o.minus)) = [(.battlefield, 1)] := by decide

/-- same counters but lethal damage in the SAME check: death sees the minus-one counter
(annihilation hasn't happened yet), so persist does not return it (704.3 simultaneity). -/
def g193b : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, toughness := 1,
               counters := 1, minus := 1, damage := 1, persist := true }], life := 20 }

theorem fx193b : (sba g193b).objs.map (·.zone) = [.graveyard] := by decide

/-! 169: Modular's dies trigger moves "its +1/+1 counters" — counted from the object
as it last existed on the battlefield (LKI, 603.10a), including counters added after
it entered. Triggers are read off the pre-SBA state. -/

def modularTriggers (g : Game) : List (Nat × Nat) :=
  (g.objs.filter fun o => dies o && o.modular).map fun o => (o.id, o.counters)

def g169 : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, toughness := 0,
               counters := 3, damage := 3, modular := true }], life := 20 }

theorem fx169 : modularTriggers g169 = [(1, 3)] ∧ (sba g169).objs.map (·.zone) = [.graveyard] := by decide

/-! Casting onto the stack, with storm (702.40a): when cast, storm triggers and makes
one copy per spell cast before it this turn (by any player). -/

def castSpell (g : Game) (id : Nat) : Game × Nat :=
  match find g id with
  | none => (g, 0)
  | some o =>
    let copies := if o.storm then g.castCount else 0
    let bump := fun (x : Obj) => if x.prowess && x.zone == .battlefield && x.controller == o.controller
      then { x with power := x.power + 1, toughness := x.toughness + 1, eot := x.eot + 1 } else x
    let g := if o.creature then g else { g with objs := g.objs.map bump }
    (setZone { g with stack := id :: g.stack, castCount := g.castCount + 1 } id .stack, copies)

/-- 702.34a cast from the graveyard by flashback; it is exiled instead of going anywhere else -/
def castFlashback (g : Game) (id : Nat) : Game :=
  match find g id with
  | some o => if o.zone == .graveyard && o.flashbackCost.isSome then
      (castSpell { g with objs := g.objs.map fun x => if x.id == id then { x with flashbackCast := true } else x } id).1
    else g
  | none => g

theorem flashback_from_grave :
    let g : Game := { objs := [{ id := 1, zone := .graveyard, flashbackCost := some 2 }], life := 20 }
    ((castFlashback g 1).objs.find? (·.id == 1)).map (·.zone) = some .stack ∧
    ((castFlashback { g with objs := [{ id := 1, zone := .graveyard }] } 1).objs.find? (·.id == 1)).map (·.zone) = some .graveyard := by decide

theorem prowess_pumps :
    let g : Game := { objs := [{ id := 1, zone := .hand }, { id := 2, zone := .battlefield, creature := true, power := 1, toughness := 2, prowess := true }], life := 20 }
    ((castSpell g 1).1.objs.find? (·.id == 2)).map (fun x => (x.power, x.toughness)) = some (2, 3) := by decide

def g167 : Game :=
  { objs := [{ id := 1, zone := .hand }, { id := 2, zone := .hand }, { id := 3, zone := .hand },
             { id := 4, zone := .hand, storm := true }], life := 20 }

theorem fx167m :
    let g1 := (castSpell g167 1).1
    let g2 := (castSpell g1 2).1
    let g3 := (castSpell g2 3).1
    (castSpell g3 4).2 = 3 ∧ (castSpell g3 4).1.stack = [4, 3, 2, 1] := by decide

/-! Resolving the top of the stack (608.2-3): a permanent spell enters the battlefield;
an instant/sorcery goes to its owner's graveyard as the last step (608.2n), via the same
zone-move replacement as everything else (flashback -> exile). -/

def spellEffect (g : Game) (id : Nat) (o : Obj) : Game :=
  match o.target with
  | some t =>
    if (find g t).any (fun x => exists' x && !(x.hexproof && x.controller != o.controller)) then
      (if o.phaseTgt then { g with objs := g.objs.map fun x =>
          if x.id == t then { x with phasedOut := true } else x }
       else if o.shrink > 0 then { g with objs := g.objs.map fun x =>
          if x.id == t then { x with eotShrink := x.eotShrink + o.shrink } else x }
       else if o.putCtr > 0 then { g with objs := g.objs.map fun x =>
          if x.id == t then { x with counters := x.counters + o.putCtr } else x }
       else if o.destroyT then { g with objs := g.objs.map fun x =>
          if x.id == t then (destroyObj x) else x }
       else if o.grantKw > 0 then { g with objs := g.objs.map fun x =>
          if x.id == t then (grantEot x o.grantKw) else x }
       else if o.pump > 0 then { g with objs := g.objs.map fun x =>
          if x.id == t then { x with power := x.power + o.pump, toughness := x.toughness + o.pump,
                                     eot := x.eot + o.pump } else x }
       else dealOne g id t o.burn)
    else g
  | none => g

/-- the interpreter: one effect from source `src` (object `o`: controller, target) -/
def runFx (g : Game) (src : Nat) (o : Obj) (e : Fx) : Game :=
  let me := o.controller
  let onT := fun (f : Obj → Obj) => match o.target with
    | some t => if (find g t).any (fun x => exists' x && !(x.hexproof && x.controller != me)) then { g with objs := g.objs.map fun (x : Obj) => if x.id == t then f x else x } else g
    | none => g
  match e with
  | .draw n => (List.range n).foldl (fun h _ => drawPlain h) g
  | .gain n => if me == 2 then { g with life2 := g.life2 + n } else { g with life := g.life + n }
  | .lose n => if me == 2 then { g with life := g.life - n } else { g with life2 := g.life2 - n }
  | .sweep n => { g with objs := g.objs.map fun (x : Obj) => if x.creature && x.zone == Zone.battlefield then { x with damage := x.damage + n } else x }
  | .counters n => onT fun x => { x with counters := x.counters + n }
  | .destroy => onT destroyObj
  | .tap => onT fun x => { x with tapped := true }
  | .bounce => onT fun x => { x with zone := .hand, damage := 0, counters := 0 }   -- 400.7: new object
  | .exile => onT fun x => { x with zone := .exile, damage := 0, counters := 0 }
  | .pump n => onT fun x => { x with power := x.power + n, toughness := x.toughness + n, eot := x.eot + n }
  | .shrink n => onT fun x => { x with eotShrink := x.eotShrink + n }
  | .damage n => match o.target with
    | some t => if (find g t).any (fun x => exists' x && !(x.hexproof && x.controller != me)) then dealOne g src t n else g
    | none => g

def runAll (g : Game) (src : Nat) (o : Obj) : Game := o.fx.foldl (fun h e => runFx h src o e) g

/-- last step: a card goes to the graveyard; an ability ceases to exist (608.2n) -/
def finishSpell (h : Game) (id : Nat) (o : Obj) : Game :=
  if o.isAbility then { h with objs := h.objs.filter (·.id != id) } else (move h id .graveyard).1

def resolveTop (g : Game) : Game :=
  match g.stack with
  | [] => g
  | id :: rest =>
    let g' := { g with stack := rest }
    match find g' id with
    | none => g'
    | some o =>
      if o.permanentCard then
        let h0 := setZone g' id .battlefield
        let h := { h0 with objs := h0.objs.map fun (x : Obj) => if x.id == id then { x with sick := true, tapped := o.entersTapped, attachedTo := if o.aura then o.target else x.attachedTo, justEntered := true } else x }
        let base := (h.objs.map (·.id)).foldl max 0 + 1   -- 111.1: ETB "create N P/T creature tokens" (603.6a simplified to immediate)
        let h := { h with objs := h.objs ++ (List.range o.etbTokens).map fun i =>
          ({ id := base + i, zone := .battlefield, creature := true, power := o.tokenP, toughness := o.tokenT,
             controller := o.controller, owner := o.controller, sick := true } : Obj) }
        let h := (List.range o.etbDraw).foldl (fun h _ => drawPlain h) h
        if o.controller == 2 then { h with life2 := h.life2 + o.etbGain, life := h.life - o.drainN } else { h with life := h.life + o.etbGain, life2 := h.life2 - o.drainN }
      else
        let h := (List.range o.drawN).foldl (fun h _ => drawPlain h) (spellEffect g' id o)
        let h := { h with objs := h.objs.map fun (x : Obj) => if o.sweepN > 0 && x.creature && x.zone == Zone.battlefield then { x with damage := x.damage + o.sweepN } else x }
        let h := if o.controller == 2 then { h with life2 := h.life2 + o.etbGain, life := h.life - o.drainN } else { h with life := h.life + o.etbGain, life2 := h.life2 - o.drainN }
        finishSpell (runAll h id o) id o

def gRes : Game :=
  { objs := [{ id := 1, zone := .hand, permanentCard := true },
             { id := 2, zone := .graveyard, flashbackCast := true }], life := 20 }

/-- cast creature, then flashback instant on top; resolve both: LIFO, instant exiled -/
theorem fx_resolve :
    let g1 := (castSpell gRes 1).1
    let g2 := (castSpell g1 2).1
    let g3 := resolveTop g2
    let g4 := resolveTop g3
    g3.objs.map (·.zone) = [.stack, .exile] ∧ g4.objs.map (·.zone) = [.battlefield, .exile] ∧ g4.stack = [] := by
  decide

/-! All players pass repeatedly (117.4): resolve top, then SBAs (704.3 before priority),
until the stack is empty. Proved: each resolution shrinks the stack by one, so the
loop ends after exactly |stack| resolutions (no new spells cast). -/

theorem move_stack (g : Game) (id : Nat) (z : Zone) : (move g id z).1.stack = g.stack := by
  unfold move; split <;> rfl

theorem dealOne_stack (g : Game) (a b n : Nat) : (dealOne g a b n).stack = g.stack := by
  unfold dealOne; split <;> (repeat' split) <;> rfl

theorem spellEffect_stack (g : Game) (id : Nat) (o : Obj) : (spellEffect g id o).stack = g.stack := by
  unfold spellEffect
  repeat' split
  all_goals first | rfl | rw [dealOne_stack]

theorem finishSpell_stack (h : Game) (id : Nat) (o : Obj) : (finishSpell h id o).stack = h.stack := by
  unfold finishSpell; split
  · rfl
  · rw [move_stack]

theorem drawPlain_stack (g : Game) : (drawPlain g).stack = g.stack := by
  unfold drawPlain; split <;> rfl

theorem draws_stack : ∀ (l : List Nat) (g : Game), (l.foldl (fun h _ => drawPlain h) g).stack = g.stack
  | [], _ => rfl
  | _ :: t, g => by simp only [List.foldl_cons]; rw [draws_stack t, drawPlain_stack]

theorem runFx_stack (g : Game) (src : Nat) (o : Obj) (e : Fx) : (runFx g src o e).stack = g.stack := by
  unfold runFx
  cases e <;> simp only [] <;> (repeat' split) <;> first | rfl | rw [draws_stack] | rw [dealOne_stack]

theorem runAll_stack (g : Game) (src : Nat) (o : Obj) : (runAll g src o).stack = g.stack := by
  unfold runAll
  induction o.fx generalizing g with
  | nil => rfl
  | cons e t ih => simp only [List.foldl_cons]; rw [ih, runFx_stack]

theorem resolveTop_stack (g : Game) (x : Nat) (rest : List Nat) (hs : g.stack = x :: rest) :
    (resolveTop g).stack = rest := by
  unfold resolveTop
  rw [hs]
  simp only
  split
  · rfl
  · split
    · split <;> (simp only []; rw [draws_stack]; rfl)
    · rw [finishSpell_stack, runAll_stack]; split <;> (simp only []; rw [draws_stack, spellEffect_stack])

theorem resolve_shrinks (g : Game) (h : g.stack ≠ []) :
    (resolveTop g).stack.length + 1 = g.stack.length := by
  cases hs : g.stack with
  | nil => exact absurd hs h
  | cons x rest => rw [resolveTop_stack g x rest hs]; simp

def passAll (g : Game) : Nat → Game
  | 0 => g
  | n + 1 => if g.stack = [] then g else passAll (sba (resolveTop g)) n

theorem sba_stack (g : Game) : (sba g).stack = g.stack := rfl

/-- passing with fuel ≥ stack size always ends with an empty stack -/
theorem passAll_empties : ∀ (n : Nat) (g : Game), g.stack.length ≤ n → (passAll g n).stack = [] := by
  intro n
  induction n with
  | zero => intro g h; simp [passAll]; exact List.eq_nil_of_length_eq_zero (by omega)
  | succ n ih =>
    intro g h
    simp only [passAll]
    split
    · assumption
    · rename_i hne
      apply ih
      rw [sba_stack]
      have := resolve_shrinks g hne
      omega

/-! Targeted spells on the main model (608.2b): on resolution the target is rechecked;
if it is illegal (gone / phased out) the spell does nothing and still leaves the stack. -/

def resolveTargeted := resolveTop

def gBolt : Game :=
  { objs := [{ id := 1, zone := .hand, target := some 2, burn := 3 },
             { id := 2, zone := .battlefield, creature := true, toughness := 2 }], life := 20 }

theorem bolt_kills :
    (sba (resolveTargeted (castSpell gBolt 1).1)).objs.map (·.zone) = [.graveyard, .graveyard] := by decide

/-- target phases out in response: spell does nothing (608.2b), creature survives -/
theorem bolt_fizzles :
    let g1 := (castSpell gBolt 1).1
    let g2 := (phaseOut g1 2).1
    (sba (resolveTargeted g2)).objs.map (fun o => (o.zone, o.damage)) = [(.graveyard, 0), (.battlefield, 0)] := by
  decide

/-! SBA loop (704.3): repeat the check until nothing changes. Fuel = 2 per object
(each object can at most die, return via persist, die again). -/

def zones (g : Game) : List Zone := g.objs.map (·.zone)

def sbaLoop (g : Game) : Nat → Game
  | 0 => g
  | n + 1 => let g' := sba g; if zones g' == zones g && (g'.objs.map (·.minus)) == (g.objs.map (·.minus)) then g' else sbaLoop g' n

/-- persist 1/1 dies; returns with a minus-one counter as 0/0; the next check kills it
for good (persist sees the counter). -/
def gPersist01 : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, toughness := 1, damage := 1, persist := true }], life := 20 }

theorem persist_then_dies :
    (sba gPersist01).objs.map (·.zone) = [.battlefield] ∧
    (sbaLoop gPersist01 4).objs.map (·.zone) = [.graveyard] := by decide

/-! Dies triggers onto the stack (603.3, 603.10a): after an SBA pass, each creature that
went battlefield -> graveyard with a dies-ability creates an ability object on the stack
(new id), which resolves like a targeted spell but ceases to exist instead of going to
a graveyard (113.7, 608.2n). -/

def nextId (g : Game) : Nat := (g.objs.map (·.id)).foldl max 0 + 1

def diedNow (before after : Game) : List Obj :=
  before.objs.filter fun o => dies o && (after.objs.find? (·.id == o.id)).any (·.zone == .graveyard)

def putTriggers (before after : Game) : Game :=
  (diedNow before after).foldl (fun g o =>
    if o.diesBurn > 0 || o.diesDraw > 0 || o.diesGain > 0 then
      let i := nextId g
      { g with objs := g.objs ++ [{ id := i, zone := .stack, isAbility := true, target := o.diesTarget, burn := o.diesBurn, drawN := o.diesDraw, etbGain := o.diesGain, controller := o.controller }],
               stack := i :: g.stack }
    else g) after

/-- 603.3: ETB damage triggers go on the stack the next time a player would get priority -/
def etbTrigs (g : Game) : Game :=
  g.objs.foldl (fun h o =>
    if o.justEntered && o.zone == .battlefield && (o.etbBurn > 0 || o.etbCtr > 0) then
      let i := nextId h
      { h with objs := (h.objs.map fun x => if x.id == o.id then { x with justEntered := false } else x) ++ [{ id := i, zone := .stack, isAbility := true, target := o.etbTarget, burn := o.etbBurn, putCtr := o.etbCtr, controller := o.controller }],
               stack := i :: h.stack }
    else h) g

/-- 603.3: put each of `o`'s triggered abilities for event `w` on the stack, aimed at `tgt` -/
def pushTrigs (g : Game) (o : Obj) (w : When) (tgt : Option Nat) : Game :=
  (o.trigs.filter (·.1 == w)).foldl (fun h (_, e) =>
    let i := nextId h
    let a : Obj := { id := i, zone := .stack, isAbility := true, target := tgt, fx := [e], controller := o.controller }
    { h with objs := h.objs ++ [a], stack := i :: h.stack }) g

/-- generic dies / enters triggers (any effect), next to the older field-based ones -/
def diesTrigsG (before after : Game) : Game :=
  (diedNow before after).foldl (fun g o => pushTrigs g o .dies o.diesTarget) after

def etbTrigsG (g : Game) : Game :=
  g.objs.foldl (fun h o =>
    if o.justEntered && o.zone == .battlefield && o.trigs.any (·.1 == When.etb) then
      let h := { h with objs := h.objs.map fun (x : Obj) => if x.id == o.id then { x with justEntered := false } else x }
      pushTrigs h o .etb o.etbTarget
    else h) g

def sbaTrig (g : Game) : Game := let g := auraFix g; let s := sba g; etbTrigsG (etbTrigs (diesTrigsG g (putTriggers g s)))

theorem generic_etb_gain :
    let g : Game := { objs := [{ id := 1, zone := .battlefield, creature := true, toughness := 1, justEntered := true, trigs := [(.etb, .gain 3)] }], life := 20 }
    (resolveTop (sbaTrig g)).life = 23 := by decide

theorem generic_dies_draw :
    let g : Game := { objs := [{ id := 1, zone := .battlefield, creature := true, toughness := 1, damage := 1, trigs := [(.dies, .draw 1)] }, { id := 2, zone := .library }], life := 20 }
    ((resolveTop (sbaTrig g)).objs.find? (·.id == 2)).map (·.zone) = some .hand := by decide

theorem etb_burn_on_stack :
    let g : Game := { objs := [{ id := 1, zone := .battlefield, creature := true, toughness := 1, etbBurn := 1, etbTarget := some 2, justEntered := true }, { id := 2, zone := .battlefield, creature := true, toughness := 1 }], life := 20 }
    (sbaTrig g).stack = [3] := by decide

def gTrig : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, toughness := 1, damage := 1,
               diesBurn := 2, diesTarget := some 2 },
             { id := 2, zone := .battlefield, creature := true, toughness := 2 }], life := 20 }

/-- creature 1 dies; its trigger goes on the stack; resolving kills creature 2 -/
theorem dies_trigger :
    let g1 := sbaTrig gTrig
    g1.stack = [3] ∧ (sba (resolveTop g1)).objs.map (·.zone) = [.graveyard, .graveyard] := by
  decide

/-! Priority with responses (117.3-117.4, 2 players). A script of actions; each action
is taken by the player with priority. Casting resets the pass count; when both players
pass in succession with a nonempty stack, the top resolves, SBAs run (with triggers),
and the active player gets priority again. -/

inductive Act where | castA (id : Nat) | pass
deriving DecidableEq

def play (g : Game) (passes : Nat) : List Act → Game
  | [] => g
  | .castA id :: rest => play (castSpell g id).1 0 rest
  | .pass :: rest =>
    if passes + 1 ≥ 2 then
      (if g.stack = [] then g else play (sbaTrig (resolveTop g)) 0 rest)
    else play g (passes + 1) rest

def gResp : Game :=
  { objs := [{ id := 1, zone := .hand, target := some 3, burn := 3 },       -- P1 bolt
             { id := 2, zone := .hand, target := some 3, phaseTgt := true }, -- P2 response
             { id := 3, zone := .battlefield, creature := true, toughness := 2 }], life := 20 }

/-- P1 bolts the creature; P2 responds by phasing it out; both pass twice:
the response resolves first, then the bolt finds an illegal target and does nothing. -/
theorem response_saves :
    let g' := play gResp 0 [.castA 1, .castA 2, .pass, .pass, .pass, .pass]
    g'.objs.map (fun o => (o.zone, o.damage)) = [(.graveyard, 0), (.graveyard, 0), (.battlefield, 0)] ∧
    g'.stack = [] := by decide

/-! Priority holder (117.3b-d). State = (game, who has priority, passes in a row).
Only the holder may act; a cast keeps priority with the caster (117.3c); a pass
hands it to the other player (117.3d); after resolution the active player (1) gets it. -/

structure PAct where
  who : Nat
  act : Act

def other (p : Nat) : Nat := if p = 1 then 2 else 1

def playP (g : Game) (pri passes : Nat) : List PAct → Game × Nat
  | [] => (g, pri)
  | a :: rest =>
    if a.who ≠ pri then playP g pri passes rest   -- out of turn: illegal, ignored
    else match a.act with
      | .castA id => playP (castSpell g id).1 pri 0 rest
      | .pass =>
        if passes + 1 ≥ 2 then
          (if g.stack = [] then (g, pri) else playP (sbaTrig (resolveTop g)) 1 0 rest)
        else playP g (other pri) (passes + 1) rest

/-- P2 tries to respond before P1 passes: ignored. After P1 passes, P2's response works. -/
theorem out_of_turn_ignored :
    (playP gResp 1 0 [⟨1, .castA 1⟩, ⟨2, .castA 2⟩, ⟨1, .pass⟩, ⟨2, .pass⟩]).1.objs.map (·.zone)
      = [.graveyard, .hand, .graveyard] ∧
    (playP gResp 1 0 [⟨1, .castA 1⟩, ⟨1, .pass⟩, ⟨2, .castA 2⟩, ⟨2, .pass⟩, ⟨1, .pass⟩,
                      ⟨1, .pass⟩, ⟨2, .pass⟩]).1.objs.map (fun o => (o.zone, o.damage))
      = [(.graveyard, 0), (.graveyard, 0), (.battlefield, 0)] := by decide

/-! Activated abilities (602.2, 113.7a). "{T}: deal N to target": the cost (tap) is paid,
a new ability object goes on the stack; it exists independently of its source, so it
still resolves if the source leaves the battlefield. A tapped source can't pay. -/

/-- "{cost}: this creature gains <keyword> until end of turn" (602, 611.2a): the ability goes on
the stack aimed at its own source; mana comes from the pool; no tap, so repeatable. -/
def activateGrant (g : Game) (src : Nat) : Game :=
  match g.objs.find? (·.id == src) with
  | some s =>
    if exists' s && s.grantAb > 0 && s.grantCost ≤ g.pool then
      let a : Obj := { id := nextId g, zone := .stack, isAbility := true, target := some src,
                       grantKw := s.grantAb, controller := s.controller }
      { g with objs := g.objs ++ [a], stack := a.id :: g.stack, pool := g.pool - s.grantCost }
    else g
  | none => g


/-- "{cost}: regenerate this creature" (701.19): the ability aimed at its source gives one shield -/
def activateRegen (g : Game) (src : Nat) : Game :=
  match g.objs.find? (·.id == src) with
  | some s =>
    match s.regenCost with
    | some c => if exists' s && c ≤ g.pool then
        let a : Obj := { id := nextId g, zone := .stack, isAbility := true, target := some src,
                         grantKw := 13, controller := s.controller }
        { g with objs := g.objs ++ [a], stack := a.id :: g.stack, pool := g.pool - c }
      else g
    | none => g
  | none => g
def activate (g : Game) (src tgt : Nat) : Game :=
  match find g src with
  | some s =>
    if exists' s && !s.tapped && s.ping > 0 then
      let a : Obj := { id := nextId g, zone := .stack, isAbility := true,
                       target := some tgt, burn := s.ping, controller := s.controller }
      { g with objs := (g.objs.map fun x => if x.id == src then { x with tapped := true } else x) ++ [a],
               stack := a.id :: g.stack }
    else g
  | none => g

def gPing : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, toughness := 1, ping := 1 },
             { id := 2, zone := .battlefield, creature := true, toughness := 1 }], life := 20 }

/-- the source is destroyed in response; the ping still resolves and kills 2.
A second activation while tapped does nothing. -/
theorem ability_outlives_source :
    let g1 := activate gPing 1 2
    let g2 := (move g1 1 .graveyard).1
    (sbaLoop (resolveTop g2) 4).objs.map (·.zone) = [.graveyard, .graveyard] ∧
    (activate g1 1 2).stack = g1.stack := by decide

/-! Combat on the core (506-511). Declare attackers: untapped creatures only, they tap
(508.1f). Blocks: (blocker, attacker). Damage is simultaneous (510.2): all amounts are
read from the pre-damage state, then dealt; unblocked damage hits the defender (life). -/

def declareAttackers (g : Game) (ids : List Nat) : Game × List Nat :=
  let ok := ids.filter fun i => (find g i).any fun o => exists' o && o.creature && !o.tapped && !o.defender
  ({ g with objs := g.objs.map fun x => if ok.contains x.id && !x.vigilance then { x with tapped := true } else x }, ok)

def blockerOf (blocks : List (Nat × Nat)) (a : Nat) : Option Nat :=
  (blocks.find? (·.2 == a)).map (·.1)

-- effective power: counters count (122.1a); 0 or less deals no damage (510.1a)
def pw (g : Game) (id : Nat) : Nat := ((find g id).map (fun o =>
  (if o.byTough || o.byToughEot || g.objs.any (fun d => d.dorans && d.zone == .battlefield) then o.toughness else o.power) + o.counters - o.minus - o.eotShrink)).getD 0

def combat (g : Game) (atk : List Nat) (blocks : List (Nat × Nat)) : Game :=
  let (g1, ok) := declareAttackers g atk
  let blocks := blocks.filter fun b => ok.contains b.2 &&
    (find g1 b.1).any fun o => exists' o && o.creature && !o.tapped
  -- all damage events from the same state (510.2)
  let evs : List (Nat × Nat × Nat) := ok.flatMap fun a =>
    match blockerOf blocks a with
    | some b => [(a, b, pw g1 a), (b, a, pw g1 b)]
    | none => []
  let unblocked := (ok.filter fun a => (blockerOf blocks a).isNone).foldl (fun s a => s + pw g1 a) 0
  sbaLoop { dealAll g1 evs with life2 := (dealAll g1 evs).life2 - unblocked } 8

def gFight : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 2, toughness := 2 },
             { id := 2, zone := .battlefield, creature := true, power := 3, toughness := 3 },
             { id := 3, zone := .battlefield, creature := true, power := 2, toughness := 2, controller := 2 },
             { id := 4, zone := .battlefield, creature := true, power := 5, toughness := 5, tapped := true }],
    life := 20 }

-- XMage CombatDamageByToughnessTest.testByToughnessFilter: Ancient Lumberknot 1/4 (by
-- toughness) + Goblin Piker 2/1 attack unblocked: B takes 4 + 2.
theorem by_toughness :
    (combat { objs := [{ id := 1, zone := .battlefield, creature := true, power := 1, toughness := 4, byTough := true },
                       { id := 2, zone := .battlefield, creature := true, power := 2, toughness := 1 }], life := 20 }
      [1, 2] []).life2 = 14 := by decide

-- testByToughnessControlled: Belligerent Brontodon 4/6 attacks unblocked: B takes 6.
-- testByToughnessAll (Doran 0/5, flag on every creature): B takes 5.
-- testByToughnessAll with Doran's real static: a vanilla 1/4 attacking beside Doran deals 4.
theorem doran_global :
    (combat { objs := [{ id := 1, zone := .battlefield, creature := true, power := 0, toughness := 5, dorans := true },
                       { id := 2, zone := .battlefield, creature := true, power := 1, toughness := 4 }], life := 20 } [1, 2] []).life2 = 11 := by decide

theorem by_toughness_controlled_all :
    (combat { objs := [{ id := 1, zone := .battlefield, creature := true, power := 4, toughness := 6, byTough := true }], life := 20 } [1] []).life2 = 14 ∧
    (combat { objs := [{ id := 1, zone := .battlefield, creature := true, power := 0, toughness := 5, byTough := true }], life := 20 } [1] []).life2 = 15 := by decide

/-- 1 and 3 trade (simultaneous), 2 is unblocked for 3, tapped 4 can't attack. -/
theorem combat_trade :
    let g' := combat gFight [1, 2, 4] [(3, 1)]
    g'.objs.map (·.zone) = [.graveyard, .battlefield, .graveyard, .battlefield] ∧ g'.life2 = 17 := by
  decide

/-! First strike (510.4, 702.7b): if any attacker or blocker has first strike, there are
two damage steps. Step one: only first strikers deal damage; SBAs. Step two: the rest
that are still on the battlefield. A blocked attacker stays blocked even if its blocker
died (509.1h): it deals no damage. -/

def alive (g : Game) (id : Nat) : Bool := (find g id).any exists'

def dmgStep (g : Game) (ok : List Nat) (blocks : List (Nat × Nat)) (who : Nat → Bool) : Game :=
  let evs : List (Nat × Nat × Nat) := ok.flatMap fun a =>
    match blockerOf blocks a with
    | some b =>
      (if who a && alive g a && alive g b then [(a, b, pw g a)] else []) ++
      (if who b && alive g b && alive g a then [(b, a, pw g b)] else [])
    | none => []
  let unbl := (ok.filter fun a => (blockerOf blocks a).isNone && who a && alive g a).foldl
    (fun s a => s + pw g a) 0
  sbaLoop { dealAll g evs with life2 := (dealAll g evs).life2 - unbl } 8

def fs (g : Game) (id : Nat) : Bool := (find g id).any (·.firstStrike)

def combatFS (g : Game) (atk : List Nat) (blocks : List (Nat × Nat)) : Game :=
  let (g1, ok) := declareAttackers g atk
  let blocks := blocks.filter fun b => ok.contains b.2 &&
    (find g1 b.1).any fun o => exists' o && o.creature && !o.tapped
  let g2 := dmgStep g1 ok blocks (fs g1)
  dmgStep g2 ok blocks (fun i => !fs g1 i)

def gFS : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 2, toughness := 1, firstStrike := true },
             { id := 2, zone := .battlefield, creature := true, power := 5, toughness := 2, controller := 2 }],
    life := 20 }

/-- 2/1 first striker blocked by 5/2: the blocker dies first and never strikes back.
Without first strike both die. -/
theorem first_strike_wins :
    (combatFS gFS [1] [(2, 1)]).objs.map (·.zone) = [.battlefield, .graveyard] ∧
    (combatFS { gFS with objs := gFS.objs.map fun o => { o with firstStrike := false } } [1] [(2, 1)]).objs.map (·.zone)
      = [.graveyard, .graveyard] := by decide

/-! Multiple blockers (509.1, 510.1c-d, post-2024 rules without damage assignment order):
the attacker's controller divides its damage among its blockers as they choose; the
split must total its power, else it's illegal and we fall back to all on the first.
Every blocker deals its damage to the attacker. All simultaneous. -/

def multiBlock (g : Game) (a : Nat) (blockers : List Nat) (split : List Nat) : Game :=
  let p := pw g a
  let split := if split.length == blockers.length && split.foldl (· + ·) 0 == p then split
               else blockers.mapIdx fun i _ => if i == 0 then p else 0
  let toBlockers := (blockers.zip split).map fun (b, n) => (a, b, n)
  let toAttacker := blockers.map fun b => (b, a, pw g b)
  sbaLoop (dealAll g (toBlockers ++ toAttacker)) 8

def gMulti : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 4, toughness := 5 },
             { id := 2, zone := .battlefield, creature := true, power := 2, toughness := 2, controller := 2 },
             { id := 3, zone := .battlefield, creature := true, power := 2, toughness := 3, controller := 2 }],
    life := 20 }

/-- 4/5 double-blocked by 2/2 and 2/3: a 1-3 split kills only 3 (no lethal-first
requirement any more); 2-2 kills only 2; the attacker takes 4 and survives. -/
theorem multi_block_split :
    (multiBlock gMulti 1 [2, 3] [1, 3]).objs.map (·.zone) = [.battlefield, .battlefield, .graveyard] ∧
    (multiBlock gMulti 1 [2, 3] [2, 2]).objs.map (·.zone) = [.battlefield, .graveyard, .battlefield] ∧
    (multiBlock gMulti 1 [2, 3] [9, 9]).objs.map (·.zone) = [.battlefield, .graveyard, .battlefield] := by
  decide

/-! Trample with blockers (702.19c, 510.1c-d): the attacker must assign lethal damage to
every blocker before any goes to the player; lethal counts damage already marked
(702.19c, 120.4a). This takes the max-to-player assignment. -/

def lethalNeed (o : Obj) : Nat := (tough o).toNat - o.damage

def trampleMax (g : Game) (a : Nat) (blockers : List Nat) : Game :=
  let p := pw g a
  let needs := blockers.map fun b => ((find g b).map lethalNeed).getD 0
  let (evs, left) := (blockers.zip needs).foldl (fun (acc : List (Nat × Nat × Nat) × Nat) (b, n) =>
      let d := min n acc.2; (acc.1 ++ [(a, b, d)], acc.2 - d)) ([], p)
  let back := blockers.map fun b => (b, a, pw g b)
  sbaLoop { dealAll g (evs ++ back) with life2 := (dealAll g (evs ++ back)).life2 - left } 8

def gTr : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 6, toughness := 6 },
             { id := 2, zone := .battlefield, creature := true, power := 1, toughness := 2, controller := 2 },
             { id := 3, zone := .battlefield, creature := true, power := 1, toughness := 3, damage := 2, controller := 2 }],
    life := 20 }

/-- 6/6 trampler vs 2/2 and an already-damaged 1/3: lethal is 2 + 1, so 3 tramples over. -/
theorem trample_over_two :
    let g' := trampleMax gTr 1 [2, 3]
    g'.life2 = 17 ∧ g'.objs.map (·.zone) = [.battlefield, .graveyard, .graveyard] := by decide

/-! Double strike (702.4b-c): deals damage in both the first-strike and regular steps. -/

def ds (g : Game) (id : Nat) : Bool := (find g id).any (·.doubleStrike)

def combatDS (g : Game) (atk : List Nat) (blocks : List (Nat × Nat)) : Game :=
  let (g1, ok) := declareAttackers g atk
  let blocks := blocks.filter fun b => ok.contains b.2 &&
    (find g1 b.1).any fun o => exists' o && o.creature && !o.tapped
  let g2 := dmgStep g1 ok blocks (fun i => fs g1 i || ds g1 i)
  dmgStep g2 ok blocks (fun i => !fs g1 i || ds g1 i)

def gDS : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 3, toughness := 3, doubleStrike := true },
             { id := 2, zone := .battlefield, creature := true, power := 1, toughness := 1, doubleStrike := true },
             { id := 3, zone := .battlefield, creature := true, power := 9, toughness := 3, controller := 2 }],
    life := 20 }

/-- 3/3 double striker kills the 9/3 blocker first; unblocked 1/1 double striker hits twice;
the first-strike-killed blocker deals nothing. -/
theorem double_strike :
    let g' := combatDS gDS [1, 2] [(3, 1)]
    g'.life2 = 18 ∧ g'.objs.map (·.zone) = [.battlefield, .battlefield, .graveyard] := by decide

/-! Attack triggers (508.3a, 603.3): after attackers are declared, "whenever this
attacks" triggers go on the stack; players get priority (508.8) and they resolve
before the declare blockers step, so a killed creature can't block. -/

def attackTrigs (g : Game) (ok : List Nat) : Game :=
  ok.foldl (fun h a => match find h a with
    | some o => if o.attackBurn > 0 || o.attackDraw > 0 || o.attackGain > 0 then
        let t : Obj := { id := nextId h, zone := .stack, isAbility := true,
                         target := o.attackTarget, burn := o.attackBurn, drawN := o.attackDraw, etbGain := o.attackGain, controller := o.controller }
        pushTrigs { h with objs := h.objs ++ [t], stack := t.id :: h.stack } o .attacks o.attackTarget
      else pushTrigs h o .attacks o.attackTarget
    | none => h) g

def combatT (g : Game) (atk : List Nat) (blocks : List (Nat × Nat)) : Game :=
  let (g1, ok) := declareAttackers g atk
  let g1 := passAll (attackTrigs g1 ok) 8
  let blocks := blocks.filter fun b => ok.contains b.2 &&
    (find g1 b.1).any fun o => exists' o && o.creature && !o.tapped
  let g2 := dmgStep g1 ok blocks (fun i => fs g1 i || ds g1 i)
  dmgStep g2 ok blocks (fun i => !fs g1 i || ds g1 i)

def gAT : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 2, toughness := 2,
               attackBurn := 1, attackTarget := some 2 },
             { id := 2, zone := .battlefield, creature := true, power := 4, toughness := 1, controller := 2 }],
    life := 20 }

/-- the attack trigger kills the 4/1 before blocks, so its block is dropped and 2 goes through. -/
theorem attack_trigger_before_blocks :
    let g' := combatT gAT [1] [(2, 1)]
    g'.life2 = 18 ∧ (g'.objs.take 2).map (·.zone) = [.battlefield, .graveyard] ∧ g'.stack = [] := by decide

/-! Block triggers (509.4-509.5, 603.3): after blockers are declared, "whenever this
blocks a creature" triggers go on the stack and resolve before combat damage. -/

def blockTrigs (g : Game) (blocks : List (Nat × Nat)) : Game :=
  blocks.foldl (fun h (b, a) => match find h b with
    | some o => if o.blockBurn > 0 then
        let t : Obj := { id := nextId h, zone := .stack, isAbility := true,
                         target := some a, burn := o.blockBurn, controller := o.controller }
        { h with objs := h.objs ++ [t], stack := t.id :: h.stack }
      else h
    | none => h) g

def combatTB (g : Game) (atk : List Nat) (blocks : List (Nat × Nat)) : Game :=
  let (g1, ok) := declareAttackers g atk
  let g1 := passAll (attackTrigs g1 ok) 8
  let blocks := blocks.filter fun b => ok.contains b.2 &&
    (find g1 b.1).any fun o => exists' o && o.creature && !o.tapped
  let g1 := passAll (blockTrigs g1 blocks) 8
  let g2 := dmgStep g1 ok blocks (fun i => fs g1 i || ds g1 i)
  dmgStep g2 ok blocks (fun i => !fs g1 i || ds g1 i)

def gBT : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 5, toughness := 2 },
             { id := 2, zone := .battlefield, creature := true, power := 0, toughness := 1,
               blockBurn := 2, controller := 2 }],
    life := 20 }

/-- the 0/1 blocks and its trigger kills the 5/2 before damage; the attacker stays
blocked (509.1h) and deals nothing, so the 0/1 survives and no damage gets through. -/
theorem block_trigger_before_damage :
    let g' := combatTB gBT [1] [(2, 1)]
    g'.life2 = 20 ∧ (g'.objs.take 2).map (·.zone) = [.graveyard, .battlefield] := by decide

/-! General damage step: any number of blockers per attacker. A blocked attacker assigns
lethal to each living blocker in order (the default split), the rest to the last
blocker, or with trample to the player (702.19c). A blocked trampler whose blockers are
all gone deals all its damage to the player (702.19e); a non-trampler deals none. -/

def tr (g : Game) (id : Nat) : Bool := (find g id).any (·.trample)

def assignBlocked (g : Game) (a : Nat) (bs : List Nat) : List (Nat × Nat × Nat) × Nat :=
  let (evs, left) := bs.foldl (fun (acc : List (Nat × Nat × Nat) × Nat) b =>
      let n := ((find g b).map lethalNeed).getD 0
      let n := if (find g a).any (·.deathtouch) then min n 1 else n   -- 702.2c
      let d := min n acc.2; (acc.1 ++ [(a, b, d)], acc.2 - d)) ([], pw g a)
  if tr g a then (evs, left)
  else match bs.getLast? with
    | some l => (evs ++ [(a, l, left)], 0)
    | none => (evs, 0)

def dmgStepG (g : Game) (ok : List Nat) (blocks : List (Nat × Nat)) (who : Nat → Bool) : Game :=
  let parts := ok.map fun a =>
    let all := (blocks.filter (·.2 == a)).map (·.1)
    let bs := all.filter (alive g)
    let back := (bs.filter who).map fun b => (b, a, pw g b)
    if !(who a && alive g a) then (back, 0)
    else if all.isEmpty then (back, pw g a)
    else let (e, l) := assignBlocked g a bs; (e ++ back, l)
  let evs := parts.flatMap (·.1)
  let toPlayer := parts.foldl (fun (s : Nat) p => s + p.2) 0
  -- lifelink also counts damage dealt to the player (702.15b)
  let llGain := (ok.zip parts).foldl (fun (s : Nat) (a, p) =>
    if (find g a).any (·.lifelink) then s + p.2 else s) 0
  let d := dealAll g evs
  let draws := (ok.zip parts).foldl (fun (s : Nat) (a, p) =>
    if p.2 > 0 then s + ((find g a).map (·.hitDraw)).getD 0 else s) 0
  (List.range draws).foldl (fun h _ => drawPlain h) (sbaLoop { d with life := d.life + llGain, life2 := d.life2 - toPlayer } 8)

def combatAll (g : Game) (atk : List Nat) (blocks : List (Nat × Nat)) : Game :=
  let (g1, ok) := declareAttackers g atk
  let g1 := passAll (attackTrigs g1 ok) 8
  let blocks := blocks.filter fun b => ok.contains b.2 &&
    (find g1 b.1).any fun o => exists' o && o.creature && !o.tapped
  let g1 := passAll (blockTrigs g1 blocks) 8
  -- 506.4: an attacker or blocker that stopped being a creature is removed from combat
  let isC := fun i => (find g1 i).any (·.creature)
  let ok := ok.filter isC
  let blocks := blocks.filter fun b => isC b.1 && isC b.2
  let g2 := dmgStepG g1 ok blocks (fun i => fs g1 i || ds g1 i)
  dmgStepG g2 ok blocks (fun i => !fs g1 i || ds g1 i)

def gAll : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 6, toughness := 6, trample := true },
             { id := 2, zone := .battlefield, creature := true, power := 1, toughness := 2, controller := 2 },
             { id := 3, zone := .battlefield, creature := true, power := 1, toughness := 3, damage := 2, controller := 2 },
             { id := 4, zone := .battlefield, creature := true, power := 3, toughness := 3, doubleStrike := true, trample := true },
             { id := 5, zone := .battlefield, creature := true, power := 1, toughness := 2, controller := 2 }],
    life := 20 }

/-- 6/6 trampler double-blocked: 3 through. 3/3 double-strike trampler blocked by a 1/2:
first step kills it with 1 over, second step the blocker is gone so all 3 go through
(702.19e). Total 3 + 1 + 3 = 7. -/
theorem combat_all :
    let g' := combatAll gAll [1, 4] [(2, 1), (3, 1), (5, 4)]
    g'.life2 = 13 ∧ g'.objs.map (·.zone) = [.battlefield, .graveyard, .graveyard, .battlefield, .graveyard] := by
  decide

/-! Deathtouch (702.2b-c, 704.5h) and lifelink in the merged combat. -/

def gDT : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 3, toughness := 3,
               trample := true, deathtouch := true, lifelink := true },
             { id := 2, zone := .battlefield, creature := true, power := 1, toughness := 5, controller := 2 },
             { id := 3, zone := .battlefield, creature := true, power := 1, toughness := 5, controller := 2 }],
    life := 20 }

/-- 3/3 deathtouch-trample-lifelink double-blocked by two 1/5s: 1 to each is lethal,
1 tramples over; both blockers die; attacker takes 2 and lives. Lifelink: all 3 dealt
gains 3 for player 1 (23); player 2 takes 1 (19). -/
theorem deathtouch_trample :
    let g' := combatAll gDT [1] [(2, 1), (3, 1)]
    g'.objs.map (·.zone) = [.battlefield, .graveyard, .graveyard] ∧ g'.life = 23 ∧ g'.life2 = 19 := by decide

/-! Chosen damage splits in the merged combat (510.1c-d, 702.19c). The attacking player
gives, per attacker, amounts for its living blockers in order, plus an amount to the
player. Legal: total = power; something goes to the player only with trample and only
if every blocker got lethal (deathtouch: 1). Illegal or missing -> default split. -/

def needOf (g : Game) (a b : Nat) : Nat :=
  let n := ((find g b).map lethalNeed).getD 0
  if (find g a).any (·.deathtouch) then min n 1 else n

def legalSplit (g : Game) (a : Nat) (bs : List Nat) (amts : List Nat) (toP : Nat) : Bool :=
  amts.length == bs.length && amts.foldl (· + ·) 0 + toP == pw g a &&
  (toP == 0 || (tr g a && (bs.zip amts).all fun (b, n) => n ≥ needOf g a b))

def dmgStepC (g : Game) (ok : List Nat) (blocks : List (Nat × Nat))
    (choice : List (Nat × List Nat × Nat)) (who : Nat → Bool) : Game :=
  let parts := ok.map fun a =>
    let all := (blocks.filter (·.2 == a)).map (·.1)
    let bs := all.filter (alive g)
    let back := (bs.filter who).map fun b => (b, a, pw g b)
    if !(who a && alive g a) then (back, 0)
    else if all.isEmpty then (back, pw g a)
    else match choice.find? (·.1 == a) with
      | some (_, amts, toP) =>
        if legalSplit g a bs amts toP then ((bs.zip amts).map (fun (b, n) => (a, b, n)) ++ back, toP)
        else let (e, l) := assignBlocked g a bs; (e ++ back, l)
      | none => let (e, l) := assignBlocked g a bs; (e ++ back, l)
  let evs := parts.flatMap (·.1)
  let toPlayer := parts.foldl (fun (s : Nat) p => s + p.2) 0
  let llGain := (ok.zip parts).foldl (fun (s : Nat) (a, p) =>
    if (find g a).any (·.lifelink) then s + p.2 else s) 0
  let d := dealAll g evs
  let draws := (ok.zip parts).foldl (fun (s : Nat) (a, p) =>
    if p.2 > 0 then s + ((find g a).map (·.hitDraw)).getD 0 else s) 0
  (List.range draws).foldl (fun h _ => drawPlain h) (sbaLoop { d with life := d.life + llGain, life2 := d.life2 - toPlayer } 8)

def combatC (g : Game) (atk : List Nat) (blocks : List (Nat × Nat))
    (choice : List (Nat × List Nat × Nat)) : Game :=
  let (g1, ok) := declareAttackers g atk
  let g1 := passAll (attackTrigs g1 ok) 8
  let blocks := blocks.filter fun b => ok.contains b.2 &&
    (find g1 b.1).any fun o => exists' o && o.creature && !o.tapped
  let g1 := passAll (blockTrigs g1 blocks) 8
  -- 506.4: an attacker or blocker that stopped being a creature is removed from combat
  let isC := fun i => (find g1 i).any (·.creature)
  let ok := ok.filter isC
  let blocks := blocks.filter fun b => isC b.1 && isC b.2
  let g2 := dmgStepC g1 ok blocks choice (fun i => fs g1 i || ds g1 i)
  dmgStepC g2 ok blocks choice (fun i => !fs g1 i || ds g1 i)

/-- 6/6 trampler vs 2/2 + damaged 1/3: the player may over-assign (4 + 1, 1 through);
trampling 3 while giving the 2/2 only 1 is illegal -> default (3 through). Without
trample, a 1-3 split on gMulti kills only the 2/3. -/
def gTrT : Game := { gTr with objs := gTr.objs.map fun o => if o.id == 1 then { o with trample := true } else o }

theorem chosen_splits :
    (combatC gTrT [1] [(2, 1), (3, 1)] [(1, [4, 1], 1)]).life2 = 19 ∧
    (combatC gTrT [1] [(2, 1), (3, 1)] [(1, [1, 2], 3)]).life2 = 17 ∧
    (combatC gMulti [1] [(2, 1), (3, 1)] [(1, [1, 3], 0)]).objs.map (·.zone)
      = [.battlefield, .battlefield, .graveyard] := by decide

/-! Priority in combat (508.8, 509.6, 117.3a): after attackers (and their triggers) and
after blockers, the active player gets priority and both players may cast spells; the
step ends when both pass with an empty stack. Scripts s1/s2 are those priority rounds. -/

def combatP (g : Game) (atk : List Nat) (s1 : List PAct) (blocks : List (Nat × Nat))
    (s2 : List PAct) (choice : List (Nat × List Nat × Nat)) : Game :=
  let (g1, ok) := declareAttackers g atk
  let g1 := passAll (playP (attackTrigs g1 ok) 1 0 s1).1 8
  let ok := ok.filter (alive g1)
  let blocks := blocks.filter fun b => ok.contains b.2 &&
    (find g1 b.1).any fun o => exists' o && o.creature && !o.tapped
  let g1 := passAll (playP (blockTrigs g1 blocks) 1 0 s2).1 8
  -- 506.4: an attacker or blocker that stopped being a creature is removed from combat
  let isC := fun i => (find g1 i).any (·.creature)
  let ok := ok.filter isC
  let blocks := blocks.filter fun b => isC b.1 && isC b.2
  let g2 := dmgStepC g1 ok blocks choice (fun i => fs g1 i || ds g1 i)
  dmgStepC g2 ok blocks choice (fun i => !fs g1 i || ds g1 i)

def gCP : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 3, toughness := 3 },
             { id := 2, zone := .hand, target := some 1, burn := 3, controller := 2 },
             { id := 3, zone := .battlefield, creature := true, power := 1, toughness := 1, controller := 2 },
             { id := 4, zone := .hand, target := some 3, phaseTgt := true }],
    life := 20 }

/-- (a) P2 bolts the attacker in the declare-attackers step: no damage, chump not needed.
(b) P1 phases out the chump blocker after blocks: attacker stays blocked (509.1h), no damage,
and the blocker survives (phased out). -/
theorem combat_priority :
    (combatP gCP [1] [⟨1, .pass⟩, ⟨2, .castA 2⟩, ⟨2, .pass⟩, ⟨1, .pass⟩] [] [] []).life2 = 20 ∧
    (combatP gCP [1] [] [(3, 1)] [⟨1, .castA 4⟩, ⟨1, .pass⟩, ⟨2, .pass⟩] []).life2 = 20 ∧
    (combatP gCP [1] [] [] [] []).life2 = 17 := by decide

/-! A turn for player 1 (500-514): untap (502.3), draw (504.1; skipped on the starting
player's first turn, 103.8a), main/combat, end, cleanup: marked damage and deathtouch
marks wear off (514.2), turn counters reset. -/

def untapAll (g : Game) (p : Nat) : Game :=
  { g with objs := g.objs.map fun o => if o.controller == p && exists' o then
      (if o.frozen then { o with frozen := false, sick := false } else { o with tapped := false, sick := false }) else o }

def cleanup (g : Game) : Game :=
  { g with objs := g.objs.map (fun o => { o.eotKws.foldl (fun x k => setKw x false k) o with eotKws := [], regen := 0, damage := 0, dtHit := false, power := o.power - o.eot, toughness := o.toughness - o.eot, eot := 0, eotShrink := 0, byToughEot := false }), castCount := 0 }

def turn (g : Game) (firstTurn : Bool) (atk : List Nat) (blocks : List (Nat × Nat)) : Game :=
  let g := untapAll g 1
  let g := if firstTurn then g else drawPlain g
  cleanup (combatP g atk [] blocks [] [])

def gTurn : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 2, toughness := 4, tapped := true },
             { id := 2, zone := .battlefield, creature := true, power := 2, toughness := 3, controller := 2 },
             { id := 3, zone := .library }],
    life := 20 }

/-- the tapped 2/4 untaps and attacks; blocked by a 2/3, both survive with damage,
which cleanup removes. Turn 1 skips the draw; a later turn draws card 3. -/
theorem turn_cycle :
    let g1 := turn gTurn true [1] [(2, 1)]
    g1.objs.map (fun o => (o.zone, o.damage, o.tapped)) =
      [(.battlefield, 0, true), (.battlefield, 0, false), (.library, 0, false)] ∧
    ((turn gTurn false [] []).objs.map (·.zone)) = [.battlefield, .battlefield, .hand] := by decide

/-! Losing the game (704.5a-b): a player with 0 or less life, or who attempted to draw
from an empty library since the last SBA check, loses. Drawing from an empty library
is not itself illegal; it's recorded and checked as an SBA. -/

def drawP1 (g : Game) : Game :=
  if libIds g = [] then { g with drewEmpty := 1 :: g.drewEmpty } else drawPlain g

def lost (g : Game) (p : Nat) : Bool :=
  decide ((if p == 1 then g.life else g.life2) ≤ 0) || g.drewEmpty.contains p

def turn2 (g : Game) (firstTurn : Bool) (atk : List Nat) (blocks : List (Nat × Nat)) : Game :=
  let g := untapAll g 1
  let g := if firstTurn then g else drawP1 g
  cleanup (combatP g atk [] blocks [] [])

def gDeck : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 5, toughness := 5 }],
    life := 20, life2 := 5 }

/-- turn 1: no draw, 5 damage puts P2 to 0 -> P2 loses, P1 doesn't.
A later turn with an empty library: P1 loses even though the attack also kills P2
(both lose = draw, 104.4a). -/
theorem game_loss :
    let a := turn2 gDeck true [1] []
    let b := turn2 gDeck false [1] []
    lost a 2 ∧ !lost a 1 ∧ lost b 1 ∧ lost b 2 := by decide

/-! Game over stops the turn (104.2, 704.5b checked before combat), and cleanup discard
(514.1): the active player discards down to 7, chosen cards first, then the oldest. -/

def handOf (g : Game) (p : Nat) : List Nat :=
  (g.objs.filter fun o => o.zone == .hand && o.controller == p).map (·.id)

def discardTo7 (g : Game) (p : Nat) (chosen : List Nat) : Game :=
  let h := handOf g p
  let k := h.length - 7
  let order := (chosen.filter h.contains) ++ h.filter (!chosen.contains ·)
  (order.take k).foldl (fun acc id => setZone acc id .graveyard) g

def over (g : Game) : Bool := lost g 1 || lost g 2

def turn3 (g : Game) (firstTurn : Bool) (atk : List Nat) (blocks : List (Nat × Nat))
    (discards : List Nat) : Game :=
  let g := untapAll g 1
  let g := if firstTurn then g else drawP1 g
  if over g then g else
  let g := combatP g atk [] blocks [] []
  if over g then g else discardTo7 (cleanup g) 1 discards

def gHand : Game :=
  { objs := (List.range 8).map (fun i => ({ id := i + 10, zone := .hand } : Obj)) ++
            [{ id := 1, zone := .library }], life := 20 }

/-- empty-library draw ends the game before combat: P2 keeps 5 life. Drawing to 9
cards discards 2: the chosen 17 and then the oldest, 10. -/
theorem stop_and_discard :
    (turn3 gDeck false [1] [] []).life2 = 5 ∧
    (handOf (turn3 gHand false [] [] [17]) 1).length = 7 ∧
    ((turn3 gHand false [] [] [17]).objs.filter (·.zone == .graveyard)).map (·.id) = [10, 17] := by decide

/-! Alternating turns (500.1, 101.4-style symmetry): the model is written from the active
player's seat (player 1). Player 2's turn = swap seats, take the turn, swap back.
Swapping is an involution, so nothing is lost. -/

def sw (p : Nat) : Nat := if p == 1 then 2 else if p == 2 then 1 else p

def swapSeats (g : Game) : Game :=
  { g with objs := g.objs.map fun o => { o with controller := sw o.controller, owner := sw o.owner },
           life := g.life2, life2 := g.life, drewEmpty := g.drewEmpty.map sw }

def turnOf (p : Nat) (g : Game) (first : Bool) (atk : List Nat) (blocks : List (Nat × Nat))
    (disc : List Nat) : Game :=
  if p == 1 then turn3 g first atk blocks disc
  else swapSeats (turn3 (swapSeats g) first atk blocks disc)

def gTwo : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 3, toughness := 3 },
             { id := 2, zone := .battlefield, creature := true, power := 2, toughness := 2, controller := 2, owner := 2 },
             { id := 3, zone := .library },
             { id := 4, zone := .library, controller := 2, owner := 2 }],
    life := 20 }

/-- T1 (P1, no draw): 3 to P2. T2 (P2): draws its own card 4, 2 to P1.
T3 (P1): draws card 3, untaps its 3/3, hits again. -/
theorem two_turns :
    let t1 := turnOf 1 gTwo true [1] [] []
    let t2 := turnOf 2 t1 false [2] [] []
    let t3 := turnOf 1 t2 false [1] [] []
    t1.life2 = 17 ∧ t2.life = 18 ∧ t3.life2 = 14 ∧
    t2.objs.map (·.zone) = [.battlefield, .battlefield, .library, .hand] ∧
    t3.objs.map (·.zone) = [.battlefield, .battlefield, .hand, .hand] := by decide

/-! Timing (117.1a, 307.1): sorcery-speed spells only by the active player, in a main
phase, with an empty stack. Summoning sickness (302.6): a creature can attack only if
its controller has controlled it continuously since the start of the turn. -/

def canCast (g : Game) (who : Nat) (main : Bool) (id : Nat) : Bool :=
  (find g id).any fun o => o.zone == .hand && o.controller == who &&
    (!o.sorcerySpeed || (main && who == 1 && g.stack == [])) &&
    (match o.target with
     | some t => (find g t).any fun x => !(x.hexproof && x.controller != who)   -- 601.2c
     | none => true)

def playT (g : Game) (main : Bool) (pri passes : Nat) : List PAct → Game
  | [] => g
  | a :: rest =>
    if a.who ≠ pri then playT g main pri passes rest
    else match a.act with
      | .castA id => if canCast g pri main id then playT (castSpell g id).1 main pri 0 rest
                     else playT g main pri passes rest
      | .pass =>
        if passes + 1 ≥ 2 then
          (if g.stack = [] then g else playT (sbaTrig (resolveTop g)) main 1 0 rest)
        else playT g main (other pri) (passes + 1) rest

def onBf (g : Game) : List Nat := (g.objs.filter exists').map (·.id)

def turn4 (g : Game) (main1 : List PAct) (atk : List Nat) (blocks : List (Nat × Nat)) : Game :=
  let g := drawP1 (untapAll g 1)
  if over g then g else
  let atStart := onBf g
  let g := passAll (playT g true 1 0 main1) 8
  let g := combatP g (atk.filter atStart.contains) [] blocks [] []
  if over g then g else discardTo7 (cleanup g) 1 []

def gMain : Game :=
  { objs := [{ id := 1, zone := .hand, creature := true, power := 4, toughness := 4,
               permanentCard := true, sorcerySpeed := true },
             { id := 2, zone := .hand, target := some 3, burn := 2, sorcerySpeed := true, controller := 2 },
             { id := 3, zone := .battlefield, creature := true, power := 1, toughness := 2 },
             { id := 9, zone := .library }],
    life := 20 }

/-- P1 casts the 4/4 in main 1; it resolves but is summoning sick, so only the 1/2 attacks.
P2's sorcery-speed burn during P1's turn is refused, so the 1/2 survives. -/
theorem main_phase_timing :
    let g := turn4 gMain [⟨1, .castA 1⟩, ⟨1, .pass⟩, ⟨2, .castA 2⟩, ⟨2, .pass⟩] [1, 3] []
    g.life2 = 19 ∧ g.objs.map (·.zone) = [.battlefield, .hand, .battlefield, .hand] := by decide

/-! Until-end-of-turn pump (611.2a, 514.2): resolves in combat, ends in cleanup. -/

def gPump : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 2, toughness := 2 },
             { id := 2, zone := .battlefield, creature := true, power := 3, toughness := 3, controller := 2 },
             { id := 3, zone := .hand, target := some 1, pump := 3 }],
    life := 20 }

/-- 2/2 blocked by 3/3; P1 casts +3/+3 after blocks: the 5/5 kills the blocker and lives;
after cleanup it is a 2/2 again with no damage. -/
theorem pump_until_eot :
    let g := cleanup (combatP gPump [1] [] [(2, 1)] [⟨1, .castA 3⟩, ⟨1, .pass⟩, ⟨2, .pass⟩] [])
    g.objs.map (fun o => (o.zone, o.power, o.toughness, o.damage)) =
      [(.battlefield, 2, 2, 0), (.graveyard, 3, 3, 0), (.graveyard, 0, 0, 0)] := by decide

/-! Lands and mana (305.2, 605.3, 601.2g-h, 500.4). Main phase of the active player:
play one land per turn (empty stack); tapping a land is a mana ability (no stack, no
priority pass); casting pays the generic cost from the pool, else it is illegal.
The pool empties at the end of the phase. -/

inductive MAct where | landA (id : Nat) | tapA (id : Nat) | castM (id : Nat)

def stepM (g : Game) : MAct → Game
  | .landA id =>
    if !g.landPlayed && g.stack == [] && (find g id).any (fun o => o.land && o.zone == .hand && o.controller == 1)
    then { setZone g id .battlefield with landPlayed := true } else g
  | .tapA id =>
    if (find g id).any (fun o => (o.land || (o.manaAb > 0 && (!o.creature || !o.sick || o.haste))) && exists' o && !o.tapped && o.controller == 1)
    then { g with pool := g.pool + ((find g id).map (fun o => max 1 o.manaAb)).getD 1, objs := g.objs.map fun x => if x.id == id then { x with tapped := true } else x }
    else g
  | .castM id =>
    match find g id with
    | some o => if canCast g 1 true id && o.cost ≤ g.pool
                then { (castSpell g id).1 with pool := g.pool - o.cost } else g
    | none => g

def mainM (g : Game) (acts : List MAct) : Game :=
  let g := acts.foldl stepM g
  { passAll g 8 with pool := 0 }   -- resolve, then mana empties (500.4)

def gMana : Game :=
  { objs := [{ id := 1, zone := .hand, land := true }, { id := 2, zone := .hand, land := true },
             { id := 3, zone := .battlefield, land := true },
             { id := 4, zone := .hand, creature := true, toughness := 2, permanentCard := true,
               sorcerySpeed := true, cost := 2 }],
    life := 20 }

/-- second land drop refused; two lands pay for the 2-drop; one land can't. -/
theorem lands_and_mana :
    let g := mainM gMana [.landA 1, .landA 2, .tapA 1, .tapA 3, .castM 4]
    g.objs.map (·.zone) = [.battlefield, .hand, .battlefield, .battlefield] ∧ g.pool = 0 ∧
    (mainM gMana [.tapA 3, .castM 4]).objs.map (·.zone) = [.hand, .hand, .battlefield, .hand] := by decide

/-! Colored mana (106.1, 601.2g-h): {G}/{R} symbols are paid only by that color; the
generic part by whatever is left (colorless first, then green, then red). -/

def payable (g : Game) (o : Obj) : Bool :=
  o.costG ≤ g.poolG && o.costR ≤ g.poolR &&
  o.cost ≤ g.pool + (g.poolG - o.costG) + (g.poolR - o.costR)

def pay (g : Game) (o : Obj) : Game :=
  let gL := g.poolG - o.costG
  let rL := g.poolR - o.costR
  let fromC := min o.cost g.pool
  let fromG := min (o.cost - fromC) gL
  let fromR := o.cost - fromC - fromG
  { g with pool := g.pool - fromC, poolG := gL - fromG, poolR := rL - fromR }

def stepC (g : Game) : MAct → Game
  | .tapA id =>
    match find g id with
    | some o => if o.land && exists' o && !o.tapped && o.controller == 1 then
        let g := { g with objs := g.objs.map fun (x : Obj) => if x.id == id then { x with tapped := true } else x }
        if o.landColor == 1 then { g with poolG := g.poolG + 1 }
        else if o.landColor == 2 then { g with poolR := g.poolR + 1 } else { g with pool := g.pool + 1 }
      else g
    | none => g
  | .castM id =>
    match find g id with
    | some o => if canCast g 1 true id && payable g o then pay (castSpell g id).1 o else g
    | none => g
  | a => stepM g a

def mainC (g : Game) (acts : List MAct) : Game :=
  { passAll (acts.foldl stepC g) 8 with pool := 0, poolG := 0, poolR := 0 }

def gColor : Game :=
  { objs := [{ id := 1, zone := .battlefield, land := true, landColor := 1 },
             { id := 2, zone := .battlefield, land := true, landColor := 2 },
             { id := 3, zone := .hand, creature := true, toughness := 2, permanentCard := true,
               sorcerySpeed := true, costG := 2 },
             { id := 4, zone := .hand, creature := true, toughness := 2, permanentCard := true,
               sorcerySpeed := true, costG := 1, cost := 1 }],
    life := 20 }

/-- Forest + Mountain can't pay {G}{G} but can pay {1}{G} (red pays the generic). -/
theorem colored_mana :
    (mainC gColor [.tapA 1, .tapA 2, .castM 3]).objs.map (·.zone) = [.battlefield, .battlefield, .hand, .hand] ∧
    (mainC gColor [.tapA 1, .tapA 2, .castM 4]).objs.map (·.zone) = [.battlefield, .battlefield, .hand, .battlefield] := by
  decide

/-! Full turn with mana (500-514): untap + land drop reset, draw, main (lands, mana,
sorcery-speed casts), combat, end step with priority (513.1-2), cleanup. -/

def turn5 (g : Game) (first : Bool) (main : List MAct) (atk : List Nat)
    (blocks : List (Nat × Nat)) (endStep : List PAct) : Game :=
  let g := { untapAll g 1 with landPlayed := false }
  let g := if first then g else drawP1 g
  if over g then g else
  let atStart := onBf g
  let g := mainC g main
  let g := combatP g (atk.filter fun a => atStart.contains a || (find g a).any (·.haste)) [] blocks [] []
  if over g then g else
  let g := passAll (playT g false 1 0 endStep) 8
  if over g then g else discardTo7 (cleanup g) 1 []

def gT5 : Game :=
  { objs := [{ id := 1, zone := .hand, land := true, landColor := 1 },
             { id := 2, zone := .hand, land := true, landColor := 1 },
             { id := 3, zone := .battlefield, creature := true, power := 2, toughness := 2 },
             { id := 4, zone := .hand, target := some 3, burn := 2, controller := 2 },
             { id := 5, zone := .hand, target := some 3, burn := 1, controller := 2, owner := 2 }],
    life := 20 }

/-- turn A: land 1; P2 burns the 2/2 for 1 at end step: damage, then cleanup heals it.
turn B (landPlayed reset): land 2 is allowed; end-step burn for 2 kills it. -/
theorem full_turns :
    let a := turn5 gT5 true [.landA 1, .landA 2] [3] [] [⟨1, .pass⟩, ⟨2, .castA 5⟩, ⟨2, .pass⟩, ⟨1, .pass⟩]
    let b := turn5 a true [.landA 2] [] [] [⟨1, .pass⟩, ⟨2, .castA 4⟩, ⟨2, .pass⟩, ⟨1, .pass⟩]
    a.objs.map (fun o => (o.zone, o.damage)) =
      [(.battlefield, 0), (.hand, 0), (.battlefield, 0), (.hand, 0), (.graveyard, 0)] ∧
    a.life2 = 18 ∧
    b.objs.map (·.zone) = [.battlefield, .battlefield, .graveyard, .graveyard, .graveyard] := by decide

/-! Whole game: alternate full turns via the seat swap until someone loses (104.2a). -/

def turnP (p : Nat) (g : Game) (first : Bool) (main : List MAct) (atk : List Nat)
    (blocks : List (Nat × Nat)) (endStep : List PAct) : Game :=
  if p == 1 then turn5 g first main atk blocks endStep
  else swapSeats (turn5 (swapSeats g) first main atk blocks endStep)

def gRace : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 4, toughness := 4 },
             { id := 2, zone := .battlefield, creature := true, power := 3, toughness := 3, controller := 2, owner := 2 },
             { id := 3, zone := .library }, { id := 4, zone := .library },
             { id := 5, zone := .library, owner := 2, controller := 2 },
             { id := 6, zone := .library, owner := 2, controller := 2 }],
    life := 9, life2 := 10 }

/-- a race: P1 4 power at 10, P2 3 power at 9. P1 hits for 4, 4, then 4 (P2 dies on turn 5);
P2 hits for 3, 3 (P1 at 3). P1 wins. -/
theorem race :
    let t1 := turnP 1 gRace true [] [1] [] []
    let t2 := turnP 2 t1 false [] [2] [] []
    let t3 := turnP 1 t2 false [] [1] [] []
    let t4 := turnP 2 t3 false [] [2] [] []
    let t5 := turnP 1 t4 false [] [1] [] []
    t4.life = 3 ∧ !over t4 ∧ lost t5 2 ∧ !lost t5 1 := by decide

/-! Termination of Core's SBA loop, linked to Sba.lean's abstract msr. Per-object weight:
battlefield presence (5 while persist can still fire, else 1) + 3 per counter of either
kind. Every SBA on an object lowers it: death drops presence, persist's return trades
5 + 3c for 1 + 3, annihilation removes 6k and re-arms persist for at most +4. -/

def wObj (o : Obj) : Nat :=
  (if o.zone == .battlefield then (if o.minus == 0 then 5 else 1) else 0) + 3 * o.counters + 3 * o.minus

def sbaObj (o0 : Obj) : Obj :=
  if dies o0 && tough o0 > 0 && o0.regen > 0 then
    { o0 with regen := o0.regen - 1, damage := 0, dtHit := false, tapped := true }
  else if dies o0 then
    (if o0.persist && o0.minus == 0 then { o0 with zone := .battlefield, damage := 0, counters := 0, minus := 1, dtHit := false }
     else { o0 with zone := .graveyard })
  else annihilate o0

theorem sba_eq (g : Game) : sba g = { g with objs := g.objs.map sbaObj } := rfl

theorem wObj_le (o : Obj) : wObj (sbaObj o) ≤ wObj o := by
  unfold sbaObj wObj annihilate dies
  repeat' split
  all_goals (try simp_all) <;> omega

theorem wObj_lt (o : Obj) (h : (sbaObj o).zone ≠ o.zone ∨ (sbaObj o).minus ≠ o.minus) :
    wObj (sbaObj o) < wObj o := by
  revert h
  unfold sbaObj wObj annihilate dies
  repeat' split
  all_goals (try simp_all) <;> omega

def W (l : List Obj) : Nat := (l.map wObj).foldr (· + ·) 0

theorem W_le : ∀ l : List Obj, W (l.map sbaObj) ≤ W l
  | [] => by simp [W]
  | o :: t => by
    have h1 := wObj_le o; have h2 := W_le t
    simp only [W, List.map_cons, List.foldr_cons] at *; omega

/-- if any object's zone or minus changes, the total weight strictly drops -/
theorem W_lt : ∀ l : List Obj,
    (l.map sbaObj).map (·.zone) ≠ l.map (·.zone) ∨ (l.map sbaObj).map (·.minus) ≠ l.map (·.minus) →
    W (l.map sbaObj) < W l
  | [] => by simp
  | o :: t => by
    intro h
    have hle := wObj_le o; have tle := W_le t
    simp only [W, List.map_cons, List.foldr_cons] at *
    by_cases ho : (sbaObj o).zone ≠ o.zone ∨ (sbaObj o).minus ≠ o.minus
    · have := wObj_lt o ho; omega
    · have ht := W_lt t (by simp_all)
      simp only [W] at ht; omega

/-- Fuel adequacy (704.3 terminates on Core): with fuel above the SBA weight, extra fuel
changes nothing, so the loop always stops at a genuine fixpoint, never by running dry. -/
theorem sbaLoop_fuel : ∀ (n : Nat) (g : Game), W g.objs < n → sbaLoop g n = sbaLoop g (n + 1)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, g, h => by
    show (if zones (sba g) == zones g && ((sba g).objs.map (·.minus)) == (g.objs.map (·.minus))
          then sba g else sbaLoop (sba g) n) =
         (if zones (sba g) == zones g && ((sba g).objs.map (·.minus)) == (g.objs.map (·.minus))
          then sba g else sbaLoop (sba g) (n + 1))
    split
    · rfl
    · rename_i hs
      have hlt : W (sba g).objs < W g.objs := by
        rw [sba_eq]; apply W_lt
        simp only [zones, sba_eq, Bool.and_eq_true, beq_iff_eq] at hs
        by_cases hz : List.map (fun x => x.zone) (List.map sbaObj g.objs) = List.map (fun x => x.zone) g.objs
        · exact Or.inr (fun hm => hs ⟨hz, hm⟩)
        · exact Or.inl hz
      exact sbaLoop_fuel n (sba g) (by omega)

/-! The seat swap is an involution: swapping twice is the identity on every game, so
running player 2's turn through swapSeats loses no information. -/

theorem sw_sw (p : Nat) : sw (sw p) = p := by
  unfold sw; repeat' split
  all_goals (try simp_all) <;> omega

theorem map_fix {α : Type} (f : α → α) (hf : ∀ x, f x = x) : ∀ l : List α, l.map f = l
  | [] => rfl
  | x :: t => by simp [hf x, map_fix f hf t]

theorem swapSeats_twice (g : Game) : swapSeats (swapSeats g) = g := by
  cases g; simp only [swapSeats, List.map_map]
  congr 1
  · exact map_fix _ (fun o => by cases o; simp [sw_sw]) _
  · exact map_fix _ (fun p => by simp [sw_sw]) _

/-! Block legality (509.1b): flying can be blocked only by flying/reach (702.9b, 702.17b);
menace only by two or more creatures (702.111b). An illegal declaration: here each
illegal single block is dropped, and a menace attacker with one blocker loses that block. -/

def canBlock (g : Game) (b a : Nat) : Bool :=
  match find g b, find g a with
  | some bo, some ao => !bo.cantBlock && !ao.unblockable && (!ao.flying || bo.flying || bo.reach)
  | _, _ => false

-- 509.1a: each creature blocks at most one attacker unless an effect allows more; a
-- declaration over the limit keeps the blocker's first (1 + extraBlocks) blocks.
def capBlocks (g : Game) (bs : List (Nat × Nat)) : List (Nat × Nat) :=
  (bs.foldl (fun (acc : List (Nat × Nat)) (b, a) =>
    if (acc.filter (·.1 == b)).length < 1 + ((find g b).map (·.extraBlocks)).getD 0 then acc ++ [(b, a)] else acc) [])

def legalBlocks (g : Game) (blocks : List (Nat × Nat)) : List (Nat × Nat) :=
  let bs := (capBlocks g (blocks.filter fun (b, a) => canBlock g b a)).filter fun (b, a) => canBlock g b a
  bs.filter fun (_, a) => !((find g a).any (·.menace)) || (bs.filter (·.2 == a)).length ≥ 2

-- "can't be blocked except by N or more" (509.1b): an attacker with too few legal blockers
-- keeps none. Default 0 leaves legalBlocks unchanged.
def legalBlocksN (g : Game) (blocks : List (Nat × Nat)) : List (Nat × Nat) :=
  let r := legalBlocks g blocks
  let r := r.filter fun (_, a) => (r.filter (·.2 == a)).length ≥ ((find g a).map (·.minBlockers)).getD 0
  -- statics of the attacker's side: Champion of Lambholt, Bower Passage
  let r := r.filter fun (b, a) =>
    let side := ((find g a).map (·.controller)).getD 0
    let srcs := g.objs.filter fun s => s.zone == .battlefield && s.controller == side
    !(srcs.any fun s => s.champion && pw g b < pw g s.id) &&
    !(srcs.any (·.bower) && (find g b).any (·.flying))
  -- Tromokratis: every creature its defender controls (tapped ones too) must block it
  r.filter fun (_, a) => match find g a with
    | some o => !o.blockAll || (g.objs.filter fun d => d.zone == .battlefield && d.creature &&
        d.controller != o.controller).all fun d => r.contains (d.id, a)
    | none => true

def combatK (g : Game) (atk : List Nat) (blocks : List (Nat × Nat)) : Game :=
  combatC g atk (legalBlocksN g blocks) []

def gKw : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 2, toughness := 2, flying := true },
             { id := 2, zone := .battlefield, creature := true, power := 2, toughness := 2, menace := true },
             { id := 3, zone := .battlefield, creature := true, power := 1, toughness := 4, controller := 2 },
             { id := 4, zone := .battlefield, creature := true, power := 1, toughness := 4, reach := true, controller := 2 }],
    life := 20 }

/-- ground 1/4 can't block the flier (reach can); one blocker on menace is dropped, two hold. -/
theorem flying_menace :
    (combatK gKw [1, 2] [(3, 1), (4, 2)]).life2 = 16 ∧
    (combatK gKw [1, 2] [(4, 1)]).life2 = 18 ∧
    (combatK gKw [2] [(3, 2), (4, 2)]).life2 = 20 := by decide

/-! Vigilance and haste in the full turn. -/

def gVH : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 2, toughness := 2, vigilance := true },
             { id := 2, zone := .hand, creature := true, power := 3, toughness := 1, haste := true,
               permanentCard := true, sorcerySpeed := true, costR := 1 },
             { id := 3, zone := .battlefield, land := true, landColor := 2 }],
    life := 20 }

/-- the vigilant 2/2 attacks and stays untapped; the hasty 3/1 cast this turn attacks too. -/
theorem vigilance_haste :
    let g := turn5 gVH true [.tapA 3, .castM 2] [1, 2] [] []
    g.life2 = 15 ∧ g.objs.map (·.tapped) = [false, true, true] := by decide

/-! Hexproof: an opponent's spell can't target it (cast refused); the controller's own can. -/

def gHex : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := 2, toughness := 2, hexproof := true },
             { id := 2, zone := .hand, target := some 1, burn := 3, controller := 2 },
             { id := 3, zone := .hand, target := some 1, pump := 2 }],
    life := 20 }

theorem hexproof_targets :
    let g := passAll (playT gHex false 1 0 [⟨1, .castA 3⟩, ⟨1, .pass⟩, ⟨2, .castA 2⟩, ⟨2, .pass⟩]) 8
    g.objs.map (fun o => (o.zone, o.power)) = [(.battlefield, 4), (.hand, 0), (.graveyard, 0)] := by decide

-- testByToughnessTarget: Wild-Field Scarecrow 1/4 granted "attack despite defender, damage by
-- toughness" until EOT: deals 4 on turn 1; after cleanup the grant ends and it deals 1 (XMage:
-- Barony Vampire received 1 when the Scarecrow blocked on turn 2).
def gScare : Game := { objs := [{ id := 1, zone := .battlefield, creature := true, power := 1, toughness := 4, byToughEot := true }], life := 20 }
theorem by_toughness_eot :
    (combat gScare [1] []).life2 = 16 ∧ pw (cleanup gScare) 1 = 1 := by decide

-- XMage RemoveFromCombatTest.test_LeavesCombatIfNoLongerACreature (506.4): a land animated
-- only while Ambush Commander lives stops being a creature mid-combat -> deals no damage.
-- Modelled: an attack trigger burns the animator; the land's creature flag is dropped by hand.
theorem removed_from_combat :
    (combatAll { objs := [{ id := 1, zone := .battlefield, creature := true, power := 3, toughness := 3 }], life := 20 }
      [1] []).life2 = 17 ∧
    (dmgStepG { objs := [{ id := 1, zone := .battlefield, creature := false, power := 3, toughness := 3 }], life := 20 }
      ([1].filter fun i => (find { objs := [{ id := 1, zone := .battlefield, creature := false, power := 3, toughness := 3 }], life := 20 } i).any (·.creature)) [] (fun _ => true)).life2 = 20 := by decide

/-! "Becomes blocked" with no blocker (509.1h, 506.4; Trap Runner): the attacker stays
blocked though nothing blocks it, so it deals no combat damage unless it has trample, in
which case it assigns all its damage to the player (702.19e). Modelled as a block pair
from the absent id 0, added after the legality filter. -/
def combatBB (g : Game) (atk : List Nat) (blocks : List (Nat × Nat)) (forced : List Nat) : Game :=
  let (g1, ok) := declareAttackers g atk
  let g1 := passAll (attackTrigs g1 ok) 8
  let blocks := blocks.filter fun b => ok.contains b.2 &&
    (find g1 b.1).any fun o => exists' o && o.creature && !o.tapped
  let g1 := passAll (blockTrigs g1 blocks) 8
  let isC := fun i => (find g1 i).any (·.creature)
  let ok := ok.filter isC
  let blocks := (blocks.filter fun b => isC b.1 && isC b.2) ++
    ((forced.filter fun a => ok.contains a && (blockerOf blocks a).isNone).map fun a => (0, a))
  -- becomes-blocked triggers (509.3c, once per attacker), resolved before damage
  let blockedAtk := ok.filter fun a => blocks.any (·.2 == a)
  let g1 := passAll (blockedAtk.foldl (fun h a => (h.objs.filter fun s => s.zone == .battlefield && s.alphaPump > 0 &&
      (find h a).any (·.controller == s.controller)).foldl (fun h s =>
        let t : Obj := { id := nextId h, zone := .stack, isAbility := true, target := some a,
                         pump := s.alphaPump, controller := s.controller }
        { h with objs := h.objs ++ [t], stack := t.id :: h.stack }) h) g1) 8
  let g2 := dmgStepG g1 ok blocks (fun i => fs g1 i || ds g1 i)
  dmgStepG g2 ok blocks (fun i => !fs g1 i || ds g1 i)

-- XMage BecomesBlockedTest.testCantBeBlockedBecomesBlocked: Slither Blade 1/2 (can't be
-- blocked) becomes blocked: B stays at 20. A trampler in the same spot deals all 3.
theorem becomes_blocked :
    (combatBB { objs := [{ id := 1, zone := .battlefield, creature := true, power := 1, toughness := 2, unblockable := true }], life := 20 } [1] [] [1]).life2 = 20 ∧
    (combatBB { objs := [{ id := 1, zone := .battlefield, creature := true, power := 3, toughness := 3, trample := true }], life := 20 } [1] [] [1]).life2 = 17 ∧
    (combatBB { objs := [{ id := 1, zone := .battlefield, creature := true, power := 1, toughness := 2 }], life := 20 } [1] [] []).life2 = 19 := by decide

-- BecomesBlockedTest with Somberwald Alpha 3/2 (+1/+1 when one of yours becomes blocked):
-- Slither Blade forced blocked -> 2/3, B 20; Somberwald Dryad 2/2 -> 3/3, B 20.
def gAlpha (p t : Nat) : Game :=
  { objs := [{ id := 1, zone := .battlefield, creature := true, power := p, toughness := t },
             { id := 2, zone := .battlefield, creature := true, power := 3, toughness := 2, alphaPump := 1 }], life := 20 }
theorem becomes_blocked_alpha :
    (let g := combatBB (gAlpha 1 2) [1] [] [1]; g.life2 = 20 ∧ (find g 1).map (fun o => (o.power, o.toughness)) = some (2, 3)) ∧
    (let g := combatBB (gAlpha 2 2) [1] [] [1]; g.life2 = 20 ∧ (find g 1).map (fun o => (o.power, o.toughness)) = some (3, 3)) := by decide

-- XMage CanBlockMultipleCreaturesTest: Watcher in the Web 2/5 reach blocks up to 8.
-- Swine 6/6 trample, Ulrich 6/6, Wolf 3/3, Youths 4/3 attack; Watcher blocks all four: A 19
-- (only 1 tramples over); blocks only the first three: A 15. testCanOnlyBlockSingle: a plain
-- creature declared on two attackers keeps one block.
def gWatch (extra : Nat) : Game := { objs := [
  { id := 1, zone := .battlefield, creature := true, power := 6, toughness := 6, trample := true },
  { id := 2, zone := .battlefield, creature := true, power := 6, toughness := 6 },
  { id := 3, zone := .battlefield, creature := true, power := 3, toughness := 3 },
  { id := 4, zone := .battlefield, creature := true, power := 4, toughness := 3 },
  { id := 5, zone := .battlefield, creature := true, power := 2, toughness := 5, reach := true, controller := 2, extraBlocks := extra }], life := 20 }
theorem watcher_multi_block :
    (combatK (gWatch 7) [1,2,3,4] [(5,1),(5,2),(5,3),(5,4)]).life2 = 19 ∧
    (combatK (gWatch 7) [1,2,3,4] [(5,1),(5,2),(5,3)]).life2 = 15 ∧
    legalBlocks (gWatch 0) [(5,1),(5,2)] = [(5,1)] := by decide

-- XMage AttackBlockRestrictionsTest.underworldCerberusBlockedBy{One,Two,Three}: Cerberus 6/6
-- needs 3+ blockers. One or two Memnites: the block is illegal (XMage rejects it; here the
-- blocks are dropped). Three Memnites: all three die, Cerberus survives, life totals unchanged.
def memnite (i : Nat) : Obj := { id := i + 2, zone := .battlefield, creature := true, power := 1, toughness := 1, controller := 2 }
def cerb : Obj := { id := 1, zone := .battlefield, creature := true, power := 6, toughness := 6, minBlockers := 3 }
def gCerb (n : Nat) : Game := { objs := [cerb] ++ (List.range n).map memnite, life := 20 }
theorem cerberus_min_blockers :
    legalBlocksN (gCerb 1) [(2, 1)] = [] ∧
    legalBlocksN (gCerb 2) [(2, 1), (3, 1)] = [] ∧
    (let g := combatK (gCerb 3) [1] [(2, 1), (3, 1), (4, 1)]
     g.objs.map (·.zone) = [.battlefield, .graveyard, .graveyard, .graveyard] ∧ g.life = 20 ∧ g.life2 = 20) := by decide

-- XMage tromokratisBlockedByAll / NotBlockedByAll: Tromokratis 8/8 vs Grizzly Bears + Memnite
-- both blocking: both die, B 20. Add a tapped Hill Giant that can't block: no block is legal,
-- B takes 8 (12), Bears and Memnite live.
def tromo : Obj := { id := 1, zone := .battlefield, creature := true, power := 8, toughness := 8, blockAll := true }
def bearsB : Obj := { id := 2, zone := .battlefield, creature := true, power := 2, toughness := 2, controller := 2 }
def memB : Obj := { id := 3, zone := .battlefield, creature := true, power := 1, toughness := 1, controller := 2 }
def giantT : Obj := { id := 4, zone := .battlefield, creature := true, power := 3, toughness := 3, controller := 2, tapped := true }
def gTromo (giant : Bool) : Game :=
  { objs := [tromo, bearsB, memB] ++ (if giant then [giantT] else []), life := 20 }
theorem tromokratis_block_all :
    (let g := combatK (gTromo false) [1] [(2, 1), (3, 1)]
     g.life2 = 20 ∧ (g.objs.take 3).map (·.zone) = [.battlefield, .graveyard, .graveyard]) ∧
    (let g := combatK (gTromo true) [1] [(2, 1), (3, 1)]
     g.life2 = 12 ∧ (g.objs.take 3).map (·.zone) = [.battlefield, .battlefield, .battlefield]) := by decide

/-! Creatures put onto the battlefield attacking (506.3a, 508.4): they are attacking creatures
but were never declared, so they skip declaration restrictions and costs, don't tap for it
(they arrive tapped or not as the effect says), and don't trigger "whenever ~ attacks".
combatAll's body with `enter` appended to the attackers after declaration. -/
def combatEA (g : Game) (atk : List Nat) (blocks : List (Nat × Nat)) (enter : List Nat) : Game :=
  let (g1, ok) := declareAttackers g atk
  let g1 := passAll (attackTrigs g1 ok) 8
  let ok := ok ++ enter.filter fun a => (find g1 a).any fun o => exists' o && o.creature
  let blocks := blocks.filter fun b => ok.contains b.2 &&
    (find g1 b.1).any fun o => exists' o && o.creature && !o.tapped
  let g1 := passAll (blockTrigs g1 blocks) 8
  let isC := fun i => (find g1 i).any (·.creature)
  let ok := ok.filter isC
  let blocks := blocks.filter fun b => isC b.1 && isC b.2
  let g2 := dmgStepG g1 ok blocks (fun i => fs g1 i || ds g1 i)
  dmgStepG g2 ok blocks (fun i => !fs g1 i || ds g1 i)

-- test_LimitAndEnterAttacking_Crawlspace done properly: Kaalia 2/2 + Bears 2/2 declared
-- (Crawlspace's limit 2 met), Serra Angel 4/4 enters TAPPED and attacking: B 12; it would
-- fail declareAttackers (tapped), so the entering path is what makes it count.
def kaalia : Obj := { id := 1, zone := .battlefield, creature := true, power := 2, toughness := 2, flying := true }
def bearsK : Obj := { id := 2, zone := .battlefield, creature := true, power := 2, toughness := 2 }
def serra : Obj := { id := 3, zone := .battlefield, creature := true, power := 4, toughness := 4, flying := true, tapped := true }
theorem enter_attacking :
    (combatEA { objs := [kaalia, bearsK, serra], life := 20 } ([1, 2].take 2) [] [3]).life2 = 12 ∧
    (combatAll { objs := [kaalia, bearsK, serra], life := 20 } [1, 2, 3] []).life2 = 16 := by decide

/-- with nothing entering, the enter-attacking combat is exactly combatAll -/
theorem combatEA_nil (g : Game) (atk : List Nat) (blocks : List (Nat × Nat)) :
    combatEA g atk blocks [] = combatAll g atk blocks := by
  simp [combatEA, combatAll]

-- Champion of Lambholt and Bower Passage as statics in legalBlocksN (XMage
-- testChampionOfLambholt / testBowerPassage; standalone versions in Champion.lean)
def champS : Obj := { id := 1, zone := .battlefield, creature := true, power := 1, toughness := 1, counters := 1, champion := true }
def vanS : Obj := { id := 2, zone := .battlefield, creature := true, power := 2, toughness := 1 }
def arbS : Obj := { id := 3, zone := .battlefield, creature := true, power := 1, toughness := 1 }
def grifS : Obj := { id := 4, zone := .battlefield, creature := true, power := 3, toughness := 2, flying := true }
def wallS : Obj := { id := 5, zone := .battlefield, creature := true, power := 0, toughness := 4, flying := true, defender := true, controller := 2 }
def airS : Obj := { id := 6, zone := .battlefield, creature := true, power := 4, toughness := 4, flying := true, controller := 2 }
def llanS : Obj := { id := 7, zone := .battlefield, creature := true, power := 1, toughness := 1, controller := 2 }
def bowerS : Obj := { id := 8, zone := .battlefield, bower := true }
theorem champion_bower_static :
    (combatK { objs := [champS, vanS, arbS, grifS, wallS, airS, llanS], life := 20 } [2, 3, 4] [(5, 2), (7, 3), (6, 4)]).life2 = 17 ∧
    (combatK { objs := [vanS, arbS, grifS, wallS, airS, llanS, bowerS], life := 20 } [2, 3, 4] [(5, 2), (7, 3), (6, 4)]).life2 = 15 := by decide
