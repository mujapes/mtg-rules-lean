import CR.Window
-- part 1 of CR.SBA (lines 22-184 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.SB


structure Pl where
  life : Int
  poison : Nat
  drewEmpty : Bool
  lost : Bool
  prot : List Nat := []   -- 702.16 player protection: quality codes (Game.Qual.hits); 702.16d damage, 702.16b targets
  hexq : List Nat := []   -- 702.11 player hexproof (from quality; 0 = plain): opponents' spells/abilities can't target
  shroud : Bool := false  -- 702.18 player shroud: nothing can target the player
  cdm : List (Nat × Nat) := []   -- 903.10a/704.6c (R108): combat damage dealt to this player by each commander over the game: (commander key GO.cmdr, total)
  commanderDamageLoses : Bool := true -- 903.12h: disabled for Brawl
  sharesPoison : Bool := true -- 904.13c: Commander Archenemy uses individual poison
deriving DecidableEq, Repr

/-- 303.4a/702.5a: an enchant restriction beyond kind/types/subtypes, as a condition on the
CURRENT host (rechecked by 704.5m every SBA check): a small closed language over the host's
characteristics and status, closed under and/or/not -/
inductive HostP where
  | tt
  | anyType (m : Nat)        -- has one of the card types in mask m (CT bits)
  | sub (st : Nat)           -- has subtype st
  | youCtrl                  -- the Aura's controller controls it
  | tapped (b : Bool)        -- tapped / untapped
  | powLe (n : Int) | powGe (n : Int) | toughLe (n : Int) | toughGe (n : Int)
  | flag (k : Nat)           -- has keyword/status flag k (Flag.*)
  | counters (n : Nat)       -- has at least n +1/+1 counters
  | and (a b : HostP) | or (a b : HostP) | not (a : HostP)
deriving DecidableEq, Repr

/-- per-object designations (GAPS 134): not abilities and not copiable values (707.2), and
lost when the object changes zones (400.7: Perm.reborn clears them). Player designations
(monarch 726, initiative 727, city's blessing 702.131c) are not here: they belong to players/the game. -/
inductive Desig where
  | goaded (p : Nat)   -- 701.15b: goaded by player p (a set: 701.15d)
  | monstrous          -- 701.37b
  | renowned           -- 702.112b
  | suspected          -- 701.60
  | harnessed          -- 701.64 (Aetherdrift harness)
  | ringBearer         -- 701.54b: its controller's Ring-bearer
  | saddled            -- 702.171b
  | solved             -- 720.3b Case solved
  | sector (k : Nat)   -- 702.158b sector designation (alpha/beta/gamma)
  | other (k : Nat)    -- any further printed designation, by number
  | classLevel (n : Nat)   -- 717.2b (R17): "A level is a designation that any permanent can have"; not copiable
deriving DecidableEq, Repr

structure Perm where
  id : Nat
  ctrl : Nat
  tough : Int
  damage : Nat
  dt : Bool          -- dealt deathtouch damage since last check
  legend : Bool
  name : Nat
  pw : Bool := false          -- planeswalker
  loyalty : Nat := 0
  aura : Bool := false
  attached : Option Nat := none
  attachOK : Bool := true     -- what it is attached to satisfies its enchant restriction
  creatureOrBattle : Bool := false
  tapped : Bool := false
  power : Nat := 0
  worldTs : Option Nat := none   -- has had the world supertype since this time
  kw : Nat := 0                 -- flag bits (Flag.*): one field for all keywords/status flags
  sagaFinal : Option Nat := none   -- Saga with chapter abilities: final chapter number
  lore : Nat := 0
  chapterPending : Bool := false   -- source of an ability that triggered and has not left the stack (704.5s chapters, 704.5v Siege)
  plus : Nat := 0             -- plus-one counters
  minus : Nat := 0            -- minus-one counters
  capped : Nat := 0           -- 704.5r counters of the kind its ability limits
  cap : Option Nat := none    -- 704.5r "can't have more than N"
  ts : Nat := 0               -- 613.7 timestamp (new on entering 613.7d, on attaching 613.7e/701.3c)
  kwc : Nat := 0              -- 122.1b keyword counters present (same bit numbers as kw)
  siege : Bool := false       -- 310.11 Siege battle
  battleNS : Bool := false    -- 310.1/122.1g (R85, GAPS 349): a battle that is not a Siege (card type battle without the Siege subtype)
  role : Bool := false        -- 303.7 (R36): an Aura with the subtype Role (card data); 303.7a/704.5z: of one player's Roles on one permanent only the newest (613.7 timestamp) stays
  defense : Nat := 0          -- 310.4 defense counters
  loyP : Option Nat := none    -- 306.5b printed loyalty (none = card data gives none; counters kept)
  defP : Option Nat := none    -- 310.4b printed defense
  enchK : Nat := 0             -- 303.4a/702.5 enchant restriction: 0 permanent, 1 creature, 2 planeswalker, 3 battle, 4 player
  attachedPl : Option Nat := none   -- 303.4 an Aura with enchant player: the player it enchants
  reconf : Bool := false       -- 702.151 reconfigure (301.5c exception)
  ctype : Nat := 0             -- 205.2a card types (CT.* bits; creature/planeswalker/battle read from their fields)
  subs : List Nat := []        -- 205.3 subtypes (ids from the CR 205.3g-n lists)
  enchP : HostP := .tt         -- 303.4a: further enchant restriction on the current host
  tyP : Option (Nat × Bool × List Nat) := none   -- 613.1d base for layer 4: printed (or token-defining, 111.4) card types, creature?, subtypes; none = card data by name
  des : List Desig := []       -- GAPS 134: designations (not copiable, cleared on zone change)
  color : Nat := 0             -- 105.2/202.2 colour bits (Col.*): printed = mana cost symbols + colour indicator (printedColor); layer 5 changes via Game.ceffs
  bctl : Option Nat := none    -- 613.1b/110.2: base controller (who put it onto the battlefield) under the layer-2 control effects; none = ctrl is the base
  kwp : List (Nat × Nat) := []  -- 702.1c, GAPS 137: parameterised keyword instances (keyword bit, parameter: landwalk type, protection quality, ward cost, ...), copiable like kw
  ctrs : List Nat := []     -- 122.1 counters of kinds with no field of their own, one entry per counter (kind code CK.*): 122.1c shield, 122.1d stun, 122.1h finality, ...
  sup : Nat := 0             -- 205.4a supertypes other than legendary/world (Sup.* bits: basic, snow, ongoing); R20
  pk : Option Nat := none    -- 707.2/613.2 (copiable printed values): the object whose printed P/T this record's copiable values carry (a copy effect writes the source's key); none = its own id
  cpt : Option (Int × Int) := none   -- 707.2/613.2b/708.2a: a P/T SET as a copiable value (face-down profile, a copy exception "except it is N/N", 707.9b); wins over pk
deriving DecidableEq, Repr

/-- 122.1d stun counter (kind code in Perm.ctrs) -/
def CK.stun : Nat := 0
/-- 122.1c shield counter -/
def CK.shield : Nat := 1
/-- 122.1h finality counter -/
def CK.finality : Nat := 2

/-- 205.4a supertype bits of Perm.sup (legendary and world have their own fields) -/
def Sup.basic : Nat := 0
def Sup.snow : Nat := 1
def Sup.ongoing : Nat := 2
/-- 711/702.87 level counter (R17; 717.4: not a Class level, which is SB.Desig.classLevel) -/
def CK.level : Nat := 3
/-- 122.1b keyword counters (R17): kind code kwBase + b for the keyword with flag bit b (Flag.*) -/
def CK.kwBase : Nat := 100
def CK.kw (b : Nat) : Nat := CK.kwBase + b

/- flag bit numbers. Adding a keyword adds a number, not a record field (keeps proofs over
Perm from slowing as rules grow; same layout as the ARM64 engine). -/
/-- 302.6: not under its controller's control since their most recent turn began -/
def Flag.sick : Nat := 0
/-- 702.20 vigilance -/
def Flag.vigil : Nat := 1
/-- 702.10 haste -/
def Flag.haste : Nat := 2
/-- 702.19 trample -/
def Flag.trample : Nat := 3
/-- 702.2 deathtouch (as a keyword; `dt` = dealt deathtouch damage) -/
def Flag.deathtouch : Nat := 4
/-- 702.7 first strike -/
def Flag.firstStrike : Nat := 5
/-- 702.4 double strike -/
def Flag.doubleStrike : Nat := 6
/-- 702.12 indestructible: not destroyed by lethal damage or deathtouch (704.5g/h); 704.5f still applies -/
def Flag.indestr : Nat := 7
/-- 702.3 defender: can't attack -/
def Flag.defender : Nat := 8
/-- 702.9 flying, 702.17 reach, 702.28 shadow, 702.31 horsemanship, 702.36 fear, 702.13 intimidate,
702.118 skulk, 702.111 menace, "can't be blocked" (evasion family, read by Evasion via GameInfo) -/
def Flag.flying : Nat := 9
def Flag.reach : Nat := 10
def Flag.shadow : Nat := 11
def Flag.horse : Nat := 12
def Flag.fear : Nat := 13
def Flag.intim : Nat := 14
def Flag.skulk : Nat := 15
def Flag.menace : Nat := 16
def Flag.unbl : Nat := 17
/-- 702.122a/611.2: "becomes a creature until end of turn" (crew): the object is a creature only
because of an effect that ends in the cleanup step (514.2) or when it leaves (400.7) -/
def Flag.eotCre : Nat := 18

/-- `kw` is the layered ability set (613.1f): printed + granted + keyword counters (122.1b),
    folded in by Gm.refreshK, so a layer-6 'loses all abilities' removes counter keywords too -/
@[simp] def Perm.has (p : Perm) (k : Nat) : Bool := p.kw.testBit k

/-- "This creature can't block" as a status bit (701.60c, 702.xx defenders-style restrictions) -/
def Flag.cantBlock : Nat := 22

/-- 702.80 wither (was 18, clashing with eotCre) -/
def Flag.wither : Nat := 23
/-- 702.90 infect -/
def Flag.infect : Nat := 19
/-- 702.15 lifelink -/
def Flag.lifelink : Nat := 20
/-- 702.22 banding -/
def Flag.banding : Nat := 21

/-- 702.14 landwalk, 702.16 protection, 702.21 ward: keyword ids of parameterised instances
(Perm.kwp first component; the parameter is a quality code, Game.Qual.hits, or the ward cost) -/
def Flag.landwalk : Nat := 24
def Flag.protection : Nat := 25
def Flag.ward : Nat := 26
/-- 702.11 hexproof (parameter = quality code, Game.Qual.hits; 0 = plain hexproof, 702.11d 'from X'),
702.18 shroud (parameter ignored): parameterised instances like protection -/
def Flag.hexproof : Nat := 27
def Flag.shroud : Nat := 28
/-- 702.85 cascade: parameterised instance (parameter unused); each instance on a spell triggers
separately when it is cast (702.85b) -/
def Flag.cascade : Nat := 29

/-- 105.1 the five colours as bits of Perm.color -/
def Col.white : Nat := 0
def Col.blue : Nat := 1
def Col.black : Nat := 2
def Col.red : Nat := 3
def Col.green : Nat := 4

/-- 202.2 + 204: an object's printed colour = the colours of the coloured mana symbols in its
mana cost (each symbol a colour mask; hybrid symbols carry two bits, generic/colourless 0)
together with its colour indicator, if any. -/
def printedColor (syms : List Nat) (ind : Option Nat) : Nat :=
  syms.foldl (· ||| ·) (ind.getD 0)

/-- R85 (GAPS 349): with no non-Siege battle flag the battle test is the old Siege test -/
@[simp] theorem Perm.battle_default (o : Perm) (h : o.battleNS = false) : (o.siege || o.battleNS) = o.siege := by
  simp [h]

end CR.SB
