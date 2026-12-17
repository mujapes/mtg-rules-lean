import CR.Window
import CR.SBAP1
-- part 2 of CR.SBA (lines 185-302 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.SB

/-- EVERY flag bit, in one place: a new flag is defined above AND added here; `Flag.distinct`
then refuses to compile if two flags share a bit (the old wither/eotCre clash on 18) -/
def Flag.all : List Nat :=
  [Flag.sick, Flag.vigil, Flag.haste, Flag.trample, Flag.deathtouch, Flag.firstStrike, Flag.doubleStrike,
   Flag.indestr, Flag.defender, Flag.flying, Flag.reach, Flag.shadow, Flag.horse, Flag.fear, Flag.intim,
   Flag.skulk, Flag.menace, Flag.unbl, Flag.eotCre, Flag.infect, Flag.lifelink, Flag.banding,
   Flag.cantBlock, Flag.wither, Flag.landwalk, Flag.protection, Flag.ward,
   Flag.hexproof, Flag.shroud, Flag.cascade]

theorem Flag.distinct : Flag.all.Nodup := by decide
/-- all fit the 32 keyword-counter bits (GameAbil.ctrEffs) -/
theorem Flag.lt32 : Flag.all.all (· < 32) = true := by decide

/-- GAPS 131 / 701.60c: abilities a designation gives its permanent while it has it (keyword bits).
Rule data, one row per designation; designations with no rules meaning (701.37b, 702.112b,
701.64b, 702.171b, 720.3b) grant nothing. -/
def Desig.grants : Desig → Nat
  | .suspected => 2 ^ Flag.menace ||| 2 ^ Flag.cantBlock
  | _ => 0

/-- all designation grants of p -/
def Perm.desKw (p : Perm) : Nat := p.des.foldl (fun a d => a ||| d.grants) 0

/-- has ability/status k: from its layered keyword set or from a designation it has -/
def Perm.hasD (p : Perm) (k : Nat) : Bool := p.has k || p.desKw.testBit k
/-- 306.5b/310.4b: an object entering a new zone (400.7) carries its printed loyalty and defense
as its loyalty/defense counters; damage and effects from its old life are gone -/
@[simp] def Perm.printed (p : Perm) : Perm := { p with loyalty := p.loyP.getD p.loyalty, defense := p.defP.getD p.defense }

/-- 201.2a (R20): two objects have the same name only if both have a name and it is the same;
an object with no name (code 0, 201.4) never has the same name as anything (used by 704.5j) -/
def sameNm (a b : Nat) : Bool := a != 0 && a == b

/-- 201.3: compare a nonempty name through the configured equivalence table. -/
def sameNmVia (representative : Nat → Nat) (a b : Nat) : Bool :=
  a != 0 && b != 0 && representative a == representative b

@[simp] theorem sameNmVia_id (a b : Nat) : sameNmVia id a b = sameNm a b := by
  by_cases h : a = b
  · subst b
    simp [sameNmVia, sameNm]
  · have different : (a == b) = false := by simpa using h
    simp [sameNmVia, sameNm, different]

@[simp] def Perm.setF (p : Perm) (k : Nat) : Perm := { p with kw := p.kw ||| 2 ^ k }

/-- The Ring adds legendary to its bearer as a continuous effect.
The printed supertype remains in `legend` for copiable values. -/
def Perm.isLegendary (p : Perm) : Bool := p.legend || p.des.contains .ringBearer

@[simp] theorem Perm.isLegendary_of_printed (p : Perm) (h : p.legend = true) :
    p.isLegendary = true := by unfold Perm.isLegendary; rw [h]; rfl

@[simp] theorem Perm.isLegendary_of_bearer (p : Perm) (h : p.des.contains .ringBearer = true) :
    p.isLegendary = true := by unfold Perm.isLegendary; rw [h, Bool.or_true]

/-- 302: a creature. In this model a battle is a Siege (310.11), so a creature-or-battle that is
not a Siege is a creature -/
def Perm.isCreature (o : Perm) : Bool := o.creatureOrBattle && !o.siege

/-! 205.2a card types as bit numbers of `Perm.ctype`. Creature, planeswalker and battle are read
from the fields the rules already use for them (isCreature, pw, siege) so the two never disagree. -/
def CT.artifact : Nat := 0
def CT.battle : Nat := 1
def CT.creature : Nat := 2
def CT.enchantment : Nat := 3
def CT.kindred : Nat := 4
def CT.land : Nat := 5
def CT.planeswalker : Nat := 6
def CT.instant : Nat := 7
def CT.sorcery : Nat := 8
/-- 205.2a/311-315 (R86, GAPS 312): the nontraditional card types, as further `Perm.ctype` bits -/
def CT.plane : Nat := 9
def CT.phenomenon : Nat := 10
def CT.scheme : Nat := 11
def CT.vanguard : Nat := 12
def CT.conspiracy : Nat := 13
def CT.dungeon : Nat := 14

/-- Card types whose objects normally remain in the command zone. -/
def Perm.nontrad (h : Perm) : Bool :=
  h.ctype.testBit CT.plane || h.ctype.testBit CT.phenomenon || h.ctype.testBit CT.scheme ||
  h.ctype.testBit CT.vanguard || h.ctype.testBit CT.conspiracy || h.ctype.testBit CT.dungeon


/-- 400.4a: instants and sorceries can never be on the battlefield -/
def Perm.nonperm (h : Perm) : Bool := h.ctype.testBit CT.instant || h.ctype.testBit CT.sorcery

/-- 205.2a: permanent h has card type t -/
def Perm.hasType (h : Perm) (t : Nat) : Bool :=
  if t == CT.creature then h.isCreature
  else if t == CT.planeswalker then h.pw
  else if t == CT.battle then (h.siege || h.battleNS)
  else h.ctype.testBit t

/-- h has at least one of the card types in bit mask m -/
def Perm.anyType (h : Perm) (m : Nat) : Bool := (List.range 7).any fun t => m.testBit t && h.hasType t

/-- 303.4a/702.5a enchant restriction code: "enchant [one of the types in mask m] [you control]".
m = 0 means any permanent. Codes 0-4 are the older kinds (4 = enchant player). -/
def enchR (m : Nat) (you : Bool) : Nat := 2 * m + you.toNat + 5

/-- 205.3/303.4a: "enchant [subtype st]" (e.g. enchant Forest), optionally also a type mask m < 1024 -/
def enchRS (m st : Nat) (you : Bool) : Nat := enchR (m + 1024 * (st + 1)) you

/-- 303.4a: the general restriction on host h, for an Aura controlled by c -/
def HostP.eval (c : Nat) (h : Perm) : HostP → Bool
  | .tt => true
  | .anyType m => h.anyType m
  | .sub st => h.subs.contains st
  | .youCtrl => h.ctrl == c
  | .tapped b => h.tapped == b
  | .powLe n => decide ((h.power : Int) ≤ n) | .powGe n => decide (n ≤ (h.power : Int))
  | .toughLe n => decide (h.tough ≤ n) | .toughGe n => decide (n ≤ h.tough)
  | .flag k => h.kw.testBit k
  | .counters n => decide (n ≤ h.plus)
  | .and a b => a.eval c h && b.eval c h
  | .or a b => a.eval c h || b.eval c h
  | .not a => !a.eval c h

/-- 303.4a: does permanent h satisfy enchant restriction k of an Aura controlled by c
(players: kind 4, never a permanent) -/
def hostOK (k c : Nat) (h : Perm) : Bool :=
  match k with
  | 0 => true
  | 1 => h.isCreature
  | 2 => h.pw
  | 3 => (h.siege || h.battleNS)
  | 4 => false
  | r + 5 => ((r / 2 % 1024 == 0 || h.anyType (r / 2 % 1024)) && (r / 2 / 1024 == 0 || h.subs.contains (r / 2 / 1024 - 1)))
             && (r % 2 == 0 || h.ctrl == c)

/-- 303.4a/704.5m: Aura a may enchant permanent h now: its kind restriction and its general one -/
def hostA (a h : Perm) : Bool := hostOK a.enchK a.ctrl h && a.enchP.eval a.ctrl h

@[simp] def Perm.clrF (p : Perm) (k : Nat) : Perm := { p with kw := if p.kw.testBit k then p.kw ^^^ 2 ^ k else p.kw }

/-- 400.7: the new object an object becomes when it changes zones: no damage, no counters of any
kind, untapped, unattached, summoning-sick, printed loyalty/defense (306.5b/310.4b); effects
from its old life end (an until-end-of-turn creature status, Flag.eotCre) -/
@[simp] def Perm.reborn (p : Perm) : Perm :=
  ((({ p with damage := 0, dt := false, tapped := false, plus := 0, minus := 0, capped := 0, kwc := 0, lore := 0, ctrs := [],
                chapterPending := false, attached := none, attachedPl := none, des := [], bctl := none,
                creatureOrBattle := p.creatureOrBattle && !p.kw.testBit Flag.eotCre } : Perm).clrF Flag.eotCre).setF Flag.sick).printed

structure G where
  pls : List Pl
  bf  : List Perm
  keep : Nat → Nat := fun _ => 0   -- 704.5j choice: among same-name legends the lowest (keep, id) stays
  shield : Nat → Nat → Bool := fun _ _ => false   -- 702.16c: host id has protection from attachment id (Game.bfView reads live kwP6)
  shieldPl : Nat → Nat → Bool := fun _ _ => false -- 702.16c/e: player seat has protection from attachment id (an Aura enchanting a player; Game.bfView reads Pl.prot)
  turn : Nat := 0   -- W1b (701.19a, 514.2): the current turn tag (Game.cleanups), so a regeneration shield made this turn replaces destruction by 704.5g/h (Game.act)
  nodest : Nat → Bool := fun _ => false   -- R7 (614.17/701.8, 704.5g/h): the destruction of permanent i would be replaced by nothing (Game.bfView reads the game's rows through the one step ReplGame.replG): lethal damage does not kill it
  dout : Nat → Nat := fun _ => 0   -- R7 (614-616 on 704): what the one step makes of permanent i's SBA event (Game.sbaE): 0 as written, 1 regenerated by its shield (701.19a), 2 regenerated by a row, 3 a shield counter removed instead (122.1c), 10 + zone code: put into that zone instead (614.6)
  atkB : List Nat := []   -- R12 (310.11): the battles being attacked (Game.atkB)
  partDest : Nat → Option Nat := fun _ => none   -- W1b (713.8/731.3): where permanent i went when it left the battlefield (zone code, Gm.zcode), read by the components of a melded/merged permanent (GO.partOf)
  team : Nat → Nat := id   -- 102.3: seats on the same team share this identifier
  nameClass : Nat → Nat := id  -- 201.3: canonical code of an interchangeable name
  worldInRange : Nat → Perm → Bool := fun _ _ => true  -- 801.12: other world permanent is in range
  pendingCastCopies : List Nat := []  -- 608.2g: offers still waiting in the casting window

/-- 704.5j order: `a` is kept in preference to `b` -/
def before (g : G) (a b : Perm) : Bool :=
  decide (g.keep a.id < g.keep b.id) || (g.keep a.id == g.keep b.id && decide (a.id < b.id))

end CR.SB
