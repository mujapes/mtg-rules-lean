import CR.Window
/-!
# CR 704.5 — the state-based actions themselves, as an `SBASys` (Window.lean)

* 704.5a life ≤ 0 loses   * 704.5b drew from empty library loses   * 704.5c 10+ poison loses
* 704.5f toughness ≤ 0 dies   * 704.5g lethal damage dies   * 704.5h deathtouch damage dies
* 704.5i planeswalker with loyalty 0   * 704.5m Aura attached to nothing, to something gone,
         or to something illegal goes to the graveyard
* 704.5r counters over an ability's limit N: all but N removed (cap_settled)
* 704.5q plus-one and minus-one counters annihilate (measure counts counters too)
* 704.5n/p Equipment on illegal permanent, creature/battle attached: unattach (stays)
* 704.5k world rule: all worlds except the newest go; a tie for newest = all tied go
* 704.5s Saga at or past its final chapter, no chapter ability pending: sacrificed
* 704.5j legend rule: same name + same controller -> all but one go to the graveyard
* 704.3  all applicable SBAs happen simultaneously, then check again
Legend rule choice (704.5j "that player chooses"): G.keep ranks the legends; the lowest
(keep, id) stays. Any choice is a ranking (choose k: keep k = 0, others 1); default = lowest id.
Instance proves termination (measure: permanents + players still in the game), so
Window.sbaFix applies to the real 704 list.
-/
namespace CR.SB

structure Pl where
  life : Int
  poison : Nat
  drewEmpty : Bool
  lost : Bool
  prot : List Nat := []   -- 702.16 player protection: quality codes (Game.Qual.hits); 702.16d damage, 702.16b targets
  hexq : List Nat := []   -- 702.11 player hexproof (from quality; 0 = plain): opponents' spells/abilities can't target
  shroud : Bool := false  -- 702.18 player shroud: nothing can target the player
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
deriving DecidableEq, Repr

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

@[simp] def Perm.setF (p : Perm) (k : Nat) : Perm := { p with kw := p.kw ||| 2 ^ k }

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

/-- 400.4a: instants and sorceries can never be on the battlefield -/
def Perm.nonperm (h : Perm) : Bool := h.ctype.testBit CT.instant || h.ctype.testBit CT.sorcery

/-- 205.2a: permanent h has card type t -/
def Perm.hasType (h : Perm) (t : Nat) : Bool :=
  if t == CT.creature then h.isCreature
  else if t == CT.planeswalker then h.pw
  else if t == CT.battle then h.siege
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
  | 3 => h.siege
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
  ((({ p with damage := 0, dt := false, tapped := false, plus := 0, minus := 0, capped := 0, kwc := 0, lore := 0,
                chapterPending := false, attached := none, attachedPl := none, des := [], bctl := none,
                creatureOrBattle := p.creatureOrBattle && !p.kw.testBit Flag.eotCre } : Perm).clrF Flag.eotCre).setF Flag.sick).printed

structure G where
  pls : List Pl
  bf  : List Perm
  keep : Nat → Nat := fun _ => 0   -- 704.5j choice: among same-name legends the lowest (keep, id) stays
  shield : Nat → Nat → Bool := fun _ _ => false   -- 702.16c: host id has protection from attachment id (Game.bfView reads live kwP6)
  shieldPl : Nat → Nat → Bool := fun _ _ => false -- 702.16c/e: player seat has protection from attachment id (an Aura enchanting a player; Game.bfView reads Pl.prot)

/-- 704.5j order: `a` is kept in preference to `b` -/
def before (g : G) (a b : Perm) : Bool :=
  decide (g.keep a.id < g.keep b.id) || (g.keep a.id == g.keep b.id && decide (a.id < b.id))

def loses (p : Pl) : Bool := !p.lost && (decide (p.life ≤ 0) || p.drewEmpty || decide (10 ≤ p.poison))


/-- 310.11a/310.12a: player c has an opponent still in the game (a legal protector for c's Siege) -/
def hasOpp (g : G) (c : Nat) : Bool :=
  (List.range g.pls.length).any fun i => i != c && (g.pls[i]?).any fun p => !p.lost

def dies (g : G) (o : Perm) : Bool :=
  (o.isCreature && (decide (o.tough ≤ 0) || (decide (0 < o.tough) && (decide (o.tough ≤ o.damage) || o.dt) && !o.has Flag.indestr))) ||   -- 704.5f/g/h creatures only
  (o.legend && g.bf.any fun o' => o'.legend && o'.name == o.name && o'.ctrl == o.ctrl && before g o' o) ||
  (match o.worldTs with                                                  -- 704.5k
    | none => false
    | some t => g.bf.any fun x => x.id != o.id && (match x.worldTs with | some u => decide (t ≤ u) | none => false)) ||
  (match o.sagaFinal with                                                -- 704.5s
    | none => false
    | some f => decide (f ≤ o.lore) && !o.chapterPending) ||
  (o.pw && o.loyalty == 0) ||                                             -- 704.5i
  (o.siege && o.defense == 0 && !o.chapterPending) ||                     -- 704.5v (pending trigger source stays)
  (o.siege && !hasOpp g o.ctrl) ||                                         -- 310.11/704.5w: no legal protector exists
  (o.aura && (match o.attached with                                       -- 704.5m, 303.4c/d
    | none => (match o.attachedPl with
        | none => true
        | some q => o.enchK != 4 || !((g.pls[q]?).any fun p => !p.lost) || g.shieldPl q o.id)
    | some t => t == o.id || !o.attachOK || g.shield t o.id || o.enchK == 4 || !(g.bf.any fun x => x.id == t && hostA o x)))

def both (o : Perm) : Bool := decide (0 < o.plus) && decide (0 < o.minus)

/-- 704.5q: remove N of each, N = the smaller count. -/
def annihilate (o : Perm) : Perm :=
  { o with plus := o.plus - min o.plus o.minus, minus := o.minus - min o.plus o.minus }

def present (g : G) (t : Nat) : Bool := g.bf.any fun x => x.id == t

/-- 704.5n Equipment/Fortification on an illegal permanent, 704.5p creature or battle
 attached to something: becomes unattached, stays on the battlefield. (Auras: 704.5m.) -/
def unatt (g : G) (o : Perm) : Bool :=
  !o.aura && (match o.attached with
    | none => false
    | some t => t == o.id || !o.attachOK || g.shield t o.id || o.creatureOrBattle || !present g t)   -- 301.5c: not itself

/-- 704.5r: more counters of the limited kind than its limit -/
def over (o : Perm) : Bool := match o.cap with | some n => decide (n < o.capped) | none => false

def chg (g : G) (o : Perm) : Bool := both o || unatt g o || over o

def fixP (g : G) (o : Perm) : Perm :=
  let o1 := { annihilate o with capped := match o.cap with | some n => min n o.capped | none => o.capped }
  -- 702.151b: a reconfigure permanent (always a creature card) is a creature again once unattached
  if unatt g o then { o1 with attached := none, creatureOrBattle := o1.creatureOrBattle || o1.reconf } else o1

def applies (g : G) : Bool := g.pls.any loses || g.bf.any (dies g) || g.bf.any (chg g)

/-- 704.3: everything at once. -/
def step (g : G) : G :=
  if applies g then
    { pls := g.pls.map fun p => if loses p then { p with lost := true } else p,
      bf := (g.bf.filter fun o => !dies g o).map (fixP g) }
  else g

def w (o : Perm) : Nat := 1 + o.plus + o.minus + o.capped + (if o.attached.isSome then 1 else 0)
def W (l : List Perm) : Nat := (l.map w).sum

theorem W_filter_le (l : List Perm) (q : Perm → Bool) : W (l.filter q) ≤ W l := by
  induction l with
  | nil => simp [W]
  | cons x xs ih => simp only [List.filter_cons]; split <;> simp_all [W] <;> omega

theorem W_filter_lt (l : List Perm) (q : Perm → Bool) (h : l.any (fun x => !q x) = true) : W (l.filter q) < W l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    have := W_filter_le xs q
    simp only [List.filter_cons]; by_cases hx : q x = true
    · have : xs.any (fun x => !q x) = true := by simp_all
      have := ih this; simp_all [W, w]
    · simp [hx, W, w] at *; omega

theorem w_fix (g : G) (o : Perm) : w (fixP g o) ≤ w o := by
  unfold fixP; by_cases hu : unatt g o = true
  · rw [if_pos hu]; unfold annihilate w; cases o.cap <;> cases o.attached <;> (try simp) <;> omega
  · rw [if_neg hu]; unfold annihilate w; cases o.cap <;> cases o.attached <;> (try simp) <;> omega

theorem w_fix_lt (g : G) (o : Perm) (h : chg g o = true) : w (fixP g o) < w o := by
  unfold chg at h; unfold fixP
  by_cases hu : unatt g o = true
  · rw [if_pos hu]; unfold unatt at hu; unfold annihilate w
    cases ha : o.attached <;> cases hc : o.cap <;> simp_all <;> omega
  · rw [if_neg hu]
    by_cases hb : both o = true
    · unfold annihilate w; simp only [both, Bool.and_eq_true, decide_eq_true_eq] at hb
      cases o.attached <;> cases o.cap <;> (try simp) <;> omega
    · have ho : over o = true := by simp_all
      unfold over at ho; unfold annihilate w
      cases hc : o.cap <;> simp_all <;> cases o.attached <;> (try simp) <;> omega

theorem W_map_le (g : G) (l : List Perm) : W (l.map (fixP g)) ≤ W l := by
  induction l with
  | nil => simp [W]
  | cons x xs ih => have := w_fix g x; simp_all [W]; omega

theorem W_map_lt (g : G) (l : List Perm) (h : l.any (chg g) = true) : W (l.map (fixP g)) < W l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    have h1 := w_fix g x; have h2 := W_map_le g xs
    by_cases hx : chg g x = true
    · have := w_fix_lt g x hx; simp [W] at *; omega
    · have : xs.any (chg g) = true := by simp_all
      have := ih this; simp [W] at *; omega

def μ (g : G) : Nat := W g.bf + (g.pls.filter fun p => !p.lost).length

theorem filter_lt {β} (l : List β) (q : β → Bool) (h : l.any (fun x => !q x) = true) :
    (l.filter q).length < l.length := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.filter_cons]
    by_cases hx : q x = true
    · simp only [hx, if_true, List.length_cons]
      have : xs.any (fun x => !q x) = true := by simp_all
      have := ih this; omega
    · simp only [hx]; simp
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem live_le (ps : List Pl) :
    ((ps.map fun p => if loses p then { p with lost := true } else p).filter fun p => !p.lost).length
      ≤ (ps.filter fun p => !p.lost).length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases hl : loses p = true
    · simp only [hl, if_true]
      have : p.lost = false := by simp [loses] at hl; exact hl.1
      simp [this]; omega
    · simp only [hl]; simp; cases hp : p.lost <;> simp [hp] <;> omega

theorem live_lt (ps : List Pl) (h : ps.any loses = true) :
    ((ps.map fun p => if loses p then { p with lost := true } else p).filter fun p => !p.lost).length
      < (ps.filter fun p => !p.lost).length := by
  induction ps with
  | nil => simp at h
  | cons p ps ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases hl : loses p = true
    · simp only [hl, if_true]
      have : p.lost = false := by simp [loses] at hl; exact hl.1
      simp [this]; have := live_le ps; omega
    · simp only [hl]
      have h' : ps.any loses = true := by simp_all
      have := ih h'; simp; cases hp : p.lost <;> simp [hp] <;> omega

theorem dec (g : G) (h : applies g = true) : μ (step g) < μ g := by
  unfold μ step; rw [if_pos h]; simp only
  unfold applies at h
  have m1 := W_map_le g (g.bf.filter fun o => !dies g o)
  have f1 := W_filter_le g.bf (fun o => !dies g o)
  have l1 := live_le g.pls
  rcases Bool.or_eq_true _ _ |>.mp h with h | hc
  · rcases Bool.or_eq_true _ _ |>.mp h with hp | hb
    · have := live_lt g.pls hp; omega
    · have := W_filter_lt g.bf (fun o => !dies g o) (by simpa using hb); omega
  · by_cases hd : g.bf.any (dies g) = true
    · have := W_filter_lt g.bf (fun o => !dies g o) (by simpa using hd); omega
    · obtain ⟨o, ho, hb'⟩ := List.any_eq_true.mp hc
      have hk : (g.bf.filter fun o => !dies g o).any (chg g) = true :=
        List.any_eq_true.mpr ⟨o, List.mem_filter.mpr ⟨ho, by simp at hd; simp [hd o ho]⟩, hb'⟩
      have := W_map_lt g _ hk; omega

def sys : SBASys G where
  sba := step
  applies := applies
  μ := μ
  dec := dec
  idle := fun g h => by unfold step; rw [if_neg (by simp [h])]

/-! ## Consequences for every game state -/

/-- after the SBA loop, no player should still lose and no permanent should still die. -/
theorem settled (g : G) :
    (sbaFix sys g).pls.all (fun p => !loses p) = true ∧ (sbaFix sys g).bf.all (fun o => !dies (sbaFix sys g) o) = true := by
  have := sbaFix_done sys g
  simp only [sys, applies, Bool.or_eq_false_iff] at this
  simp only [List.all_eq_true, Bool.not_eq_true']
  constructor
  · intro p hp; simpa using List.any_eq_false.mp this.1.1 p hp
  · intro o ho; simpa [sys] using List.any_eq_false.mp this.1.2 o ho

/-- 704.5j: after the loop, one player controls at most one legend of each name
(any two distinct ones: the one not preferred by the player's choice `keep` would die). -/
theorem legend_unique (g : G) (a b : Perm) (ha : a ∈ (sbaFix sys g).bf) (hb : b ∈ (sbaFix sys g).bf)
    (la : a.legend = true) (lb : b.legend = true) (hn : a.name = b.name) (hc : a.ctrl = b.ctrl) :
    before (sbaFix sys g) a b = false := by
  rw [← Bool.not_eq_true]
  intro hlt
  have := (List.all_eq_true.mp (settled g).2) b hb
  have hd : dies (sbaFix sys g) b = true := by
    unfold dies; have : (sbaFix sys g).bf.any (fun o' => o'.legend && o'.name == b.name && o'.ctrl == b.ctrl && before (sbaFix sys g) o' b) = true :=
      List.any_eq_true.mpr ⟨a, ha, by simp [la, hn, hc, hlt]⟩
    simp [lb, this]
  simp [hd] at this

/-- 704.5q: after the loop no permanent has both plus and minus counters. -/
theorem counters_settled (g : G) : ∀ o ∈ (sbaFix sys g).bf, both o = false := by
  have := sbaFix_done sys g
  simp only [sys, applies, Bool.or_eq_false_iff] at this
  intro o ho; have := List.any_eq_false.mp this.2 o ho; simp [chg] at this; simp [this.1]

/-- 704.5n/p: after the loop no Equipment, Fortification, creature or battle is attached illegally. -/
theorem attach_settled (g : G) : ∀ o ∈ (sbaFix sys g).bf, unatt (sbaFix sys g) o = false := by
  have := sbaFix_done sys g
  simp only [sys, applies, Bool.or_eq_false_iff] at this
  intro o ho; have := List.any_eq_false.mp this.2 o ho; simp only [chg, Bool.or_eq_true, not_or, Bool.not_eq_true] at this; exact this.1.2

/-- 704.5r: after the loop no permanent has more counters of a limited kind than its limit. -/
theorem cap_settled (g : G) : ∀ o ∈ (sbaFix sys g).bf, over o = false := by
  have := sbaFix_done sys g
  simp only [sys, applies, Bool.or_eq_false_iff] at this
  intro o ho; have := List.any_eq_false.mp this.2 o ho; simp only [chg, Bool.or_eq_true, not_or, Bool.not_eq_true] at this; exact this.2

/-- 704.5k: after the loop at most one world permanent remains. -/
theorem world_unique (g : G) (a b : Perm) (ha : a ∈ (sbaFix sys g).bf) (hb : b ∈ (sbaFix sys g).bf)
    (hne : a.id ≠ b.id) (ta tb : Nat) (wa : a.worldTs = some ta) (wb : b.worldTs = some tb) : False := by
  have da := (List.all_eq_true.mp (settled g).2) a ha
  have db := (List.all_eq_true.mp (settled g).2) b hb
  rcases Nat.le_total ta tb with h | h
  · have : dies (sbaFix sys g) a = true := by
      unfold dies; rw [wa]; simp only
      have : (sbaFix sys g).bf.any (fun x => x.id != a.id && (match x.worldTs with | some u => decide (ta ≤ u) | none => false)) = true :=
        List.any_eq_true.mpr ⟨b, hb, by simp [wb, h, Ne.symm hne]⟩
      simp [this]
    simp [this] at da
  · have : dies (sbaFix sys g) b = true := by
      unfold dies; rw [wb]; simp only
      have : (sbaFix sys g).bf.any (fun x => x.id != b.id && (match x.worldTs with | some u => decide (tb ≤ u) | none => false)) = true :=
        List.any_eq_true.mpr ⟨a, ha, by simp [wa, h, hne]⟩
      simp [this]
    simp [this] at db

/-- 702.12b: lethal damage and deathtouch never kill an indestructible creature with
positive toughness (other SBA reasons — legend, world, Saga, loyalty, Siege, Aura — are untouched). -/
theorem indestr_survives_damage (g : G) (o : Perm) (hi : o.has Flag.indestr = true) (ht : 0 < o.tough)
    (hrest : (o.legend && g.bf.any fun o' => o'.legend && o'.name == o.name && o'.ctrl == o.ctrl && before g o' o) = false)
    (hw : o.worldTs = none) (hs : o.sagaFinal = none) (hp : o.pw = false) (ha : o.aura = false)
    (hb : o.siege = false) :
    dies g o = false := by
  have : ¬ o.tough ≤ 0 := by omega
  simp only [Perm.has] at hi
  simp [dies, hi, this, hw, hs, hp, ha, ht, hb] at hrest ⊢; exact hrest

/-- 704.5f overrides indestructible: a creature with toughness 0 or less still goes. -/
theorem indestr_zero_dies (g : G) (o : Perm) (hc : o.isCreature = true) (ht : o.tough ≤ 0) : dies g o = true := by
  simp [dies, hc, ht]

/-- 704.5f/g are creature rules: a noncreature permanent (land, artifact, enchantment,
planeswalker, battle) never dies for its toughness or damage, whatever those fields hold -/
theorem noncreature_no_tough_death (g : G) (o : Perm) (hc : o.isCreature = false)
    (hrest : (o.legend && g.bf.any fun o' => o'.legend && o'.name == o.name && o'.ctrl == o.ctrl && before g o' o) = false)
    (hw : o.worldTs = none) (hs : o.sagaFinal = none) (hp : o.pw = false) (ha : o.aura = false)
    (hb : o.siege = false) : dies g o = false := by
  simp [dies, hc, hw, hs, hp, ha, hb] at hrest ⊢; exact hrest

end CR.SB
