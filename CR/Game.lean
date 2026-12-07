import CR.SBA
import CR.Layers
import CR.Events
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

structure GO where
  zone  : Zone
  token : Bool := false
  copy  : Bool := false      -- a copy of a spell (or of a card), 704.5e
  owner : Nat := 0           -- 108.3 owner (800.4a); control is p.ctrl
  p     : Perm
  dz    : Zone := .graveyard -- 614.6: where it goes if it would die (replacement, e.g. exile instead)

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

def onBf (o : GO) : Bool := o.zone == .battlefield

/-! ## 613.1b layer 2: control, read live from Game.ctleffs -/

/-- 611.2: a duration still running in g (.eot ones are removed by cleanupG, 514.2) -/
def DDur.on (g : Game) : DDur → Bool
  | .while c => c g.objs g.pls
  | _ => true

/-- a player who is still in the game: owns some object (control can only go to such a player;
own modelling guard, see HOLES-FILLED: it also keeps every controller a seat) -/
def ctlIn (g : Game) (pl : Nat) : Bool := g.objs.any (fun x => x.owner == pl)

/-- base controller: who put it onto the battlefield (110.2), before control effects -/
def baseCtl (o : GO) : Nat := o.p.bctl.getD o.p.ctrl

/-- 613.1b + 613.7: o's controller = the newest control effect on o that still runs (and names a
player in the game), else its base controller -/
def ctlLive (g : Game) (o : GO) : Nat :=
  match (g.ctleffs.filter (fun e => e.1 == o.p.id && DDur.on g e.2.2 && ctlIn g e.2.1)).getLast? with
  | some e => e.2.1
  | none => if ctlIn g (baseCtl o) then baseCtl o else o.p.ctrl

/-- layer 2 written into a permanent (base remembered first) -/
def ctlO (g : Game) (o : GO) : GO :=
  if o.zone == .battlefield then
    let p' : Perm := { o.p with bctl := some (baseCtl o), ctrl := ctlLive g o }
    -- 302.6: a new controller has not controlled it continuously since its turn began
    { o with p := if ctlLive g o == o.p.ctrl then p' else p'.setF SB.Flag.sick }
  else o

/-- recompute layer 2 for every permanent -/
def setCtl (g : Game) : Game := { g with objs := g.objs.map (ctlO g) }

/-- 611.2a/b: a layer-6 effect still applies: "for as long as" holds (eot ones are removed by cleanupG) -/
def KE.alive (g : Game) (k : KE) : Bool :=
  match k.dur with
  | .while c => c g.objs g.pls
  | _ => true

/-- 701.60c: the designation grants of o (SB.Desig.grants, the one table) as one layer-6 effect,
with the object's timestamp. THE single definition (layer 6 in GameAbil and the loop's kw6 use it) -/
def desEff (o : GO) : List (CEff Nat) :=
  if o.p.desKw == 0 then [] else [⟨.ability, o.p.ts, 0, (· ||| o.p.desKw)⟩]

/-- the layer-6 effects of the game that apply to o now -/
def kwEffsOf (g : Game) (o : GO) : List (CEff Nat) :=
  (g.kweffs.filter (fun k => k.id == o.p.id && k.alive g)).map (·.e)

/-- 613.1f layer 6 NOW, as the loop reads it (blocking, combat damage steps): the stored keyword
bits (printed + counters) with the designation grants and the game's live layer-6 effects on o
applied in timestamp order (613.7). Recomputed at every read, so nothing goes stale -/
def kw6 (g : Game) (o : GO) : Nat := chars o.p.kw (desEff o ++ kwEffsOf g o)

/-- GAPS 137, 702.1c: a layer-6 effect acting on the parameterised keyword list, ordered exactly
like its flag part (same layer, timestamp, text position) -/
def KE.pEff (k : KE) : CEff (List (Nat × Nat)) := ⟨k.e.layer, k.e.ts, k.e.pos, k.p⟩

def kwPEffsOf (g : Game) (o : GO) : List (CEff (List (Nat × Nat))) :=
  (g.kweffs.filter (fun k => k.id == o.p.id && k.alive g)).map KE.pEff

/-- 613.1f layer 6 NOW for parameterised keywords (landwalk types, protection qualities, ward
costs): computed alongside kw6 from the same effects. Designation grants carry no parameters -/
def kwP6 (g : Game) (o : GO) : List (Nat × Nat) := chars o.p.kwp (kwPEffsOf g o)

/-- 613.1e layer 5 NOW: the printed/copied colour, then every colour effect on s in timestamp
order ("becomes" sets, "is also" adds). Recomputed at every read -/
def colNow (g : Game) (s : SB.Perm) : Nat :=
  g.ceffs.foldl (fun c e => if e.1 == s.id then (if e.2.1 then e.2.2.1 else c ||| e.2.2.1) else c) s.color

/-- 105.4: how many of the five colours a colour value has -/
def nCol (c : Nat) : Nat := (List.range 5).countP fun i => c.testBit i

/-- 702.16a/702.14a: THE quality-matching function. A quality code q (the parameter of a
protection or landwalk instance) names a class of objects by their current characteristics:
q % 8 = 0 everything (702.16j), 1 card type q/8 (Perm.hasType), 2 subtype q/8 (landwalk types,
creature types), 3 controlled by player q/8 (702.16k), 4 named q/8, 5 colour q/8 (colNow,
layer 5), 6 colourless, 7 multicoloured (q/8 = 0) / monocoloured (q/8 ≠ 0) (105.4). Every protection/landwalk check in the loop reads only this. -/
def Qual.hits (g : Game) (q : Nat) (s : SB.Perm) : Bool :=
  match q % 8 with
  | 0 => true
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

/-- 702.16: player pl has protection from a quality source s has -/
def protPl (g : Game) (pl : Nat) (s : SB.Perm) : Bool :=
  ((g.pls[pl]?).map (·.prot)).getD [] |>.any fun q => Qual.hits g q s

/-- 702.11 player hexproof from a quality source s has (live, like Pl.prot) -/
def hexPl (g : Game) (pl : Nat) (s : SB.Perm) : Bool :=
  ((g.pls[pl]?).map (·.hexq)).getD [] |>.any fun q => Qual.hits g q s

/-- 702.18 player shroud -/
def shroudPl (g : Game) (pl : Nat) : Bool := ((g.pls[pl]?).map (·.shroud)).getD false

/-- 702.21a ward triggers as stack keys (object id, wardRaw sid k): the ward of an object for
the targeting spell/ability sid with cost k. Ward keys are even (triggered) and above every card
ability index (an object has fewer than wardN printed abilities; costs below wardN - 1); cost wardN - 1 marks "paid" -/
def wardN : Nat := 1024
def wardRaw (sid k : Nat) : Nat := 2 * (wardN + sid * wardN + k) + 2
def wardKey (sid k : Nat) : Nat := wardRaw sid (min k (wardN - 2))
/-- 701.6a/702.21a: the entry a ward trigger names, as one number (injective, no cap): a target
event carries (sid, ix) with ix = 0 for a spell (sid = its unique object id) and ix = u + 1 for an
ability entry with unique entry id u (113.7a: each ability on the stack is its own object) -/
def ecode (y : Nat × Nat) : Nat := if y.2 = 0 then 2 * y.1 else 2 * (y.2 - 1) + 1
def isWard (x : Nat × Nat) : Bool := x.2 % 2 == 0 && 2 * wardN + 2 ≤ x.2
/-- 702.85a cascade triggers as stack keys (spell id, cascKey): odd (no activated ability has an
index of wardN or more), so neither a spell (0), a printed trigger (even) nor a ward key -/
def cascKey : Nat := 2 * wardN + 1
def isCasc (x : Nat × Nat) : Bool := x.2 == cascKey
/-- 702.85b: the cascade instances an object has now (layer 6, kwP6) -/
def cascN (g : Game) (o : GO) : Nat := ((kwP6 g o).filter fun v => v.1 == SB.Flag.cascade).length
def wardSid (x : Nat × Nat) : Nat := ((x.2 - 2) / 2 - wardN) / wardN
def wardCostOf (x : Nat × Nat) : Nat := ((x.2 - 2) / 2 - wardN) % wardN
/-- the entry a ward trigger counters: (spell id, 0) or (ability entry id, 1) -/
def wardTgt (x : Nat × Nat) : Nat × Nat := if wardSid x % 2 = 0 then (wardSid x / 2, 0) else (wardSid x / 2, 1)

/-- the object with id i anywhere in the game -/
def objById (g : Game) (i : Nat) : Option GO := g.objs.find? fun o => o.p.id == i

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
  | .while c => c g.objs g.pls
  | .eot => g.cleanups == d.tag   -- 514.2: over once a cleanup has happened since it was created
  | _ => true

/-- 603.7c: a resolving delayed trigger with stack key y may act on object i only if every
reference it made to i still finds i in the expected zone (else it does nothing to it) -/
def refOk (g : Game) (y : Nat × Nat) (i : Nat) : Bool :=
  g.drefs.all (fun r => !(r.1 == y && r.2.1 == i) || g.objs.any (fun x => x.p.id == i && x.zone == r.2.2))

/-- 702.16c, read by 704.5m/n: the host (id t) has protection (live) from the attachment (id a) -/
def shieldAtt (g : Game) (t a : Nat) : Bool :=
  match objById g t, objById g a with
  | some h, some x => protFrom g h x.p
  | _, _ => false

/-- 702.16c/e for a player host: player pl has protection (Pl.prot) from the attachment (id a) -/
def shieldPlAtt (g : Game) (pl a : Nat) : Bool :=
  match objById g a with
  | some x => protPl g pl x.p
  | none => false

def bfView (g : Game) : G := { pls := g.pls, bf := (g.objs.filter onBf).map (·.p), keep := g.keep, shield := shieldAtt g, shieldPl := shieldPlAtt g }

/-- 704.5d / 704.5e -/
def ceases (o : GO) : Bool :=
  (o.token && o.zone != .battlefield) || (o.copy && o.zone != .stack && o.zone != .battlefield)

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

/-- 400.3 + 108.3: whose zone an object is in. On the battlefield and the stack: its controller;
anywhere else (hand, library, graveyard, exile, command): its owner -/
def holderOf (o : GO) : Nat := if o.zone == .battlefield || o.zone == .stack then o.p.ctrl else o.owner

@[simp] theorem zctl_stack_bf (o : GO) (h : o.zone = .stack) : zctl o .battlefield = o.p.ctrl := by simp [zctl, h]
@[simp] theorem zctl_gy (o : GO) : zctl o .graveyard = o.owner := rfl
@[simp] theorem zctl_exile (o : GO) : zctl o .exile = o.owner := rfl
@[simp] theorem zctl_hand (o : GO) : zctl o .hand = o.owner := rfl
@[simp] theorem zctl_library (o : GO) : zctl o .library = o.owner := rfl

@[simp] theorem deathZ_ne_bf (z : Zone) : (deathZ z == .battlefield) = false := by cases z <;> rfl
@[simp] theorem deathZ_ne_bf' (z : Zone) : (deathZ z = .battlefield) = False := by cases z <;> simp [deathZ]
@[simp] theorem deathZ_ne_stack (z : Zone) : (deathZ z = .stack) = False := by cases z <;> simp [deathZ]
@[simp] theorem deathZ_ne_stack' (z : Zone) : (deathZ z == .stack) = false := by cases z <;> rfl

/-- per-object SBA result: `none` = ceases to exist. -/
def act (V : G) (o : GO) : Option GO :=
  if onBf o then
    if dies V o.p then some { o with zone := deathZ o.dz, p := ({ o.p with ctrl := o.owner }).reborn }
    else some { o with p := fixP V o.p }
  else if ceases o then none else some o

def applies (g : Game) : Bool := SB.applies (bfView g) || g.objs.any ceases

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
        ({ o' with p := { o'.p with id := f } } :: r.1, .zone o.p.id f o.zone o'.zone :: r.2.1, r.2.2)

def step (g : Game) : Game :=
  if applies g then
    let r := run (bfView g) g.fresh g.objs
    { g with pls := g.pls.map (fun p => if loses p then { p with lost := true } else p), objs := r.1, fresh := r.2.2, sevs := g.sevs ++ r.2.1 }   -- every other field (effects, phasing, face-down, choices) is kept
  else g

/-! ## measure -/

def m (o : GO) : Nat := (if onBf o then 2 * w o.p else 0) + (if ceases o then 1 else 0)
def M (l : List GO) : Nat := (l.map m).sum
def mo : Option GO → Nat | none => 0 | some o => m o

def μ (g : Game) : Nat := M g.objs + (g.pls.filter fun p => !p.lost).length

theorem w_pos (p : Perm) : 1 ≤ w p := by unfold w; omega

theorem act_le (V : G) (o : GO) : mo (act V o) ≤ m o := by
  unfold act; by_cases hb : onBf o = true
  · rw [if_pos hb]; split
    · have := w_pos o.p; have hz : o.zone = .battlefield := by simpa [onBf] using hb
      simp [mo, m, onBf, ceases, hz]; split <;> omega
    · have := w_fix V o.p; have hz : o.zone = .battlefield := by simpa [onBf] using hb
      simp [mo, m, onBf, ceases, hz]; omega
  · rw [if_neg hb]; split
    · simp [mo]
    · simp [mo]

/-- strict decrease for every object that an SBA touches. -/
theorem act_lt (V : G) (o : GO)
    (h : (onBf o && (dies V o.p || chg V o.p)) || ceases o = true) : mo (act V o) < m o := by
  unfold act; by_cases hb : onBf o = true
  · rw [if_pos hb]
    have hc : ceases o = false := by simp [onBf] at hb; simp [ceases, hb]
    have hw := w_pos o.p
    split
    · rename_i hd; simp only [mo, m]; simp [onBf] at hb ⊢; simp [hb, ceases]; split <;> omega
    · rename_i hd
      have hch : chg V o.p = true := by simp_all
      have := w_fix_lt V o.p hch
      simp only [mo, m]; simp [onBf] at hb ⊢; simp [hb, ceases]; omega
  · rw [if_neg hb]
    have hc : ceases o = true := by simp_all
    rw [if_pos hc]; simp [mo, m, hc]

theorem M_le (V : G) : ∀ l : List GO, M (l.filterMap (act V)) ≤ M l
  | [] => by simp [M]
  | o :: os => by
    have h1 := act_le V o; have h2 := M_le V os
    simp only [List.filterMap_cons]
    cases ha : act V o with
    | none => simp [ha, mo] at h1; simp [M] at *; omega
    | some o' => simp [ha, mo] at h1; simp [M] at *; omega

theorem M_lt (V : G) : ∀ l : List GO,
    l.any (fun o => (onBf o && (dies V o.p || chg V o.p)) || ceases o) = true →
    M (l.filterMap (act V)) < M l
  | [], h => by simp at h
  | o :: os, h => by
    have h1 := act_le V o; have h2 := M_le V os
    simp only [List.filterMap_cons]
    by_cases ho : ((onBf o && (dies V o.p || chg V o.p)) || ceases o) = true
    · have := act_lt V o ho
      cases ha : act V o with
      | none => simp [ha, mo] at this; simp [M] at *; omega
      | some o' => simp [ha, mo] at this; simp [M] at *; omega
    · have h' : os.any (fun o => (onBf o && (dies V o.p || chg V o.p)) || ceases o) = true := by
        simp only [List.any_cons, Bool.or_eq_true] at h; rcases h with h | h
        · exact absurd (by simp only [Bool.or_eq_true]; exact h) ho
        · exact h
      have := M_lt V os h'
      cases ha : act V o with
      | none => simp [ha, mo] at h1; simp [M] at *; omega
      | some o' => simp [ha, mo] at h1; simp [M] at *; omega

theorem m_id (o : GO) (i : Nat) : m { o with p := { o.p with id := i } } = m o := by
  simp [m, onBf, ceases, w]

theorem M_run (V : G) : ∀ (f : Nat) (l : List GO), M (run V f l).1 = M (l.filterMap (act V))
  | _, [] => by simp [run]
  | f, o :: os => by
    simp only [run, List.filterMap_cons]
    cases act V o with
    | none => exact M_run V f os
    | some o' =>
      simp only; split
      · simp [M] at *; have := M_run V f os; simp [M] at this; omega
      · have := M_run V (f+1) os; have := m_id o' f; simp [M] at *; omega

theorem dec (g : Game) (h : applies g = true) : μ (step g) < μ g := by
  unfold μ step; rw [if_pos h]; simp only; rw [M_run]
  have l1 := live_le g.pls
  have m1 := M_le (bfView g) g.objs
  unfold applies SB.applies at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((hp | hd) | hc) | hz
  · have := live_lt g.pls hp; omega
  · obtain ⟨q, hq, hdq⟩ := List.any_eq_true.mp hd
    simp only [bfView, List.mem_map, List.mem_filter] at hq; obtain ⟨o, ⟨ho, hob⟩, rfl⟩ := hq
    have := M_lt (bfView g) g.objs (List.any_eq_true.mpr ⟨o, ho, by simp [hob, hdq]⟩); omega
  · obtain ⟨q, hq, hcq⟩ := List.any_eq_true.mp hc
    simp only [bfView, List.mem_map, List.mem_filter] at hq; obtain ⟨o, ⟨ho, hob⟩, rfl⟩ := hq
    have := M_lt (bfView g) g.objs (List.any_eq_true.mpr ⟨o, ho, by simp [hob, hcq]⟩); omega
  · obtain ⟨o, ho, hco⟩ := List.any_eq_true.mp hz
    have := M_lt (bfView g) g.objs (List.any_eq_true.mpr ⟨o, ho, by simp [hco]⟩); omega

def sys : SBASys Game where
  sba := step
  applies := applies
  μ := μ
  dec := dec
  idle := fun g h => by unfold step; rw [if_neg (by simp [h])]

/-- 704.5d/e after the loop: no token outside the battlefield, no spell copy outside the
stack, and the battlefield view satisfies every SBA.lean conclusion. -/
theorem settled (g : Game) :
    (sbaFix sys g).objs.all (fun o => !ceases o) = true ∧ SB.applies (bfView (sbaFix sys g)) = false := by
  have := sbaFix_done sys g
  simp only [sys, applies, Bool.or_eq_false_iff] at this
  refine ⟨?_, this.1⟩
  simp only [List.all_eq_true, Bool.not_eq_true']
  intro o ho; simpa using List.any_eq_false.mp this.2 o ho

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
