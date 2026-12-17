import CR.GameEff
import CR.VisibilityCore
/-!
# Triggers on the combined game state (603.2, 603.6a, 603.10a) — SBA deaths trigger

Same machinery as Triggers.lean, on `Game`/`Event`: card abilities are data patterns;
leaves-the-battlefield events look back to the state before the action.
Main theorem (all states, all cards): a permanent put into the graveyard by a
state-based action triggers its own leaves-the-battlefield abilities ("when this dies"),
even though the object no longer exists afterwards.
-/
namespace CR.Gm
open CR.SB

abbrev GPat := GO → Event → Bool

/-- 122.7: a batch of counters crosses the threshold once, even when
several counters are placed at the same time. -/
def nthCounterOn (object : Nat) (kind : Int) (threshold : Nat) : Event → Bool
  | .ext tag [id, k, before, after] =>
    tag == counterPlacementEventTag && id == (object : Int) && k == kind &&
      decide (before < (threshold : Int) ∧ (threshold : Int) ≤ after)
  | _ => false

def nthCounterOnSelf (kind : Int) (threshold : Nat) : GPat :=
  fun source => nthCounterOn source.p.id kind threshold

theorem nthCounter_crosses (id before amount threshold : Nat) (kind : Int) :
    nthCounterOn id kind threshold (counterPlacementEvent id kind before amount) = true ↔
      before < threshold ∧ threshold ≤ before + amount := by
  simp [nthCounterOn, counterPlacementEvent] <;> omega

/-- A successful primitive addition exposes the kind and its threshold
crossing to the ordinary trigger collector. -/
theorem primCounter_crosses (source : Nat) (g : Game) (id kind amount threshold : Nat)
    (nonzero : amount ≠ 0) (live : present g id = true) :
    let event := namedCounterPlacement g id kind amount
    event ∈ (prim source g (.ctr id kind amount)).evs ∧
      (nthCounterOn id kind threshold event = true ↔
        ctrsAt g id kind < threshold ∧ threshold ≤ ctrsAt g id kind + amount) := by
  refine ⟨?_, nthCounter_crosses _ _ _ _ _⟩
  simp [prim, nonzero, live]


/-- 603.10a (R23, GAPS 318): zones visible to all players (400.2); an object leaving one of them for a
hand or library "that all players can see" looks back (face-down exile is not separated: OWN CALL R23-2) -/
def publicZ : Zone → Bool
  | .battlefield | .graveyard | .stack | .exile | .command | .ante => true
  | _ => false

/-- 603.10a: leaves-the-battlefield (incl. sacrifice), a card leaving a graveyard, and a visible object
put into a hand or library look back in time; R24 (GAPS 318): so do phasing out (603.10b), becoming
unattached (603.10c), losing control (603.10d), being countered (603.10e), losing the game (603.10f) and
planeswalking away (603.10g) -/
def looksBack : Event → Bool
  | .zone _ _ frm to => frm == .battlefield || frm == .graveyard || ((to == .hand || to == .library) && publicZ frm)
  | .phasedOut _ | .unattached _ _ | .ctlLost _ _ | .countered _ | .lost _ | .planeswalkAway _ => true
  | _ => false

def lookIn (pre post : Game) (e : Event) : Game := if looksBack e then pre else post

/-- 702.21a: ward, built into the loop from live kwP6: when a permanent becomes the target of a
spell or ability sid an opponent controls (115.10 event), each ward instance triggers -/
def wardFires (g : Game) (e : Event) : List (Waiting (Nat × Nat)) :=
  match e with
  | .target sid t c ix => g.objs.flatMap fun o =>
      if onBf o && o.p.id == t && c != o.p.ctrl && combatSeatInRange g o.p.ctrl c then (wardCosts g o).map fun k => ⟨o.p.ctrl, (o.p.id, wardKey (ecode (sid, ix)) k)⟩ else []
  | _ => []

/-- 702.85a/b: cascade, built into the loop from live kwP6: when a spell is cast (601.2a: it moves
to the stack from another zone), each cascade instance it has triggers separately -/
def cascFires (g : Game) (e : Event) : List (Waiting (Nat × Nat)) :=
  match e with
  | .zone _ n fr .stack => if fr == .stack then [] else g.objs.flatMap fun o =>
      if o.zone == .stack && o.p.id == n then List.replicate (cascN g o) ⟨o.p.ctrl, (o.p.id, cascKey)⟩ else []
  | _ => []

/-- W3 (113.6k, 603.3a, 108.4a): who controls a triggered ability of o: the controller of a
permanent or a spell, the owner of a card in any other zone -/
def trigCtl (o : GO) : Nat := if o.zone == .battlefield || o.zone == .stack then o.p.ctrl else o.owner

private def triggerObjectInRange (g : Game) (source : GO) (id : Nat) : Bool :=
  id == source.p.id ||
    (objById g id).any (fun subject =>
      if onBf subject then battlefieldPermanentInRange g (trigCtl source) subject.p
      else combatSeatInRange g (trigCtl source) (trigCtl subject))

private def triggerDamageObjectInRange (g : Game) (source : GO) (dealer : Nat) : Bool :=
  dealer == source.p.id ||
    (ReplGame.damageObjectController g dealer).any (combatSeatInRange g (trigCtl source))

/-- Rows registered by the Planechase configuration. -/
def planeswalkingRowTag : Nat := 105

/-- 801.18: planes and phenomena in the supported multiplayer
Planechase variants observe trigger events across the table. -/
def planarTriggerExempt (g : Game) (source : GO) : Bool :=
  decide (2 < g.pls.length) && !isGrandMelee g && !(g.ext planeswalkingRowTag).isEmpty &&
    source.zone == .command &&
    (source.p.hasType SB.CT.plane || source.p.hasType SB.CT.phenomenon)

/-- Command-zone record shared by the supplementary decks. -/
abbrev faceUpCommandTag : Nat := 71

/-- Only a face-up plane or phenomenon supplies command-zone static
abilities. Deck cards remain inactive even if their printed face is known. -/
def faceUpPlanarSource (g : Game) (source : GO) : Bool :=
  source.zone == .command && !downNow g source.p.id &&
    (source.p.hasType SB.CT.plane || source.p.hasType SB.CT.phenomenon) &&
    (g.ext faceUpCommandTag).any fun
      | 0 :: _ :: ids => ids.contains (Int.ofNat source.p.id)
      | _ => false

/-- 801.7/801.7a: inspect the participants in each supported event in the
observation chosen by 603.10. A combined block event includes both creatures. -/
def triggerEventInRange (g : Game) (source : GO) (event : Event) : Bool :=
  if planarTriggerExempt g source || (combatRange g (trigCtl source)).isNone then true
  else
    match event with
    | .blocks blocker attacker =>
      triggerObjectInRange g source blocker && triggerObjectInRange g source attacker
    | .blocksAny blocker => triggerObjectInRange g source blocker
    | .becomesBlocked attacker | .unblocked attacker =>
      triggerObjectInRange g source attacker
    | .tap object _ | .ctr object _ | .created object | .phasedOut object | .countered object
    | .attacks object | .ctlLost object _ =>
      triggerObjectInRange g source object
    | .cast spell _ player => spell == source.p.id || combatSeatInRange g (trigCtl source) player
    | .lifeChg player _ | .playerAttacks player | .lost player
    | .planeswalkAway player | .roll player _ _ _ | .airbend player =>
      combatSeatInRange g (trigCtl source) player
    | .attacksAlone _ player => combatSeatInRange g (trigCtl source) player
    | .creatureAttacksTarget attacker _ (.pl player) =>
      triggerObjectInRange g source attacker && combatSeatInRange g (trigCtl source) player
    | .creatureAttacksTarget attacker _ (.pw target) | .creatureAttacksTarget attacker _ (.battle target) =>
      triggerObjectInRange g source attacker && triggerObjectInRange g source target
    | .targetAttacked (.pl player) => combatSeatInRange g (trigCtl source) player
    | .targetAttacked (.pw target) | .targetAttacked (.battle target) => triggerObjectInRange g source target
    | .dmgObj dealer recipient _ =>
      triggerDamageObjectInRange g source dealer && triggerDamageObjectInRange g source recipient
    | .unattached attachment host =>
      triggerObjectInRange g source attachment && triggerObjectInRange g source host
    | .dmgPl dealer recipient _ _ =>
      triggerDamageObjectInRange g source dealer && combatSeatInRange g (trigCtl source) recipient
    | .target _ recipient player _ =>
      triggerObjectInRange g source recipient && combatSeatInRange g (trigCtl source) player
    | .targetPl _ recipient player _ | .playerAttacksPlayer player recipient | .gift player recipient =>
      combatSeatInRange g (trigCtl source) player && combatSeatInRange g (trigCtl source) recipient
    | .zone old new _ _ =>
      let first := if looksBack event then old else new
      let alternate := if looksBack event then new else old
      if (objById g first).isSome then triggerObjectInRange g source first
      else triggerObjectInRange g source first || triggerObjectInRange g source alternate
    | .ext 7095 [target, _] | .ext 7096 [target] | .ext 7310 [target] =>
      decide (0 ≤ target) && triggerObjectInRange g source target.toNat
    | .ext 7096 [target, actor] =>
      decide (0 ≤ target ∧ 0 ≤ actor) && triggerObjectInRange g source target.toNat &&
        combatSeatInRange g (trigCtl source) actor.toNat
    | _ => true

theorem planar_trigger_events_unrestricted (g : Game) (source : GO) (event : Event)
    (exempt : planarTriggerExempt g source = true) :
    triggerEventInRange g source event = true := by
  simp [triggerEventInRange, exempt]

@[simp] theorem self_blocks_summary_in_range (g : Game) (source : GO) :
    triggerEventInRange g source (.becomesBlocked source.p.id) = true := by
  simp [triggerEventInRange, triggerObjectInRange]

@[simp] theorem own_death_in_range (g : Game) (source : GO) (new : Nat) :
    triggerEventInRange g source (.zone source.p.id new .battlefield .graveyard) = true := by
  simp [triggerEventInRange, looksBack, triggerObjectInRange]

/-- 805.4d: a row whose text refers to the individual taking a shared step
tests the representative's event and the events for each other live teammate. -/
def ktEvents (g : Game) (t : KT) (e : Event) : List Event :=
  match e with
  | .begin step active =>
    if t.perPlayerBegin && teamTurns g then
      e :: ((mates g active).filter fun pl => pl != active && seatAllowed g active pl).map (.begin step)
    else [e]
  | _ => [e]

theorem ktEvents_self (g : Game) (t : KT) (e : Event) : e ∈ ktEvents g t e := by
  cases e <;> simp [ktEvents]
  split <;> simp

theorem ktEvents_single (g : Game) (t : KT) (e : Event) (h : t.perPlayerBegin = false) :
    ktEvents g t e = [e] := by
  cases e <;> simp [ktEvents, h]

theorem ktEvents_live_teammate (g : Game) (t : KT) (step active pl : Nat)
    (hs : teamTurns g = true) (ht : t.perPlayerBegin = true)
    (hm : pl ∈ mates g active) (hl : (g.pls[pl]?).any (fun player => !player.lost) = true) :
    Event.begin step pl ∈ ktEvents g t (.begin step active) := by
  by_cases he : pl = active
  · subst pl
    exact ktEvents_self g t _
  · have hteam : teamOf g pl = teamOf g active := by
      exact beq_iff_eq.mp (List.mem_filter.mp hm).2
    have ha := seatAllowed_teammate g active pl hs hteam.symm hl
    simp [ktEvents, hs, ht, hm, he, ha]

/-- The Siege subtype supplies this ability independently of printed
keyword data. This flag is reserved for the engine's defeat row. -/
def siegeDefeatFlag : Nat := 262

def ktInstances (g : Game) (o : GO) (t : KT) : List (Nat × Nat) :=
  let keywords := kwP6 g o
  if t.flag == siegeDefeatFlag && onBf o && o.p.siege &&
      (UNow.uNow g.tbase g o o.p.id).abP.isSome && !keywords.contains (siegeDefeatFlag, 0) then
    keywords ++ [(siegeDefeatFlag, 0)]
  else keywords

theorem ktInstances_of_other_flag (g : Game) (o : GO) (t : KT)
    (other : t.flag ≠ siegeDefeatFlag) : ktInstances g o t = kwP6 g o := by
  simp [ktInstances, other]

theorem ktInstances_contains (g : Game) (o : GO) (t : KT) (v : Nat × Nat)
    (present : v ∈ kwP6 g o) : v ∈ ktInstances g o t := by
  unfold ktInstances
  dsimp only
  split
  · exact List.mem_append_left _ present
  · exact present

def madnessExiledEventTag : Nat := 70235

/-- Only the chosen madness instance triggers. Identical instances
share the chosen cost encoding, so keep one match for that event. -/
def ktEventInstances (g : Game) (e : Event) (o : GO) (t : KT) : List (Nat × Nat) :=
  let instances := (ktInstances g o t).filter (fun v => v.1 == t.flag)
  match e with
  | .ext tag [_, flag, _] =>
    if tag == madnessExiledEventTag && flag == Int.ofNat t.flag then instances.eraseDups
    else instances
  | _ => instances

theorem mem_ktEventInstances (g : Game) (e : Event) (o : GO) (t : KT) (v : Nat × Nat) :
    v ∈ ktEventInstances g e o t ↔ v ∈ ktInstances g o t ∧ v.1 == t.flag := by
  unfold ktEventInstances
  split <;> (try split) <;> simp [List.mem_filter]

def ktChunk (g : Game) (e : Event) (o : GO) (j : Nat) (t : KT) : List (Waiting (Nat × Nat)) :=
  let events := (ktEvents g t e).filter (triggerEventInRange g o)
  let view := g.view
  let ctrl := trigCtl o
  (ktEventInstances g e o t).flatMap fun v =>
    events.filterMap fun ev => (t.pat view o v.2 ev).map fun x => ⟨ctrl, (o.p.id, kwKey j v.2 ctrl x)⟩

/-- The object's face is publicly known on the board this trigger
observes. Individual permissions to look do not reveal it to everyone. -/
def triggerFacePublic (g : Game) (o : GO) : Bool :=
  publicZ o.zone || g.rvl.contains (o.p.id, none) || Visibility.forecastVisible g o ||
    Visibility.topVisible g (o.owner + 1) o

/-- W3 (702.1, 603.2, "each instance triggers separately"): the triggered keywords on one event. For
every object face up (708.2a) and every row j of the keyword table g.kwT whose zone the object is
in, each instance (flag, parameter) of that keyword in the object's live list (kwP6, layer 6:
printed, copied, granted or lost) produces a trigger for each matching event from ktEvents, under trigCtl o,
with stack key (o's id, kwKey j parameter controller subject) -/
def ktFires (g : Game) (e : Event) : List (Waiting (Nat × Nat)) :=
  g.objs.flatMap fun o =>
    if downNow g o.p.id || !triggerFacePublic g o then [] else
    (List.range g.kwT.length).flatMap fun j =>
      match g.kwT[j]? with
      | some t => if o.zone == t.zone then ktChunk g e o j t else []
      | none => []

/-- W3 (726.2, 727.2, 729.1, 603.2): game-inherent triggered abilities (no source): row j of g.gT
gives, for the event, the (controller, subject) pairs it triggers for; stack key (x, gtKey j c x) -/
def gtFires (g : Game) (e : Event) : List (Waiting (Nat × Nat)) :=
  (List.range g.gT.length).flatMap fun j =>
    match g.gT[j]? with
    | some t => (t g.view e).map fun cx => ⟨cx.1, (cx.2, gtKey j cx.1 cx.2)⟩
    | none => []

/-- W3: both tables -/
def tabFires (g : Game) (e : Event) : List (Waiting (Nat × Nat)) := ktFires g e ++ gtFires g e

/-- 113.6p/114.4/311.4/312.5/313.4/314.4/315.5/901.7/904.8 (R107): abilities of emblems and of plane,
phenomenon, vanguard, scheme and conspiracy cards function in the command zone (a commander card there
has no functioning abilities: neither flag) -/
def cmdAbil (o : GO) : Bool := o.zone == .command && (o.emblem || o.p.nontrad)
/-- 113.3 + 613.1f (core item 3, 12-11 late): a live rank-13 "loses all abilities" row is on object i
(Game.abRows); it then has none of its card's triggered abilities (granting a triggered ability is not
modelled: the trigger key indexes the card's own list) -/
def lostAll (g : Game) (i : Nat) : Bool := (abRows g i).any (·.2.1 == 1)

open UNow in
/-- with no rank-13 store row and no type row that removes rules-text abilities (305.7), the ability fields of o's
value in the one pass are those of its layer-1 value -/
theorem abF3_pass (g : Game) (o : GO)
    (ha : (UNow.abilityLines g).filterMap (uA g) = []) (hl : ∀ t ∈ rowsT g, ∀ v, (t.ap v).lost = false) :
    abF3 (uNow g.tbase g o o.p.id) = abF3 (cvOf g.tbase g o) := by
  have keepO : ∀ e ∈ uOwnOf g o, ∀ c, abF3 (e.f c) = abF3 c := by
    intro e he c
    rcases own_cases g _ e he with ⟨e0, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ | ⟨e0, rfl⟩ <;> rfl
  have v := view_marked g.tbase g o 6 abF3 (fun c v => { c with abP := v.1, abG := v.2.1, abX := v.2.2 })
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
  rw [v]
  apply fold_keep
  intro e he w
  have hm : e ∈ uOwnOf g o := (List.mem_filter.1 ((List.Perm.mem_iff (List.mergeSort_perm _ _)).1 he)).1
  simp only [phiF, keepO e hm]; rfl

/-- 113 / 613.1f / 708.2a / 305.7 (core item 3, triggered abilities BY INSTANCE): object o has its card's triggered
ability k NOW iff the ONE layer pass's value of o still carries its printed instances (abP: not face down, not lost
by "loses all abilities" or by a 305.7 type change) and instance k was not removed by a "loses this ability" row -/
def trigHas (g : Game) (o : GO) (k : Nat) : Bool :=
  match (UNow.uNow g.tbase g o o.p.id).abP with
  | some nm => (splitAbilityNames g o).isNone &&
      !((UNow.uNow g.tbase g o o.p.id).abX.contains (nm, k))
  | none => false

/-- where abilities function (113.6): on the battlefield, or the command-zone objects of cmdAbil; whether each
triggered ability is still there is `trigHas` -/
def hasAbil (_g : Game) (o : GO) : Bool := onBf o || cmdAbil o

/-- BRIDGE: not face down, no rank-13 row, no 305.7 loss: o has every printed triggered ability -/
theorem trigHas_plain (g : Game) (o : GO) (k : Nat) (hd : downNow g o.p.id = false)
    (ordinary : splitAbilityNames g o = none) (ha : (UNow.abilityLines g).filterMap (UNow.uA g) = []) (hl : ∀ t ∈ rowsT g, ∀ v, (t.ap v).lost = false) :
    trigHas g o k = true := by
  have hv := abF3_pass g o ha hl
  simp only [abF3, UNow.cvOf, hd, Prod.mk.injEq] at hv
  obtain ⟨h1, -, h3⟩ := hv
  unfold trigHas; rw [h1, h3]; simp [ordinary]

/-- 113.3 on the pass: after a newest "loses all abilities" row (or face down) no triggered ability is there -/
theorem trigHas_none (g : Game) (o : GO) (k : Nat) (h : (UNow.uNow g.tbase g o o.p.id).abP = none) :
    trigHas g o k = false := by
  unfold trigHas; rw [h]

/-- The key of a granted triggered ability. It is divisible by four,
separate from ward keys and printed indices. Card data resolves it through Rules.eff. -/
def grantKey (nm k : Nat) : Nat := 4 * (2 ^ 32 + ((nm + k) * (nm + k + 1) / 2 + k)) + 4

theorem grantKey_not_ward (id nm k : Nat) : isWard (id, grantKey nm k) = false := by
  simp only [isWard, grantKey]
  have residue : (4 * (2 ^ 32 + (nm + k) * (nm + k + 1) / 2 + k) + 4) % 4 = 0 := by omega
  simp [residue]

/-- 709.4c / 709.5: collect the printed trigger instances of each
visible split profile, retaining each profile's original ability index. -/
def splitTriggerPairs (g : Game) (o : GO) (v : UNow.CV) : List (Nat × Nat) :=
  if v.abP.isSome then
    (((splitAbilityNames g o).getD []).flatMap fun name =>
      (List.range (g.trgT name).length).map (fun index => (name, index))).filter
        (fun pair => !v.abX.contains pair)
  else []

/-- Named instances use the card-name table and the named stack key.
They include layer-six grants and the visible halves of split objects. -/
def grantFires (g : Game) (o : GO) (e : Event) : List (Waiting (Nat × Nat)) :=
  let value := UNow.uNow g.tbase g o o.p.id
  (value.abG ++ splitTriggerPairs g o value).filterMap fun x =>
    match (g.trgT x.1)[x.2]? with
    | some p => if p o e then some ⟨o.p.ctrl, (o.p.id, grantKey x.1 x.2)⟩ else none
    | none => none

/-- Scan one object's printed and granted triggered abilities in the
board that applies to that source. -/
def sourceFires (abil : GO → List GPat) (g : Game) (e : Event) (o : GO) :
    List (Waiting (Nat × Nat)) :=
  if hasAbil g o && triggerEventInRange g o e then
    ((List.range (abil o).length).filterMap fun k =>
      match (abil o)[k]? with
      | some p => if trigHas g o k && p o e then some ⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ else none
      | none => none) ++ grantFires g o e
  else []

/-- A printed or granted trigger cannot see an event outside its source's range. -/
theorem sourceFires_out_of_range (abil : GO → List GPat) (g : Game) (e : Event)
    (o : GO) (outside : triggerEventInRange g o e = false) :
    sourceFires abil g e o = [] := by
  simp [sourceFires, outside]

theorem sourceFires_origin (abil : GO → List GPat) (g : Game) (e : Event) (o : GO)
    (w : Waiting (Nat × Nat)) (fires : w ∈ sourceFires abil g e o) :
    w.ctrl = o.p.ctrl ∧ w.ab.1 = o.p.id := by
  unfold sourceFires at fires
  split at fires
  · rcases List.mem_append.mp fires with printed | granted
    · obtain ⟨k, _, matchEntry⟩ := List.mem_filterMap.mp printed
      split at matchEntry
      · split at matchEntry
        · cases matchEntry; exact ⟨rfl, rfl⟩
        · cases matchEntry
      · cases matchEntry
    · unfold grantFires at granted
      obtain ⟨pair, _, matchEntry⟩ := List.mem_filterMap.mp granted
      split at matchEntry
      · split at matchEntry
        · cases matchEntry; exact ⟨rfl, rfl⟩
        · cases matchEntry
      · cases matchEntry
  · cases fires

def graveyardEntrant : Event → Option Nat
  | .zone _ new .graveyard .battlefield | .zone _ new .graveyard .stack => some new
  | _ => none

/-- Graveyard departure observers read the earlier board. A fresh
permanent or spell also sees its entry or cast on the resulting board. -/
def graveyardEntryFires (abil : GO → List GPat) (pre post : Game) (e : Event) :
    List (Waiting (Nat × Nat)) :=
  match graveyardEntrant e with
  | none => []
  | some new =>
    if (objById pre new).isSome then [] else
      match objById post new with
      | none => []
      | some entrant =>
        if onBf entrant then
          sourceFires abil post e entrant ++ (ktFires post e).filter (fun w => w.ab.1 == new)
        else if entrant.zone == .stack then
          cascFires post e ++ (ktFires post e).filter (fun w => w.ab.1 == new)
        else []

theorem graveyardEntryFires_same (abil : GO → List GPat) (g : Game) (e : Event) :
    graveyardEntryFires abil g g e = [] := by
  unfold graveyardEntryFires
  split
  · rfl
  · rename_i new _
    split
    · rfl
    · rename_i absent
      cases found : objById g new <;> simp_all

/-- Triggered abilities from the ordinary observation and the entering
object, when the event represents both a departure and an entry. -/
def fires (abil : GO → List GPat) (pre post : Game) (e : Event) : List (Waiting (Nat × Nat)) :=
  let observed := lookIn pre post e
  (observed.objs.flatMap (sourceFires abil observed e))
    ++ (wardFires observed e ++ (cascFires observed e ++
      (tabFires observed e ++ graveyardEntryFires abil pre post e)))

theorem table_in_fires (abil : GO → List GPat) (pre post : Game) (e : Event)
    (w : Waiting (Nat × Nat)) (found : w ∈ tabFires (lookIn pre post e) e) :
    w ∈ fires abil pre post e :=
  List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ found)))

/-- An entering permanent can trigger its own ability on the same event
that earlier observers see as a graveyard departure. -/
theorem graveyard_entrant_fires (abil : GO → List GPat) (pre post : Game) (old new : Nat) (entrant : GO)
    (fresh : objById pre new = none) (found : objById post new = some entrant)
    (battlefield : onBf entrant = true) (w : Waiting (Nat × Nat))
    (matched : w ∈ sourceFires abil post (.zone old new .graveyard .battlefield) entrant) :
    w ∈ fires abil pre post (.zone old new .graveyard .battlefield) := by
  apply List.mem_append_right
  apply List.mem_append_right
  apply List.mem_append_right
  apply List.mem_append_right
  simp [graveyardEntryFires, graveyardEntrant, fresh, found, battlefield, List.mem_append_left _ matched]

/-- A spell cast from the graveyard can trigger its own cascade. -/
theorem graveyard_cast_cascade (abil : GO → List GPat) (pre post : Game) (old new : Nat) (spell : GO)
    (fresh : objById pre new = none) (found : objById post new = some spell)
    (onStack : spell.zone = .stack) (w : Waiting (Nat × Nat))
    (matched : w ∈ cascFires post (.zone old new .graveyard .stack)) :
    w ∈ fires abil pre post (.zone old new .graveyard .stack) := by
  apply List.mem_append_right
  apply List.mem_append_right
  apply List.mem_append_right
  apply List.mem_append_right
  simp [graveyardEntryFires, graveyardEntrant, fresh, found, onBf, onStack, List.mem_append_left _ matched]

def collect (abil : GO → List GPat) (pre post : Game) (evs : List Event) : List (Waiting (Nat × Nat)) :=
  evs.flatMap (fires abil pre post)

/-- THEOREM (113 / 613.1f / 603.2, triggered abilities GRANTED by instance): an object where abilities function
whose one-pass value carries a granted instance (nm, k) whose pattern matches the event triggers it, with the
instance's own stack key -/
theorem granted_fires (abil : GO → List GPat) (pre post : Game) (e : Event) (o : GO)
    (ho : o ∈ (lookIn pre post e).objs) (hb : hasAbil (lookIn pre post e) o = true) (nm k : Nat) (p : GPat)
    (hg : (nm, k) ∈ (UNow.uNow (lookIn pre post e).tbase (lookIn pre post e) o o.p.id).abG)
    (hp : ((lookIn pre post e).trgT nm)[k]? = some p) (hm : p o e = true)
    (within : triggerEventInRange (lookIn pre post e) o e = true) :
    (⟨o.p.ctrl, (o.p.id, grantKey nm k)⟩ : Waiting (Nat × Nat)) ∈ fires abil pre post e := by
  unfold fires sourceFires
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨o, ho, ?_⟩)
  rw [if_pos (Bool.and_eq_true_iff.mpr ⟨hb, within⟩)]
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨(nm, k), List.mem_append_left _ hg, ?_⟩)
  simp [hp, hm]

theorem split_printed_trigger_fires (abil : GO → List GPat) (pre post : Game)
    (e : Event) (o : GO) (name index : Nat) (pattern : GPat)
    (seen : o ∈ (lookIn pre post e).objs)
    (enabled : hasAbil (lookIn pre post e) o = true)
    (within : triggerEventInRange (lookIn pre post e) o e = true)
    (retained : let g := lookIn pre post e
      (name, index) ∈ splitTriggerPairs g o (UNow.uNow g.tbase g o o.p.id))
    (registered : ((lookIn pre post e).trgT name)[index]? = some pattern)
    (matched : pattern o e = true) :
    (⟨o.p.ctrl, (o.p.id, grantKey name index)⟩ : Waiting (Nat × Nat)) ∈
      fires abil pre post e := by
  unfold fires sourceFires
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨o, seen, ?_⟩)
  rw [if_pos (Bool.and_eq_true_iff.mpr ⟨enabled, within⟩)]
  refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨(name, index), List.mem_append_right _ retained, ?_⟩)
  simp [registered, matched]

/-- an object whose `act` changes its zone shows up as a zone event of `run`. -/
theorem run_event (V : G) : ∀ (f : Nat) (l : List GO) (o o' : GO), o ∈ l → act V o = some o' →
    o'.zone ≠ o.zone → ∃ n, Event.zone o.p.id n o.zone o'.zone ∈ (run V f l).2.1
  | _, [], _, _, h, _, _ => by cases h
  | f, x :: xs, o, o', h, ha, hz => by
    rcases List.mem_cons.mp h with rfl | h
    · simp only [run, ha]; rw [if_neg (Ne.symm hz |> fun h => fun e => h e.symm)]
      exact ⟨f, List.mem_cons_self ..⟩
    · simp only [run]
      cases hx : act V x with
      | none => exact run_event V f xs o o' h ha hz
      | some x' =>
        simp only; split
        · exact run_event V f xs o o' h ha hz
        · obtain ⟨n, hn⟩ := run_event V (f+1) xs o o' h ha hz
          exact ⟨n, List.mem_cons_of_mem _ hn⟩

/-- 603.10a on SBAs: a battlefield object that dies by SBA fires each of its abilities
that match its own move to the graveyard. -/
theorem sba_death_triggers (abil : GO → List GPat) (g : Game) (o : GO) (k : Nat) (p : GPat)
    (ho : o ∈ g.objs) (hb : onBf o = true) (hd : dies (bfView g) o.p = true)
    (hk : (abil o)[k]? = some p)
    (hp : ∀ n, p o (.zone o.p.id n .battlefield .graveyard) = true)
    (hdz : dieZ o = .graveyard)   -- not replaced (614.6): a replaced death is no dies event
    (hth : trigHas g o k = true)   -- 113 by instance: o still has triggered ability k (face up, not lost, 708.2a/113.3)
    (hrg : (bfView g).dout o.p.id = 0) :   -- R7: the one step leaves its SBA event as written (no regeneration 701.19a, shield 122.1c or 614.6 row)
    ∃ n, Event.zone o.p.id n .battlefield .graveyard ∈ (run (bfView g) g.fresh g.objs).2.1 ∧
      ⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ ∈ collect abil g (step g) [.zone o.p.id n .battlefield .graveyard] := by
  have hz : o.zone = .battlefield := by simpa [onBf] using hb
  have ha : act (bfView g) o = some { o with zone := .graveyard, cvo := none, rgn := [], partOf := none, p := (leaveP o { o.p with ctrl := o.owner }).reborn } := by
    simp [act, hb, hd, hdz, hrg]
  obtain ⟨n, hn⟩ := run_event (bfView g) g.fresh g.objs o _ ho ha (by simp [hz])
  rw [hz] at hn
  refine ⟨n, hn, ?_⟩
  have hlt : k < (abil o).length := by
    rcases List.getElem?_eq_some_iff.mp hk with ⟨h, _⟩; exact h
  simp only [collect, List.flatMap_cons, List.flatMap_nil, List.append_nil, fires, sourceFires, lookIn,
    looksBack, beq_self_eq_true, if_true]
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨o, ho, ?_⟩)
  simp only [sourceFires, hasAbil, hb, Bool.true_or, own_death_in_range, Bool.and_true, ite_true]
  refine List.mem_append_left _ (List.mem_filterMap.mpr ⟨k, List.mem_range.mpr hlt, ?_⟩)
  simp [hk, hp n, hth]

end CR.Gm
