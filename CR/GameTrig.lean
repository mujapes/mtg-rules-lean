import CR.Game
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

/-- 603.10a (R23, GAPS 318): zones visible to all players (400.2); an object leaving one of them for a
hand or library "that all players can see" looks back (face-down exile is not separated: OWN CALL R23-2) -/
def publicZ : Zone → Bool
  | .battlefield | .graveyard | .stack | .exile | .command => true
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
      if onBf o && o.p.id == t && c != o.p.ctrl then (wardCosts g o).map fun k => ⟨o.p.ctrl, (o.p.id, wardKey (ecode (sid, ix)) k)⟩ else []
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

/-- W3 (702.1, 603.2, "each instance triggers separately"): the triggered keywords on one event. For
every object face up (708.2a) and every row j of the keyword table g.kwT whose zone the object is
in, each instance (flag, parameter) of that keyword in the object's live list (kwP6, layer 6:
printed, copied, granted or lost) whose condition matches the event triggers once, under trigCtl o,
with stack key (o's id, kwKey j parameter controller subject) -/
def ktFires (g : Game) (e : Event) : List (Waiting (Nat × Nat)) :=
  g.objs.flatMap fun o =>
    if downNow g o.p.id then [] else
    (List.range g.kwT.length).flatMap fun j =>
      match g.kwT[j]? with
      | some t => if o.zone == t.zone then
          ((kwP6 g o).filter (fun v => v.1 == t.flag)).filterMap fun v =>
            (t.pat g.view o v.2 e).map fun x => ⟨trigCtl o, (o.p.id, kwKey j v.2 (trigCtl o) x)⟩
        else []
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

/-- 708.2a (R26, GAPS 315): a face-down permanent has no abilities (its printed triggered abilities
don't trigger; Game.down is the face-down record, read in the state the event looks in); 113.3: nor does one
that lost all abilities -/
def hasAbil (g : Game) (o : GO) : Bool := (onBf o || cmdAbil o) && !(g.down.any (·.1 == o.p.id)) && !lostAll g o.p.id

/-- triggered abilities (controller, (object id, ability index)) on one event, plus ward. -/
def fires (abil : GO → List GPat) (pre post : Game) (e : Event) : List (Waiting (Nat × Nat)) :=
  ((lookIn pre post e).objs.flatMap fun o =>
    if hasAbil (lookIn pre post e) o then
      (List.range (abil o).length).filterMap fun k =>
        match (abil o)[k]? with
        | some p => if p o e then some ⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ else none
        | none => none
    else [])
  ++ (wardFires (lookIn pre post e) e ++ (cascFires (lookIn pre post e) e ++ tabFires (lookIn pre post e) e))

def collect (abil : GO → List GPat) (pre post : Game) (evs : List Event) : List (Waiting (Nat × Nat)) :=
  evs.flatMap (fires abil pre post)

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
    (hfd : g.down.any (·.1 == o.p.id) = false)   -- 708.2a: face up
    (hla : lostAll g o.p.id = false)   -- 113.3: has not lost all abilities
    (hrg : o.rgn = []) :   -- W1b: no regeneration shield (701.19a would replace the death)
    ∃ n, Event.zone o.p.id n .battlefield .graveyard ∈ (run (bfView g) g.fresh g.objs).2.1 ∧
      ⟨o.p.ctrl, (o.p.id, 2 * k + 2)⟩ ∈ collect abil g (step g) [.zone o.p.id n .battlefield .graveyard] := by
  have hz : o.zone = .battlefield := by simpa [onBf] using hb
  have ha : act (bfView g) o = some { o with zone := .graveyard, cvo := none, rgn := [], partOf := none, p := (leaveP o { o.p with ctrl := o.owner }).reborn } := by
    simp [act, hb, hd, hdz, regenSBA, hrg]
  obtain ⟨n, hn⟩ := run_event (bfView g) g.fresh g.objs o _ ho ha (by simp [hz])
  rw [hz] at hn
  refine ⟨n, hn, ?_⟩
  have hlt : k < (abil o).length := by
    rcases List.getElem?_eq_some_iff.mp hk with ⟨h, _⟩; exact h
  simp only [collect, List.flatMap_cons, List.flatMap_nil, List.append_nil, fires, lookIn,
    looksBack, beq_self_eq_true, if_true]
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨o, ho, ?_⟩)
  simp only [hasAbil, hb, Bool.true_or, ite_true, hfd, hla, Bool.not_false, Bool.and_true, if_true]
  refine List.mem_filterMap.mpr ⟨k, List.mem_range.mpr hlt, ?_⟩
  simp [hk, hp n]

end CR.Gm
