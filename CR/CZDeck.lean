import CR.GameLeaveAll
/-!
# W4: ONE command-zone deck mechanism (planar decks 901, scheme decks 904, Attraction decks 717/718)

A command-zone deck is a face-down supplementary deck whose cards stay in the command zone
(901.4, 904.4) with face-up active cards beside it. On the real Game:
* the cards are ordinary objects (GO) in zone `.command`; a card in the deck is face down: its id is
  in `Game.down`, so it has no abilities (GameTrig.hasAbil, 708.2a) while a face-up one's abilities
  function from the command zone (GameTrig.cmdAbil, 901.7/904.8);
* the order of each deck is the extension record `deckTag` (rows [kind, owner, id], top first) and the
  face-up cards taken from a deck are `upTag` (rows [kind, owner, id], oldest first);
* `turnUp` (move the top card off the deck, face up), `toBottom` (turn a face-up card face down, put
  it on the bottom of its owner's deck) are the two moves; planeswalk (701.31b), set in motion
  (701.32b), abandon (701.33b) are instances; each logs an event `Event.ext evTag [kind, player, id]`.
* the planar die (901.9, 116.2i) is a generic special action (Rules.sa, SAct) rolling the die
  (Game.dieO / nRand) and logging the roll (Event.roll, 706.7) and chaos / planeswalk events, whose
  triggered abilities the loop collects (W4 hub: the .sa branch runs fcRound);
* the planeswalking ability (901.8), chaos abilities (311.7) and encounter triggers (312.5) are rows of
  the game-inherent trigger table Game.gT; the archenemy's scheme (904.9) is the variant turn-based
  action Rules.tba.
-/
namespace CR.CZDeck
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

/-- deck kinds -/
def kPlanar : Nat := 0
def kScheme : Nat := 1
def kAttr : Nat := 2

/-- extension tags (ext-tags.md 70-73) -/
def deckTag : Nat := 85   -- R8: was 70 (collided with the replacement rows ReplGame.rTag)
def upTag : Nat := Gm.faceUpCommandTag
def evTag : Nat := 72      -- Event.ext 72 [kind, player, id]: id was turned face up off the top of a deck (planeswalked to / set in motion / opened)
def chaosTag : Nat := 73   -- Event.ext 73 [player]: chaos ensued for that player (311.7, 901.9b)
def pwTag : Nat := 74      -- Event.ext 74 [player]: the planar die came up {PW} (901.9c)
def botTag : Nat := 75     -- Event.ext 75 [kind, owner, id]: planeswalked away from, or a scheme was abandoned

/-! ## the record: one row [kind, owner, ids...] per (deck kind, owner) under each tag -/

def key (k pl : Nat) : List Int := [(k : Int), (pl : Int)]

def isK (k pl : Nat) (r : List Int) : Bool := r.take 2 == key k pl

/-- the id list stored under tag t for (k, pl) (the last row with that key) -/
def getL (t k pl : Nat) (e : Nat → List (List Int)) : List Nat :=
  (((e t).filter (isK k pl)).getLast?.map (fun r => (r.drop 2).map Int.toNat)).getD []

/-- store l under tag t for (k, pl), every other record kept -/
def setL (t k pl : Nat) (l : List Nat) (e : Nat → List (List Int)) : Nat → List (List Int) :=
  fun x => if x = t then (e t).filter (fun r => !isK k pl r) ++ [key k pl ++ l.map (fun (i : Nat) => (i : Int))] else e x

theorem isK_new (k pl : Nat) (l : List Nat) : isK k pl (key k pl ++ l.map (fun (i : Nat) => (i : Int))) = true := by
  simp [isK, key]

theorem key_inj {k pl k' pl' : Nat} (h : isK k' pl' (key k pl ++ l) = true) : k = k' ∧ pl = pl' := by
  simp [isK, key] at h; omega

theorem getL_setL (t k pl : Nat) (l : List Nat) (e : Nat → List (List Int)) : getL t k pl (setL t k pl l e) = l := by
  simp only [getL, setL, ite_true, List.filter_append]
  rw [show (List.filter (isK k pl) (List.filter (fun r => !isK k pl r) (e t))) = [] by
        rw [List.filter_filter]; apply List.filter_eq_nil_iff.mpr; intro a _; simp]
  have hk := isK_new k pl l; simp only [key, List.cons_append, List.nil_append] at hk; simp [hk, key, Function.comp_def]

theorem getL_setL_tag (t t' k pl k' pl' : Nat) (l : List Nat) (e : Nat → List (List Int)) (h : t' ≠ t) :
    getL t' k' pl' (setL t k pl l e) = getL t' k' pl' e := by
  simp [getL, setL, h]

theorem getL_setL_key (t k pl k' pl' : Nat) (l : List Nat) (e : Nat → List (List Int)) (h : ¬ (k = k' ∧ pl = pl')) :
    getL t k' pl' (setL t k pl l e) = getL t k' pl' e := by
  simp only [getL, setL, ite_true, List.filter_append, List.filter_filter]
  have hn : isK k' pl' (key k pl ++ l.map (fun (i : Nat) => (i : Int))) = false := by
    cases hc : isK k' pl' (key k pl ++ l.map (fun (i : Nat) => (i : Int))); · rfl
    exact absurd (key_inj hc) h
  have hf : ∀ r ∈ e t, (isK k' pl' r && !isK k pl r) = isK k' pl' r := by
    intro r _
    cases h1 : isK k' pl' r; · rfl
    cases h2 : isK k pl r
    · rfl
    · exfalso; apply h
      simp only [isK, key, beq_iff_eq] at h1 h2; rw [h1] at h2
      simp at h2; omega
  rw [List.filter_congr hf]; simp [hn]

/-- pl's k-deck, top first -/
def deck (g : Game) (k pl : Nat) : List Nat := getL deckTag k pl g.ext

/-- pl's face-up cards of kind k, oldest first -/
def ups (g : Game) (k pl : Nat) : List Nat := getL upTag k pl g.ext

/-- the face-down profile a deck card has in Game.down (no characteristics, 708.2) -/
def fdRow (i : Nat) : Nat × (Int × Int) × Nat := (i, (0, 0), 0)

/-! ## the two moves -/

/-- 613.7h covers planes, phenomena, and schemes in the command zone. -/
def stampReveal (k id : Nat) (g : Game) (o : GO) : GO :=
  if (k == kPlanar || k == kScheme) && o.p.id == id && o.zone == .command then
    { o with p := { o.p with ts := g.fresh } }
  else o

def turnUpH (k pl : Nat) (g : Game) (o : GO) : GO :=
  match (deck g k pl).head? with
  | none => o
  | some id => stampReveal k id g o

theorem turnUpH_kept (k pl : Nat) (g : Game) : Kept (turnUpH k pl g) := by
  intro o
  unfold turnUpH
  split
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · unfold stampReveal
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- move the top card of pl's k-deck off the deck and turn it face up (701.31b, 701.32b, 701.51b):
it leaves the deck list, joins pl's face-up list, leaves the face-down record; the move is logged -/
def turnUp (k pl : Nat) (g : Game) : Game :=
  match deck g k pl with
  | [] => g
  | i :: r =>
    { g with objs := g.objs.map (stampReveal k i g),
             fresh := g.fresh + (if k == kPlanar || k == kScheme then 1 else 0),
             ext := setL upTag k pl (ups g k pl ++ [i]) (setL deckTag k pl r g.ext),
             down := g.down.filter (·.1 != i),
             evs := g.evs ++ [Event.ext evTag [(k : Int), (pl : Int), (i : Int)]] }

theorem turnUp_objs (k pl : Nat) (g : Game) :
    (turnUp k pl g).objs = g.objs.map (turnUpH k pl g) := by
  cases cards : deck g k pl with
  | nil =>
    have h : turnUpH k pl g = id := by
      funext o
      simp [turnUpH, cards]
    simp [turnUp, cards, h]
  | cons id rest => simp [turnUp, turnUpH, cards]

theorem turnUp_timestamp (k pl id : Nat) (g : Game) (r : List Nat) (o : GO)
    (kind : k = kPlanar ∨ k = kScheme) (top : deck g k pl = id :: r)
    (mem : o ∈ g.objs) (same : o.p.id = id) (zone : o.zone = .command) :
    { o with p := { o.p with ts := g.fresh } } ∈ (turnUp k pl g).objs ∧
      (turnUp k pl g).fresh = g.fresh + 1 := by
  have kindTest : (k == kPlanar || k == kScheme) = true := by
    rcases kind with rfl | rfl <;> simp
  constructor
  · rw [turnUp_objs]
    exact List.mem_map.mpr ⟨o, mem, by simp [turnUpH, top, stampReveal, kindTest, same, zone]⟩
  · simp [turnUp, top, kindTest]

/-- Turning a scheme face up preserves its setup owner and controller. -/
theorem scheme_turnUp_owner_controller (g : Game) (player : Nat) (o : GO)
    (present : o ∈ g.objs) (controlled : o.p.ctrl = o.owner) :
    ∃ face ∈ (turnUp kScheme player g).objs, face.p.id = o.p.id ∧
      face.owner = o.owner ∧ face.p.ctrl = face.owner := by
  refine ⟨turnUpH kScheme player g o, ?_, ?_⟩
  · rw [turnUp_objs]
    exact List.mem_map_of_mem present
  · obtain ⟨id, _, _, owner, controller⟩ := turnUpH_kept kScheme player g o
    exact ⟨id, owner, controller.trans (controlled.trans owner.symm)⟩

/-- turn every face-up card of pl's of kind k face down and put them on the bottom of pl's k-deck,
in order (701.31b, 701.33b, 904.10) -/
def bottomAll (k pl : Nat) (g : Game) : Game :=
  { g with ext := setL deckTag k pl (deck g k pl ++ ups g k pl) (setL upTag k pl [] g.ext),
           down := g.down ++ (ups g k pl).map fdRow,
           evs := g.evs ++ (ups g k pl).map (fun (i : Nat) => Event.ext botTag [(k : Int), (pl : Int), (i : Int)]) }

/-- turn the single face-up card i of pl's (kind k) face down, to the bottom of pl's k-deck -/
def toBottom (k pl i : Nat) (g : Game) : Game :=
  if i ∈ ups g k pl then
    { g with ext := setL deckTag k pl (deck g k pl ++ [i]) (setL upTag k pl ((ups g k pl).erase i) g.ext),
             down := g.down ++ [fdRow i],
             evs := g.evs ++ [Event.ext botTag [(k : Int), (pl : Int), (i : Int)]] }
  else g

/-- every player's face-up cards of kind k to the bottom of their owners' decks (seats 0 .. n-1) -/
def allBottom (k : Nat) (g : Game) : Game := (List.range g.pls.length).foldl (fun g pl => bottomAll k pl g) g

/-- 901.15c: a communal planar deck uses one storage seat for all players. -/
def sharedPlanarTag : Nat := 103

def sharedPlanarSlot (g : Game) : Option Nat :=
  match g.ext sharedPlanarTag with
  | [slot] :: _ =>
    if 0 ≤ slot ∧ slot.toNat < g.pls.length then some slot.toNat else none
  | _ => none

def withSharedPlanarDeck (g : Game) (slot : Nat) : Game :=
  { g with ext := fun tag => if tag = sharedPlanarTag then [[(slot : Int)]] else g.ext tag }

def planarDeckSlot (g : Game) (pl : Nat) : Nat := (sharedPlanarSlot g).getD pl

def planarDeckFor (g : Game) (pl : Nat) : List Nat := deck g kPlanar (planarDeckSlot g pl)

/-- Marks layer-store effects that last until the next planeswalk.
Like other negative durations, the normal layer readers treat it as live. -/
def untilPlaneswalk : Int := -2

def addUntilPlaneswalk (rank : Int) (target : Nat) (mode value : Int) : EffI :=
  .book (fun g => { g with
    ext := fun tag => if tag = lsTag then
      g.ext tag ++ [[(target : Int), rank, mode, value, (g.fresh : Int), untilPlaneswalk]]
      else g.ext tag }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

def expiresOnPlaneswalk (row : List Int) : Bool := row[5]? == some untilPlaneswalk

def expirePlanarLayers (g : Game) : Game :=
  { g with
    ext := fun tag => if tag = lsTag then (g.ext tag).filter (fun row => !expiresOnPlaneswalk row)
      else g.ext tag }

@[simp] theorem expirePlanarLayers_deck (g : Game) (kind owner : Nat) :
    deck (expirePlanarLayers g) kind owner = deck g kind owner := by
  simp [deck, getL, expirePlanarLayers, deckTag, lsTag]

@[simp] theorem expirePlanarLayers_ups (g : Game) (kind owner : Nat) :
    ups (expirePlanarLayers g) kind owner = ups g kind owner := by
  simp [ups, getL, expirePlanarLayers, upTag, Gm.faceUpCommandTag, lsTag]

@[simp] theorem expirePlanarLayers_events (g : Game) : (expirePlanarLayers g).evs = g.evs := rfl

theorem expirePlanarLayers_rows (g : Game) (row : List Int) :
    row ∈ (expirePlanarLayers g).ext lsTag ↔ row ∈ g.ext lsTag ∧ expiresOnPlaneswalk row = false := by
  simp [expirePlanarLayers]

/-- The storage seat can differ from the player who planeswalked. The
planeswalk event names the player, even when it draws from a communal deck. -/
def turnPlanarUp (pl slot : Nat) (g : Game) : Game :=
  let up := turnUp kPlanar slot g
  match deck g kPlanar slot with
  | [] => up
  | id :: _ =>
    expirePlanarLayers { up with evs := g.evs ++ [Event.ext evTag [(kPlanar : Int), (pl : Int), (id : Int)]] }

theorem turnPlanarUp_timestamp (pl slot id : Nat) (g : Game) (r : List Nat) (o : GO)
    (top : deck g kPlanar slot = id :: r) (mem : o ∈ g.objs)
    (same : o.p.id = id) (zone : o.zone = .command) :
    { o with p := { o.p with ts := g.fresh } } ∈ (turnPlanarUp pl slot g).objs ∧
      (turnPlanarUp pl slot g).fresh = g.fresh + 1 := by
  unfold turnPlanarUp
  dsimp only
  rw [top]
  exact turnUp_timestamp kPlanar slot id g r o (.inl rfl) top mem same zone

theorem turnPlanarUp_expires (pl slot : Nat) (g : Game) (id : Nat) (rest : List Nat)
    (top : deck g kPlanar slot = id :: rest) :
    (turnPlanarUp pl slot g).ext lsTag =
      (g.ext lsTag).filter (fun row => !expiresOnPlaneswalk row) := by
  simp [turnPlanarUp, turnUp, top, expirePlanarLayers, setL, lsTag, deckTag, upTag, Gm.faceUpCommandTag]

def hasFaceUpPlane (g : Game) : Bool :=
  (List.range g.pls.length).any fun owner =>
    (ups g kPlanar owner).any fun id =>
      (objById g id).any fun o => o.zone == .command && o.p.ctype.testBit SB.CT.plane

/-- 603.10g: emit the look-back event once when leaving one or more planes.
The per-card departures are recorded separately by bottomAll. -/
def planarBottomed (pl : Nat) (g : Game) : Game :=
  let returned := allBottom kPlanar g
  { returned with evs := returned.evs ++ (if hasFaceUpPlane g then [.planeswalkAway pl] else []) }

theorem planarBottomed_keeps_event (pl : Nat) (g : Game) (e : Event)
    (mem : e ∈ (allBottom kPlanar g).evs) : e ∈ (planarBottomed pl g).evs :=
  List.mem_append_left _ mem

/-- 701.31b: put the current face-up planar cards on their decks' bottoms,
then turn up the next card from the applicable planar deck. -/
def planeswalk (pl : Nat) (g : Game) : Game :=
  turnPlanarUp pl (planarDeckSlot g pl) (planarBottomed pl g)

theorem planeswalk_expires_layers (pl : Nat) (g : Game)
    (top : (deck (planarBottomed pl g) kPlanar (planarDeckSlot g pl)).isEmpty = false) :
    (planeswalk pl g).ext lsTag = (g.ext lsTag).filter (fun row => !expiresOnPlaneswalk row) := by
  have preserved (seats : List Nat) (state : Game) :
      (seats.foldl (fun g owner => bottomAll kPlanar owner g) state).ext lsTag = state.ext lsTag := by
    induction seats generalizing state with
    | nil => rfl
    | cons owner seats ih =>
      simp only [List.foldl_cons, ih]
      simp [bottomAll, setL, lsTag, deckTag, upTag, Gm.faceUpCommandTag]
  cases cards : deck (planarBottomed pl g) kPlanar (planarDeckSlot g pl) with
  | nil => simp [cards] at top
  | cons id rest =>
    unfold planeswalk
    rw [turnPlanarUp_expires _ _ _ id rest cards]
    change ((allBottom kPlanar g).ext lsTag).filter _ = _
    rw [allBottom, preserved]

theorem addUntilPlaneswalk_rows (rank : Int) (target : Nat) (mode value : Int) (g : Game) :
    ((addUntilPlaneswalk rank target mode value).run g).ext lsTag =
      g.ext lsTag ++ [[(target : Int), rank, mode, value, (g.fresh : Int), untilPlaneswalk]] := by
  simp [addUntilPlaneswalk, EffI.run]

/-- 701.32b: set the top scheme of pl's scheme deck in motion -/
def setMotion (pl : Nat) (g : Game) : Game := turnUp kScheme pl g

/-- 205.4h: object i is an ongoing scheme (supertype ongoing) -/
def ongoing (g : Game) (i : Nat) : Bool :=
  g.objs.any (fun o => o.p.id == i && o.p.sup.testBit SB.Sup.ongoing)

/-- 701.33a/b: abandon scheme i: only a face-up ongoing scheme; turned face down, to the bottom -/
def abandon (pl i : Nat) (g : Game) : Game :=
  if ongoing g i then toBottom kScheme pl i g else g

/-! ## Invariant frames for deck operations -/

theorem turnUp_book (k pl : Nat) : BookOnly (fun g => { turnUp k pl g with objs := g.objs }) := by
  intro g
  cases cards : deck g k pl <;> simp [turnUp, cards]

theorem bottomAll_book (k pl : Nat) : BookOnly (bottomAll k pl) := by
  intro g; simp [bottomAll]

theorem toBottom_book (k pl i : Nat) : BookOnly (toBottom k pl i) := by
  intro g; unfold toBottom; split <;> simp

theorem BookOnly.comp {f h : Game → Game} (hf : BookOnly f) (hh : BookOnly h) : BookOnly (fun g => f (h g)) := by
  intro g
  obtain ⟨a1, a2, a3, a4, a5⟩ := hf (h g)
  obtain ⟨b1, b2, b3, b4, b5⟩ := hh g
  exact ⟨a1.trans b1, Nat.le_trans b2 a2, a3.trans b3, a4.trans b4, a5.trans b5⟩

theorem foldl_book (F : Nat → Game → Game) (hF : ∀ x, BookOnly (F x)) :
    ∀ (l : List Nat), BookOnly (fun g => l.foldl (fun g x => F x g) g)
  | [] => by intro g; simp
  | x :: t => by
    have := BookOnly.comp (foldl_book F hF t) (hF x)
    intro g; exact this g

theorem allBottom_pls (k : Nat) (g : Game) (n : Nat) (l : List Nat) :
    ((l.foldl (fun g pl => bottomAll k pl g) g)).pls = g.pls := (foldl_book (bottomAll k) (bottomAll_book k) l g).2.2.1

theorem allBottom_book (k : Nat) : BookOnly (allBottom k) := by
  intro g; unfold allBottom; exact foldl_book (bottomAll k) (bottomAll_book k) _ g

theorem turnPlanarUp_book (pl slot : Nat) : BookOnly (fun g => { turnPlanarUp pl slot g with objs := g.objs }) := by
  intro g
  unfold turnPlanarUp
  dsimp only
  have preserved := turnUp_book kPlanar slot g
  split <;> exact preserved

theorem planarBottomed_objs (pl : Nat) (g : Game) : (planarBottomed pl g).objs = g.objs :=
  (allBottom_book kPlanar g).1

@[simp] theorem planarBottomed_fresh (pl : Nat) (g : Game) :
    (planarBottomed pl g).fresh = g.fresh := by
  have fold_fresh : ∀ (seats : List Nat) (state : Game),
      (seats.foldl (fun g owner => bottomAll kPlanar owner g) state).fresh = state.fresh := by
    intro seats
    induction seats with
    | nil => intro state; rfl
    | cons owner rest ih =>
      intro state
      rw [List.foldl_cons, ih]
      rfl
  exact fold_fresh _ g

theorem planeswalk_timestamp (pl id : Nat) (g : Game) (r : List Nat) (o : GO)
    (top : deck (planarBottomed pl g) kPlanar (planarDeckSlot g pl) = id :: r)
    (mem : o ∈ g.objs) (same : o.p.id = id) (zone : o.zone = .command) :
    { o with p := { o.p with ts := g.fresh } } ∈ (planeswalk pl g).objs ∧
      (planeswalk pl g).fresh = g.fresh + 1 := by
  have bottomMem : o ∈ (planarBottomed pl g).objs := by
    rw [planarBottomed_objs]
    exact mem
  simpa only [planeswalk, planarBottomed_fresh] using
    turnPlanarUp_timestamp pl (planarDeckSlot g pl) id (planarBottomed pl g) r o
      top bottomMem same zone

theorem turnPlanarUp_objs (pl slot : Nat) (g : Game) :
    (turnPlanarUp pl slot g).objs = g.objs.map (turnUpH kPlanar slot g) := by
  unfold turnPlanarUp
  split <;> exact turnUp_objs _ _ _

def planeswalkH (pl : Nat) (g : Game) : GO → GO :=
  turnUpH kPlanar (planarDeckSlot g pl) (planarBottomed pl g)

theorem planeswalk_objs (pl : Nat) (g : Game) :
    (planeswalk pl g).objs = g.objs.map (planeswalkH pl g) := by
  unfold planeswalk planeswalkH
  rw [turnPlanarUp_objs, planarBottomed_objs]

theorem planeswalk_book (pl : Nat) :
    BookOnly (fun g => { planeswalk pl g with objs := g.objs }) := by
  intro g
  let bottom := planarBottomed pl g
  have a := allBottom_book kPlanar g
  have b := turnPlanarUp_book pl (planarDeckSlot g pl) bottom
  exact ⟨rfl, Nat.le_trans a.2.1 b.2.1, b.2.2.1.trans a.2.2.1,
    b.2.2.2.1.trans a.2.2.2.1, b.2.2.2.2.trans a.2.2.2.2⟩

theorem abandon_book (pl i : Nat) : BookOnly (abandon pl i) := by
  intro g; unfold abandon; split
  · exact toBottom_book kScheme pl i g
  · simp


/-! ## the variant designations and card data the mechanism reads -/

def archTag : Nat := 76    -- rows [player]: the archenemy (904.3)
def litTag : Nat := 77     -- rows [card name, lit numbers...]: an Attraction's lit numbers (card data, 718.4)
def visitTag : Nat := 78   -- (not a store) reserved

/-- 718.1: the Attraction artifact subtype -/
def Sub.attraction : Nat := 9040

/-- a Planechase game: some planar deck or face-up plane is recorded -/
def planechase (g : Game) : Bool :=
  ((g.ext deckTag) ++ (g.ext upTag)).any (fun r => r.head? == some (kPlanar : Int))

def archenemy (g : Game) (pl : Nat) : Bool := (g.ext archTag).contains [(pl : Int)]

def ownedCommandScheme (g : Game) (player id : Nat) : Bool :=
  (objById g id).any (fun o =>
    o.zone == .command && o.owner == player && o.p.ctype.testBit SB.CT.scheme)

/-- A scheme trigger still waiting or on the stack prevents every
non-ongoing scheme from being turned face down (704.6e). -/
def isTriggeredEntry (entry : Nat × Nat) : Bool :=
  entry.2 != 0 && (entry.2 % 2 == 0 || isKT entry || isCasc entry)

def isSchemeTrigger (g : Game) (entry : Nat × Nat) : Bool :=
  isTriggeredEntry entry &&
    (objById g entry.1).any (fun o => o.zone == .command && o.p.ctype.testBit SB.CT.scheme)

def schemeTriggerOutstanding (s : WG) : Bool :=
  s.stack.any (isSchemeTrigger s.g) || s.pend.any (fun w => isSchemeTrigger s.g w.ab)

def schemeToClear (g : Game) (owner id : Nat) : Bool :=
  ownedCommandScheme g owner id && !ongoing g id &&
    !g.down.any (fun row => row.1 == id)

/-- Bottom the owner's eligible schemes in their existing face-up order.
No abandon or zone-change event is generated. -/
def clearSchemesFor (owner : Nat) (g : Game) : Game :=
  let faceUp := ups g kScheme owner
  let ids := faceUp.filter (schemeToClear g owner)
  if ids.isEmpty then g else
    { g with
      ext := setL deckTag kScheme owner (deck g kScheme owner ++ ids)
        (setL upTag kScheme owner (faceUp.filter (fun id => !schemeToClear g owner id)) g.ext)
      down := g.down ++ ids.map fdRow }

def clearSchemes (s : WG) : Game :=
  if schemeTriggerOutstanding s then s.g
  else (List.range s.g.pls.length).foldl (fun g owner =>
    if archenemy g owner then clearSchemesFor owner g else g) s.g

theorem clearSchemes_blocked (s : WG) (h : schemeTriggerOutstanding s = true) :
    clearSchemes s = s.g := by simp [clearSchemes, h]

theorem clearSchemesFor_book (owner : Nat) : BookOnly (clearSchemesFor owner) := by
  intro g
  unfold clearSchemesFor
  dsimp only
  split <;> simp

theorem clearSchemes_book (s : WG) :
    (clearSchemes s).objs = s.g.objs ∧ (clearSchemes s).fresh = s.g.fresh ∧
      (clearSchemes s).pls = s.g.pls ∧ (clearSchemes s).outside = s.g.outside ∧
      (clearSchemes s).ctleffs = s.g.ctleffs ∧ (clearSchemes s).team = s.g.team := by
  unfold clearSchemes
  split
  · simp
  · have frame := foldl_book (fun owner g => if archenemy g owner then clearSchemesFor owner g else g)
      (fun owner g => by
        dsimp only
        split
        · exact clearSchemesFor_book owner g
        · simp) (List.range s.g.pls.length) s.g
    have sameFresh : ∀ (owners : List Nat) (g : Game),
        (owners.foldl (fun g owner => if archenemy g owner then clearSchemesFor owner g else g) g).fresh =
          g.fresh := by
      intro owners
      induction owners with
      | nil => intro g; rfl
      | cons owner rest ih =>
        intro g
        rw [List.foldl_cons, ih]
        split
        · unfold clearSchemesFor
          dsimp only
          split <;> rfl
        · rfl
    exact ⟨frame.1, sameFresh _ _, frame.2.2.1, frame.2.2.2.1,
      congrArg Prod.fst frame.2.2.2.2, congrArg (fun x => x.2.1) frame.2.2.2.2⟩

theorem clearSchemesFor_order (owner : Nat) (g : Game) :
    let next := clearSchemesFor owner g
    let faceUp := ups g kScheme owner
    let ids := faceUp.filter (schemeToClear g owner)
    deck next kScheme owner = deck g kScheme owner ++ ids ∧
      ups next kScheme owner = faceUp.filter (fun id => !schemeToClear g owner id) ∧
      next.down = g.down ++ ids.map fdRow ∧ next.evs = g.evs := by
  dsimp only
  unfold clearSchemesFor
  dsimp only
  split
  · rename_i h
    have empty : (List.filter (schemeToClear g owner) (ups g kScheme owner)) = [] := by
      simpa using h
    have keep : (ups g kScheme owner).filter (fun id => !schemeToClear g owner id) =
        ups g kScheme owner := by
      apply List.filter_eq_self.mpr
      intro id mem
      have := List.filter_eq_nil_iff.mp empty id mem
      simpa using this
    simp [empty, keep]
  · simp only [deck, ups, getL_setL, getL_setL_tag deckTag upTag _ _ _ _ _ _ (by decide), and_self]

theorem clearSchemesFor_keeps_ongoing (owner id : Nat) (g : Game)
    (up : id ∈ ups g kScheme owner) (h : ongoing g id = true) :
    id ∈ ups (clearSchemesFor owner g) kScheme owner := by
  have kept := (clearSchemesFor_order owner g).2.1
  rw [kept]
  exact List.mem_filter.mpr ⟨up, by simp [schemeToClear, h]⟩

private def motionSequence (player : Nat) : Nat → Game → Game
  | 0, g => g
  | count + 1, g => motionSequence player count (setMotion player g)

private def setMotionE (pl : Nat) : EffI :=
  .gen (turnUpH kScheme pl) (fun g => { setMotion pl g with objs := g.objs })
    (turnUpH_kept kScheme pl) (turnUp_book kScheme pl)

private theorem setMotionE_run (pl : Nat) (g : Game) : (setMotionE pl).run g = setMotion pl g := by
  simp only [setMotionE, EffI.run, genRun, setMotion]
  rw [← turnUp_objs]

private def motionSequenceE (player : Nat) : Nat → EffI
  | 0 => .prims 0 []
  | count + 1 => .seq (setMotionE player) (motionSequenceE player count)

private theorem motionSequenceE_run (player count : Nat) (g : Game) :
    (motionSequenceE player count).run g = motionSequence player count g := by
  induction count generalizing g with
  | zero => rfl
  | succ count ih =>
    simp only [motionSequenceE, EffI.run, setMotionE_run, motionSequence, ih]

/-- 701.32c: an instruction to set multiple schemes in motion performs
separate moves, in top-of-deck order. -/
def setSchemesInMotion (player count : Nat) : EffI :=
  .look (fun g =>
    if archenemy g player && ((deck g kScheme player).take count).all (ownedCommandScheme g player)
    then 1 else 0)
    (fun n => if n = 1 then motionSequenceE player count else .prims 0 [])

private theorem motionSequence_order (player : Nat) (count : Nat) (g : Game) :
    let next := motionSequence player count g
    let cards := deck g kScheme player
    deck next kScheme player = cards.drop count ∧
      ups next kScheme player = ups g kScheme player ++ cards.take count ∧
      next.evs = g.evs ++ (cards.take count).map (fun id =>
        Event.ext evTag [(kScheme : Int), (player : Int), Int.ofNat id]) := by
  induction count generalizing g with
  | zero => simp [motionSequence]
  | succ count ih =>
    cases cards : deck g kScheme player with
    | nil =>
      have unchanged : setMotion player g = g := by simp [setMotion, turnUp, cards]
      simpa [motionSequence, unchanged, cards] using ih g
    | cons id tail =>
      have deckAfter : deck (setMotion player g) kScheme player = tail := by
        unfold setMotion turnUp
        rw [cards]
        simp only [deck, getL_setL_tag upTag deckTag _ _ _ _ _ _ (by decide), getL_setL]
      have upAfter : ups (setMotion player g) kScheme player = ups g kScheme player ++ [id] := by
        simp [setMotion, turnUp, cards, ups, getL_setL]
      have eventAfter : (setMotion player g).evs =
          g.evs ++ [Event.ext evTag [(kScheme : Int), (player : Int), (id : Int)]] := by
        simp [setMotion, turnUp, cards]
      simpa [motionSequence, cards, deckAfter, upAfter, eventAfter, List.append_assoc] using
        ih (setMotion player g)

theorem setSchemesInMotion_order (player count : Nat) (g : Game)
    (arch : archenemy g player = true)
    (valid : ((deck g kScheme player).take count).all (ownedCommandScheme g player) = true) :
    let next := (setSchemesInMotion player count).run g
    let cards := deck g kScheme player
    deck next kScheme player = cards.drop count ∧
      ups next kScheme player = ups g kScheme player ++ cards.take count ∧
      next.evs = g.evs ++ (cards.take count).map (fun id =>
        Event.ext evTag [(kScheme : Int), (player : Int), Int.ofNat id]) := by
  simp only [setSchemesInMotion, EffI.run, arch, valid, Bool.and_self, ite_true, motionSequenceE_run]
  exact motionSequence_order player count g

theorem setSchemesInMotion_refused (player count : Nat) (g : Game)
    (invalid : (archenemy g player &&
      ((deck g kScheme player).take count).all (ownedCommandScheme g player)) = false) :
    (setSchemesInMotion player count).run g = g := by
  simp only [setSchemesInMotion, EffI.run, invalid, Bool.false_eq_true, ite_false, Nat.zero_ne_one]
  rfl

/-- 701.32b: when an instruction names an already face-up scheme,
setting it in motion emits a new event while leaving it face up. -/
def setFaceUpSchemeInMotion (player id : Nat) : EffI :=
  .book (fun g =>
    if archenemy g player && ownedCommandScheme g player id && (ups g kScheme player).contains id then
      { g with evs := g.evs ++ [Event.ext evTag [(kScheme : Int), (player : Int), (id : Int)]] }
    else g) (by intro g; dsimp only; split <;> simp)

theorem setFaceUpSchemeInMotion_event (player id : Nat) (g : Game)
    (arch : archenemy g player = true) (valid : ownedCommandScheme g player id = true)
    (up : id ∈ ups g kScheme player) :
    (setFaceUpSchemeInMotion player id).run g =
      { g with evs := g.evs ++ [Event.ext evTag [(kScheme : Int), (player : Int), (id : Int)]] } := by
  simp [setFaceUpSchemeInMotion, EffI.run, arch, valid, up]

theorem setFaceUpSchemeInMotion_refused (player id : Nat) (g : Game)
    (invalid : (archenemy g player && ownedCommandScheme g player id &&
      (ups g kScheme player).contains id) = false) :
    (setFaceUpSchemeInMotion player id).run g = g := by
  simp only [setFaceUpSchemeInMotion, EffI.run, invalid, Bool.false_eq_true, ite_false]

/-- Put a successfully reissued scheme on its owner's deck under its
new ID. The old face and look permissions do not carry over. -/
def bottomNewScheme (owner old new : Nat) (g : Game) : Game :=
  if g.objs.any (fun o => o.p.id == new && o.zone == .command) then
    { g with
      ext := setL deckTag kScheme owner (deck g kScheme owner ++ [new])
        (setL upTag kScheme owner ((ups g kScheme owner).erase old) g.ext)
      down := (g.down.filter (·.1 != old)) ++ [fdRow new]
      dlook := g.dlook.filter (·.2 != old)
      evs := g.evs ++ [Event.ext botTag [(kScheme : Int), (owner : Int), (new : Int)]] }
  else g

private theorem bottomNewScheme_book (owner old new : Nat) : BookOnly (bottomNewScheme owner old new) := by
  intro g
  unfold bottomNewScheme
  split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

def abandonOwner (g : Game) (id : Nat) : Option Nat := do
  let o ← objById g id
  if archenemy g o.owner && o.zone == .command && o.p.ctype.testBit SB.CT.scheme &&
      !o.token && ongoing g id && (ups g kScheme o.owner).contains id then some o.owner else none

/-- 701.33 and 400.9: only a face-up ongoing scheme can be abandoned.
Its owner bottoms the new face-down command-zone object. -/
def abandonScheme (id : Nat) : EffI :=
  .look (fun g => ((abandonOwner g id).map (· + 1)).getD 0) fun
    | 0 => .prims 0 []
    | owner + 1 => .bind (.move id .command)
        (fun new => .book (bottomNewScheme owner id new) (bottomNewScheme_book owner id new))

theorem abandonScheme_run (g : Game) (id owner : Nat) (ready : abandonOwner g id = some owner) :
    (abandonScheme id).run g = bottomNewScheme owner id g.fresh ((EffI.move id .command).run g) := by
  simp [abandonScheme, EffI.run, ready]

/-- the planar die's faces (107.11, 107.12, 901.3; HOLE W4-1: which natural result is which face is
the die's printing; one {CHAOS} face, one {PW} face, four blank) -/
def pdChaos : Nat := 1
def pdPW : Nat := 6

/-- what rolling the planar die logs (706.7, 901.9a-d): the roll itself (kind 2 = the planar die, so
"whenever a player rolls one or more dice" triggers, 901.9d), then chaos or the {PW} face -/
def pdEvs (pl r : Nat) : List Event :=
  [Event.roll pl 6 r 2] ++ (if r = pdChaos then [Event.ext chaosTag [(pl : Int)]] else [])
    ++ (if r = pdPW then [Event.ext pwTag [(pl : Int)]] else [])

/-- An effect can roll the planar die without taking the paid special action.
The face selects a planar event, and the effect receives no numeric result. -/
def rollPlanar (player : Nat) : EffI :=
  .book (fun g =>
    { g with evs := g.evs ++ pdEvs player (g.dieO g.nRand 6), nRand := g.nRand + 1 })
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

def planarRollTag : Nat := 98

/-- Count the player's own special-action planar rolls during this turn. -/
def planarRollCount (g : Game) (turn player : Nat) : Nat :=
  (g.evs.filter (fun event => event == Event.ext planarRollTag [(turn : Int), (player : Int)])).length

/-- 116.2i / 901.9: the planar die as a special action: the active player, holding priority, in a main
phase of their turn, with the stack empty, in a Planechase game; one die roll (Game.dieO, nRand) -/
def planarDie : SAct where
  ok := fun pos g pl => (pos.step == .main1 || pos.step == .main2) && seatAllowed g pos.active pl && planechase g
  se := true
  nr := fun _ _ => 1
  ev := fun pl g => pdEvs pl (g.dieO g.nRand 6)
  fee := fun pos g pl => some { colored := {}, generic := planarRollCount g pos.turn pl }
  turnEvent := fun pos pl => some (Event.ext planarRollTag [(pos.turn : Int), (pl : Int)])

/-- the ids stored in rows of kind k under tag t, any owner -/
def idsK (e : Nat → List (List Int)) (t k : Nat) : List Nat :=
  ((e t).filter (fun r => r.head? == some (k : Int))).flatMap (fun r => (r.drop 2).map Int.toNat)

def hasType (v : GV) (i c : Nat) : Bool := v.objs.any (fun o => o.p.id == i && o.p.ctype.testBit c)

/-- 901.8: the planeswalking ability (inherent): when the planar die comes up {PW}, it triggers for the
player who rolled -/
def pwRow : GV → Event → List (Nat × Nat) := fun _ e =>
  match e with
  | .ext t a => if t = pwTag then (a.head?.map (fun p => (p.toNat, p.toNat))).toList else []
  | _ => []

/-- Adopt the new command-zone ID before putting the face-up record on its
deck's bottom. The update is conditional on the same-zone move succeeding. -/
private def replacePlanarUp (owner old new : Nat) (g : Game) : Game :=
  if new < g.fresh && (objById g new).any (fun o => o.zone == .command) then
    let ids := (ups g kPlanar owner).map (fun id => if id == old then new else id)
    { g with ext := setL upTag kPlanar owner ids g.ext }
  else g

private theorem replacePlanarUp_book (owner old new : Nat) : BookOnly (replacePlanarUp owner old new) := by
  intro g
  unfold replacePlanarUp
  split <;> simp

/-- 311.6 and 312.6: turning the face-up plane or phenomenon down makes it
a new object, even though the card remains in the command zone. -/
def renewPlanarAt (owner position : Nat) : EffI :=
  .look (fun g => (ups g kPlanar owner).getD position 0) fun old =>
    .look (fun g => if (ups g kPlanar owner)[position]? == some old &&
        (objById g old).any (fun o => o.zone == .command &&
          (o.p.ctype.testBit SB.CT.plane || o.p.ctype.testBit SB.CT.phenomenon)) then 1 else 0) fun ready =>
      if ready = 1 then
        .bind (.move old .command) (fun new => .book (replacePlanarUp owner old new)
          (replacePlanarUp_book owner old new))
      else .prims 0 []

theorem renewPlanarAt_run (g : Game) (owner position old : Nat)
    (entry : (ups g kPlanar owner)[position]? = some old)
    (ready : (objById g old).any (fun o => o.zone == .command &&
      (o.p.ctype.testBit SB.CT.plane || o.p.ctype.testBit SB.CT.phenomenon)) = true) :
    (renewPlanarAt owner position).run g =
      replacePlanarUp owner old g.fresh ((EffI.move old .command).run g) := by
  have key : (ups g kPlanar owner).getD position 0 = old := by
    simp [List.getD, entry]
  simp [renewPlanarAt, EffI.run, key, entry, ready]

private def renewPlanarSeat (owner : Nat) : EffI :=
  .look (fun g => (ups g kPlanar owner).length) fun count =>
    (List.range count).foldr (fun position rest => .seq (renewPlanarAt owner position) rest) (.prims 0 [])

def renewPlanarObjects : EffI :=
  .look (fun g => g.pls.length) fun seats =>
    (List.range seats).foldr (fun owner rest => .seq (renewPlanarSeat owner) rest) (.prims 0 [])

/-- 901.8: the resolved planeswalking ability renews the departing object
identities, returns those cards, and reveals the next card. -/
def planeswalkingEffect (player : Nat) : EffI :=
  .seq renewPlanarObjects
    (.gen (planeswalkH player) (fun g => { planeswalk player g with objs := g.objs })
      (fun g => turnUpH_kept _ _ _) (planeswalk_book player))

theorem planeswalkingEffect_run (player : Nat) (g : Game) :
    (planeswalkingEffect player).run g = planeswalk player (renewPlanarObjects.run g) := by
  simp only [planeswalkingEffect, EffI.run, genRun]
  rw [← planeswalk_objs]

private theorem same_planar_id :
    ∀ (objects : List GO), List.Pairwise (fun (a b : GO) => a.p.id ≠ b.p.id) objects →
      ∀ a ∈ objects, ∀ b ∈ objects, a.p.id = b.p.id → a = b
  | [], _, _, ha, _, _, _ => by simp at ha
  | x :: rest, unique, a, ha, b, hb, same => by
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp unique
    rcases List.mem_cons.mp ha with ha | ha
    · subst a
      rcases List.mem_cons.mp hb with hb | hb
      · exact hb.symm
      · exact (head b hb same).elim
    · rcases List.mem_cons.mp hb with hb | hb
      · subst b
        exact (head a ha same.symm).elim
      · exact same_planar_id rest tail a ha b hb same

private theorem firstTo_command_zt (q : GO → Bool) (fresh : Nat) :
    ∀ (objects : List GO),
      (∀ o ∈ objects, q o = true → o.zone = .command) →
      ∀ r, firstTo q .command fresh objects = some r → r.1.map zt = objects.map zt
  | [], _, _, found => by simp [firstTo] at found
  | o :: rest, command, r, found => by
    by_cases selected : q o = true
    · simp only [firstTo, selected, ite_true, Option.some.injEq] at found
      subst r
      simp [zt, command o (by simp) selected]
    · simp only [firstTo, selected, ite_false] at found
      obtain ⟨next, picked, rfl⟩ := Option.map_eq_some_iff.mp found
      have zones := firstTo_command_zt q fresh rest (fun x mem hit => command x (by simp [mem]) hit)
        next picked
      simp [zones]

private theorem planar_move_zt (g : Game) (old : Nat) (o : GO) (found : objById g old = some o)
    (command : o.zone = .command) (unique : Valid₂ g) :
    ((EffI.move old .command).run g).objs.map zt = g.objs.map zt := by
  let query := fun x : GO => x.zone != .stack && (canMoveCard .command x && x.p.id == old)
  have selectsCommand : ∀ x ∈ g.objs, query x = true → x.zone = .command := by
    intro x mem hit
    have id : x.p.id = old := by
      simp only [query, Bool.and_eq_true, beq_iff_eq] at hit
      exact hit.2.2
    have foundId : o.p.id = old := by simpa [objById] using List.find?_some found
    have same := same_planar_id g.objs (List.pairwise_map.mp unique) x mem o
      (List.mem_of_find?_eq_some found) (id.trans foundId.symm)
    simpa [same] using command
  simp only [EffI.run, reduceCtorEq, or_self, ite_false, StickerClock.renewMoved]
  rw [entZ_other _ _ _ (by decide)]
  change (moveFirst query .command g).objs.map zt = g.objs.map zt
  unfold moveFirst
  split
  · rfl
  · exact firstTo_command_zt query g.fresh g.objs selectsCommand _ ‹_›

private def keepsPlanarZones (e : EffI) : Prop :=
  ∀ g, Valid12 g → (e.run g).objs.map zt = g.objs.map zt

private theorem renewPlanarAt_zt (owner position : Nat) : keepsPlanarZones (renewPlanarAt owner position) := by
  intro g valid
  cases entry : (ups g kPlanar owner)[position]? with
  | none => simp [renewPlanarAt, EffI.run, entry, runPrims]
  | some old =>
    have key : (ups g kPlanar owner).getD position 0 = old := by simp [List.getD, entry]
    by_cases ready : (objById g old).any (fun o => o.zone == .command &&
        (o.p.ctype.testBit SB.CT.plane || o.p.ctype.testBit SB.CT.phenomenon)) = true
    · cases found : objById g old with
      | none => simp [found] at ready
      | some o =>
        have checks : (o.zone == .command &&
            (o.p.ctype.testBit SB.CT.plane || o.p.ctype.testBit SB.CT.phenomenon)) = true := by
          simpa only [found, Option.any_some] using ready
        have command : o.zone = .command := by
          simp only [Bool.and_eq_true, beq_iff_eq] at checks
          exact checks.1
        have zones := planar_move_zt g old o found command valid.2
        rw [renewPlanarAt_run g owner position old entry ready]
        unfold replacePlanarUp
        split <;> exact zones
    · simp [renewPlanarAt, EffI.run, key, entry, ready, runPrims]

private theorem planarSeq_zt (a b : EffI) (ha : keepsPlanarZones a) (hb : keepsPlanarZones b) :
    keepsPlanarZones (.seq a b) := fun g valid =>
  (hb (a.run g) (a.valid g valid)).trans (ha g valid)

private theorem planarFold_zt (f : Nat → EffI) (hf : ∀ i, keepsPlanarZones (f i))
    (ids : List Nat) : keepsPlanarZones (ids.foldr (fun i rest => .seq (f i) rest) (.prims 0 [])) := by
  induction ids with
  | nil => intro g _; rfl
  | cons i rest ih => exact planarSeq_zt _ _ (hf i) ih

private theorem renewPlanarSeat_zt (owner : Nat) : keepsPlanarZones (renewPlanarSeat owner) :=
  fun g _ => planarFold_zt (renewPlanarAt owner) (renewPlanarAt_zt owner) _ g ‹_›

private theorem renewPlanarObjects_zt : keepsPlanarZones renewPlanarObjects :=
  fun g _ => planarFold_zt renewPlanarSeat renewPlanarSeat_zt _ g ‹_›

theorem planeswalkingEffect_zt (player : Nat) : keepsPlanarZones (planeswalkingEffect player) := by
  intro g valid
  rw [planeswalkingEffect_run, ← renewPlanarObjects_zt g valid, planeswalk_objs, List.map_map]
  apply List.map_congr_left
  intro o _
  let next := renewPlanarObjects.run g
  have keeps := turnUpH_kept kPlanar (planarDeckSlot next player) (planarBottomed player next) o
  change zt (planeswalkH player next o) = zt o
  unfold zt planeswalkH
  rw [keeps.2.1, keeps.2.2.1]

/-- 901.6: during a turn the active player is the planar controller while
they are live. If they leave, use the next live seat in turn order. -/
private def planarTurnSeat (v : GV) : Nat :=
  let live := fun player => (v.pls[player]?).any (fun state => !state.lost)
  if live v.apl then v.apl
  else
    let seat := fun offset => (v.apl + offset + 1) % v.pls.length
    let next := (List.range v.pls.length).find? (fun offset => live (seat offset))
    (next.map seat).getD v.apl

/-- 805.2 / 901.12b: pregame records each Two-Headed Giant seat's primary player. -/
def planarPrimaryTag : Nat := 108

def planarPrimary (v : GV) (seat : Nat) : Nat :=
  match (v.ext planarPrimaryTag).find? (fun row => row.head? == some (seat : Int)) with
  | some [_, primary] =>
    if (v.pls[primary.toNat]?).any (fun player => !player.lost) then primary.toNat else seat
  | _ => seat

def planarController (v : GV) : Nat := planarPrimary v (planarTurnSeat v)

theorem planarController_active (v : GV) (player : SB.Pl)
    (hp : v.pls[v.apl]? = some player) (hlive : player.lost = false) :
    planarController v = planarPrimary v v.apl := by
  simp [planarController, planarTurnSeat, hp, hlive]

theorem planarController_next (v : GV) (offset : Nat)
    (dead : (v.pls[v.apl]?).any (fun player => !player.lost) = false)
    (chosen : (List.range v.pls.length).find? (fun i =>
      (v.pls[(v.apl + i + 1) % v.pls.length]?).any (fun player => !player.lost)) = some offset) :
    planarController v = planarPrimary v ((v.apl + offset + 1) % v.pls.length) := by
  simp [planarController, planarTurnSeat, dead, chosen]

/-- 901.12c: the players referred to by "you" on a plane or phenomenon.
The ability retains a single controller for stack and priority purposes. -/
def planarYou (g : Game) (controller : Nat) : List Nat :=
  if sharedPoison g then mates g controller else [controller]

theorem planarYou_shared (g : Game) (controller seat : Nat) (h : sharedPoison g = true) :
    seat ∈ planarYou g controller ↔ seat < g.pls.length ∧ teamOf g seat = teamOf g controller := by
  simp [planarYou, h, mates]

theorem planarYou_ordinary (g : Game) (controller : Nat) (h : sharedPoison g = false) :
    planarYou g controller = [controller] := by
  simp [planarYou, h]

/-- 701.31a: a planeswalk requires a live planar controller in a Planechase game. -/
def canPlaneswalk (g : Game) (player : Nat) : Bool :=
  planechase g && liveP g player && player == planarController g.view

def planeswalkBy (player : Nat) : EffI :=
  .look (fun g => if canPlaneswalk g player then 1 else 0)
    (fun allowed => if allowed = 1 then planeswalkingEffect player else .prims 0 [])

theorem planeswalkBy_run (player : Nat) (g : Game) :
    (planeswalkBy player).run g =
      if canPlaneswalk g player then planeswalk player (renewPlanarObjects.run g) else g := by
  cases allowed : canPlaneswalk g player <;> simp [planeswalkBy, EffI.run, runPrims, allowed, ← planeswalkingEffect_run]

theorem planeswalkBy_forbidden (player : Nat) (g : Game)
    (blocked : planechase g = false ∨ liveP g player = false ∨ player ≠ planarController g.view) :
    (planeswalkBy player).run g = g := by
  rcases blocked with h | h | h <;> simp [planeswalkBy_run, canPlaneswalk, h]

/-- 311.7/901.9b: "whenever chaos ensues": each face-up plane's chaos ability triggers, controlled by the
planar controller (the active player, 311.5/901.6) -/
def chaosRow : GV → Event → List (Nat × Nat) := fun v e =>
  match e with
  | .ext t [_, id] => if t = chaosTag && hasType v id.toNat SB.CT.plane then [(planarController v, id.toNat)] else []
  | .ext t [_] => if t = chaosTag then
      ((idsK v.ext upTag kPlanar).filter (fun i => hasType v i SB.CT.plane)).map (fun i => (planarController v, i))
    else []
  | _ => []

/-- 311.7: a resolving instruction can cause chaos for all face-up planes
or for one named plane, including a publicly revealed plane in a planar deck. -/
def chaosInstruction (target : Option Nat) : EffI :=
  .book (fun g =>
    let payload := match target with
      | none => some [(g.apl : Int)]
      | some id =>
        let faceUp := (idsK g.ext upTag kPlanar).contains id
        let revealed := (idsK g.ext deckTag kPlanar).contains id && g.rvl.contains (id, none)
        if hasType g.view id SB.CT.plane && (faceUp || revealed) then
          some [(g.apl : Int), (id : Int)]
        else none
    { g with evs := g.evs ++ (payload.map (Event.ext chaosTag)).toList })
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- 312.5: "when you encounter [this phenomenon]": it triggers when it is turned face up (planeswalked
to), controlled by the planar controller -/
def encRow : GV → Event → List (Nat × Nat) := fun v e =>
  match e with
  | .ext t a => if t = evTag ∧ a.head? = some (kPlanar : Int) then
      ((a.drop 2).map Int.toNat).filter (fun i => hasType v i SB.CT.phenomenon) |>.map (fun i => (planarController v, i)) else []
  | _ => []

/-- The registered row distinguishes the inherent planeswalking ability
from other game-trigger rows on the stack. -/
abbrev planeswalkingRowTag := Gm.planeswalkingRowTag

def isPlaneswalkingEntry (g : Game) (entry : Nat × Nat) : Bool :=
  isGT entry && (g.ext planeswalkingRowTag).contains [(ktJ entry : Int)]

/-- Configure the planar special action and the planeswalking trigger
together. When chaos card data is supplied, register its row immediately after
the planeswalking row. Encounter card data, when present, uses the next row.
Card effects can resolve references to “you” with `planarYou`. -/
def configurePlanechase (rules : Rules) (actionKey : Nat) (g : Game)
    (chaos : Option (Nat → Nat → EffI) := none)
    (encounter : Option (Nat → Nat → EffI) := none) : Option (Rules × Game) :=
  let row := g.gT.length
  let chaosRows := (chaos.map fun _ => chaosRow).toList
  let encounterRow := row + 1 + chaosRows.length
  let rows := pwRow :: (chaosRows ++ (encounter.map fun _ => encRow).toList)
  if planechase g && row + rows.length ≤ 64 && rules.table.n ≤ 64 then
    some ({ rules with
      sa := fun key => if key = actionKey then planarDie else rules.sa key
      eff := fun entry =>
        if isGT entry && ktJ entry == row then planeswalkBy (ktC entry)
        else if chaos.isSome && isGT entry && ktJ entry == row + 1 then
          (chaos.map fun effect => effect (ktC entry) (ktX entry)).getD (rules.eff entry)
        else if isGT entry && ktJ entry == encounterRow then
          (encounter.map fun effect => effect (ktC entry) (ktX entry)).getD (rules.eff entry)
        else rules.eff entry },
      { g with
        gT := g.gT ++ rows
        ext := fun tag => if tag = planeswalkingRowTag then [[(row : Int)]] else g.ext tag })
  else none

/-- 701.32b/314.5: "when you set this scheme in motion" triggers when the scheme is turned face up off the
scheme deck, controlled by its owner -/
def motionRow : GV → Event → List (Nat × Nat) := fun _ e =>
  match e with
  | .ext t a => if t = evTag ∧ a.head? = some (kScheme : Int) then
      ((a.drop 2).map Int.toNat).map (fun i => ((a.getD 1 0).toNat, i)) else []
  | _ => []

/-! ## Opening Attractions (701.51, 718.3) -/

/-- Event payload: the player opening the Attraction and its new battlefield identity. -/
def attractionOpenedTag : Nat := 109

def attractionOpened : Event → Option (Nat × Nat)
  | .ext tag [player, id] =>
    if tag = attractionOpenedTag ∧ 0 ≤ player ∧ 0 ≤ id then some (player.toNat, id.toNat) else none
  | _ => none

def attractionCard (o : GO) : Bool :=
  o.p.ctype.testBit SB.CT.artifact && o.p.subs.contains Sub.attraction && !o.token && !o.copy

def attractionTop (g : Game) (player : Nat) : Option Nat :=
  if liveP g player then
    (deck g kAttr player).head?.filter (fun id => (objById g id).any (fun o =>
      o.zone == .command && o.owner == player && attractionCard o))
  else none

def attractionDeckExit (g : Game) (old start : Nat) : Option Event :=
  (g.evs.drop start).find? fun
    | .zone id _ .command _ => id == old
    | _ => false

/-- Remove the card that actually moved, even if a replacement changed its
destination. Only arrival on the battlefield completes the open action. -/
def finishOpenAttraction (player old start : Nat) (g : Game) : Game :=
  match attractionDeckExit g old start with
  | some (.zone _ new .command destination) =>
    { g with
      ext := setL deckTag kAttr player ((deck g kAttr player).erase old) g.ext
      down := g.down.filter (·.1 != old)
      evs := if destination = .battlefield then
        g.evs ++ [.ext attractionOpenedTag [(player : Int), (new : Int)]]
      else g.evs }
  | _ => g

theorem finishOpenAttraction_book (player old start : Nat) : BookOnly (finishOpenAttraction player old start) := by
  intro g
  unfold finishOpenAttraction
  split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

/-- Open the top Attraction via the normal zone change, including entry
replacements. The completion event is conditional on the actual destination. -/
def openAttraction (player : Nat) : EffI :=
  .look (fun g => ((attractionTop g player).map Nat.succ).getD 0) fun
    | 0 => .prims 0 []
    | old + 1 =>
      .look (fun g => g.evs.length) fun start =>
        .seq (.move old .battlefield)
          (.book (finishOpenAttraction player old start) (finishOpenAttraction_book player old start))

theorem openAttraction_empty (player : Nat) (g : Game) (empty : deck g kAttr player = []) :
    (openAttraction player).run g = g := by
  by_cases live : liveP g player <;> simp [openAttraction, attractionTop, live, empty, EffI.run, runPrims]

theorem openAttraction_moves_top (player old : Nat) (g : Game) (top : attractionTop g player = some old) :
    (openAttraction player).run g =
      finishOpenAttraction player old g.evs.length ((EffI.move old .battlefield).run g) := by
  simp only [openAttraction, top, Option.map_some, Option.getD_some, EffI.run]

theorem finishOpenAttraction_entered (player old start new : Nat) (g : Game)
    (entered : attractionDeckExit g old start = some (.zone old new .command .battlefield)) :
    (finishOpenAttraction player old start g).evs =
      g.evs ++ [.ext attractionOpenedTag [(player : Int), (new : Int)]] := by
  simp [finishOpenAttraction, entered]

theorem finishOpenAttraction_replaced (player old start new : Nat) (g : Game) (dest : Zone)
    (moved : attractionDeckExit g old start = some (.zone old new .command dest))
    (elsewhere : dest ≠ .battlefield) :
    (finishOpenAttraction player old start g).evs = g.evs := by
  simp [finishOpenAttraction, moved, elsewhere]

theorem finishOpenAttraction_prevented (player old start : Nat) (g : Game)
    (stayed : attractionDeckExit g old start = none) :
    finishOpenAttraction player old start g = g := by
  simp [finishOpenAttraction, stayed]

/-- Per-card lit numbers, keyed by a physical card's existing object ID. -/
def attractionLightsTag : Nat := 110

def withAttractionLights (g : Game) (card : Nat) (lights : List Nat) : Game :=
  { g with ext := fun tag =>
    if tag = attractionLightsTag then
      (g.ext tag).filter (fun row => row.head? != some (card : Int)) ++
        [(card : Int) :: lights.map Int.ofNat]
    else g.ext tag }

/-- Follow zone changes back to the object's printed card. This also reads
the printed data of the source when a copy effect supplies its key. -/
def attractionPrintKey (v : GV) (o : GO) : Nat :=
  v.evs.foldr (fun event id => match event with
    | .zone old new _ _ => if new == id then old else id
    | _ => id) (o.p.pk.getD o.p.id)

/-- 718.1: cards sharing an English name may have different lit numbers.
Name-keyed records remain supported for decks without per-card records. -/
def lit (v : GV) (o : GO) (r : Nat) : Bool :=
  let card := attractionPrintKey v o
  match (v.ext attractionLightsTag).find? (fun row => row.head? == some (card : Int)) with
  | some row => (row.drop 1).contains (r : Int)
  | none => (v.ext litTag).any
      (fun row => row.head? == some (o.p.name : Int) && (row.drop 1).contains (r : Int))

theorem lit_withAttractionLights (g : Game) (o : GO) (card result : Nat) (lights : List Nat)
    (physical : attractionPrintKey g.view o = card) :
    lit (withAttractionLights g card lights).view o result = true ↔ result ∈ lights := by
  have key : attractionPrintKey (withAttractionLights g card lights).view o = card := physical
  have absent : ((g.ext attractionLightsTag).filter
      (fun row => row.head? != some (card : Int))).find?
        (fun row => row.head? == some (card : Int)) = none := by
    apply List.find?_eq_none.mpr
    intro row mem
    simpa using (List.mem_filter.mp mem).2
  have selected : ((withAttractionLights g card lights).view.ext attractionLightsTag).find?
      (fun row => row.head? == some (card : Int)) = some ((card : Int) :: lights.map Int.ofNat) := by
    change ((g.ext attractionLightsTag).filter (fun row => row.head? != some (card : Int)) ++
      [(card : Int) :: lights.map Int.ofNat]).find? (fun row => row.head? == some (card : Int)) = _
    rw [List.find?_append, absent]
    simp
  simp only [lit, key, selected]
  simp only [List.drop_succ_cons, List.drop_zero, List.contains_iff_mem, List.mem_map]
  constructor
  · rintro ⟨value, member, eq⟩
    have same : value = result := Int.ofNat.inj eq
    simpa [same] using member
  · intro member
    exact ⟨result, member, rfl⟩

/-- 718.5 / 702.159a: a visit trigger requires a roll to visit and a lit number. -/
def visitRow : GV → Event → List (Nat × Nat) := fun v e =>
  match e with
  | .roll pl 6 r 1 =>
    (v.objs.filter (fun o => o.zone == .battlefield && o.p.ctrl == pl &&
      o.p.subs.contains Sub.attraction && lit v o r)).map (fun o => (pl, o.p.id))
  | _ => []

theorem visitRow_spec (v : GV) (player result id : Nat) :
    (player, id) ∈ visitRow v (.roll player 6 result 1) ↔
      ∃ o ∈ v.objs, o.p.id = id ∧ o.zone = .battlefield ∧ o.p.ctrl = player ∧
        Sub.attraction ∈ o.p.subs ∧ lit v o result = true := by
  simp only [visitRow, List.mem_map, List.mem_filter, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem, Prod.mk.injEq, true_and]
  constructor
  · rintro ⟨o, ⟨present, ⟨⟨⟨zone, controller⟩, subtype⟩, lights⟩⟩, id⟩
    exact ⟨o, present, id, zone, controller, subtype, lights⟩
  · rintro ⟨o, present, id, zone, controller, subtype, lights⟩
    exact ⟨o, ⟨present, ⟨⟨⟨zone, controller⟩, subtype⟩, lights⟩⟩, id⟩

/-- the inherent rows a Planechase / Archenemy / Attraction game adds to Game.gT -/
def czRows : List (GV → Event → List (Nat × Nat)) := [pwRow, chaosRow, encRow, motionRow, visitRow]

/-! ## the variant turn-based action (Rules.tba): 505.3 set a scheme in motion, 505.5 roll to visit -/

/-- 505.5/718.4: pl controls an Attraction -/
def hasAttr (g : Game) (pl : Nat) : Bool :=
  g.objs.any (fun o => o.zone == .battlefield && o.p.ctrl == pl && o.p.subs.contains Sub.attraction)

def rollVisitG (player : Nat) (g : Game) : Game :=
  { g with evs := g.evs ++ [.roll player 6 (g.dieO g.nRand 6) 1], nRand := g.nRand + 1 }

/-- 701.52a: an instruction to roll to visit uses the same event as the
precombat main-phase roll. A live player may roll even with no Attraction. -/
def rollVisit (player : Nat) : EffI :=
  .book (fun g => if liveP g player then rollVisitG player g else g) (by
    intro g
    dsimp only
    split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem rollVisit_run (player : Nat) (g : Game) (live : liveP g player = true) :
    (rollVisit player).run g = rollVisitG player g := by
  simp [rollVisit, EffI.run, live]

/-- the turn-based action at the beginning of pl's precombat main phase: the archenemy sets the top
scheme in motion (505.3, 703.4e, 904.9); then a player controlling an Attraction rolls to visit (505.5,
718.4: a six-sided die, roll kind 1) -/
def tbaF (pl : Nat) (g : Game) : Game :=
  let g1 := if archenemy g pl && (deck g kScheme pl).head?.any (ownedCommandScheme g pl)
    then setMotion pl g else g
  if hasAttr g1 pl then rollVisitG pl g1 else g1

theorem tbaF_ineligible_scheme (player : Nat) (g : Game)
    (invalid : (archenemy g player && (deck g kScheme player).head?.any (ownedCommandScheme g player)) = false) :
    (tbaF player g).ext = g.ext ∧ (tbaF player g).down = g.down := by
  simp only [tbaF, invalid, Bool.false_eq_true, ite_false]
  split <;> simp [rollVisitG]

def variantTba : SAct where
  ok := fun pos _ _ => pos.step == .main1
  h := fun pl g o =>
    if archenemy g pl && (deck g kScheme pl).head?.any (ownedCommandScheme g pl)
    then turnUpH kScheme pl g o else o
  hh := by
    intro pl g o
    split
    · exact turnUpH_kept _ _ g o
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  stamps := fun pl g =>
    if archenemy g pl && (deck g kScheme pl).head?.any (ownedCommandScheme g pl) then 1 else 0
  e := fun pl g => (tbaF pl g).ext
  ev := fun pl g => (tbaF pl g).evs.drop g.evs.length
  nr := fun pl g => (tbaF pl g).nRand - g.nRand
  dn := fun pl g => (tbaF pl g).down

theorem variantTba_scheme_timestamp (pl id : Nat) (g : Game) (r : List Nat) (o : GO)
    (arch : archenemy g pl = true) (top : deck g kScheme pl = id :: r)
    (valid : ownedCommandScheme g pl id = true) (mem : o ∈ g.objs)
    (same : o.p.id = id) (zone : o.zone = .command) :
    { o with p := { o.p with ts := g.fresh } } ∈ (variantTba.run pl g).objs ∧
      (variantTba.run pl g).fresh = g.fresh + 1 := by
  have accept : (archenemy g pl && (deck g kScheme pl).head?.any (ownedCommandScheme g pl)) = true := by
    simp [arch, top, valid]
  simp only [variantTba, SAct.run, accept, if_true]
  rw [← turnUp_objs]
  exact ⟨(turnUp_timestamp kScheme pl id g r o (.inr rfl) top mem same zone).1, True.intro⟩

/-- Install the variant turn action and the scheme's set-in-motion trigger
lookup in the rules used by the game loop. -/
def configureArchenemy (rules : Rules) (g : Game)
    (motion : Nat → Nat → EffI) : Option (Rules × Game) :=
  let row := g.gT.length
  if row < 64 && rules.table.n ≤ 64 then
    some ({ rules with
      tba := variantTba
      eff := fun entry => if isGT entry && ktJ entry == row then
        motion (ktC entry) (ktX entry) else rules.eff entry },
      { g with gT := g.gT ++ [motionRow] })
  else none

/-- Install the visit trigger and the usual variant turn-based action. -/
def configureAttractions (rules : Rules) (g : Game)
    (visit : Nat → Nat → EffI) : Option (Rules × Game) :=
  let row := g.gT.length
  if row < 64 && rules.table.n ≤ 64 then
    some ({ rules with
      tba := variantTba
      eff := fun entry => if isGT entry && ktJ entry == row then
        visit (ktC entry) (ktX entry) else rules.eff entry },
      { g with gT := g.gT ++ [visitRow] })
  else none

theorem attractions_configured (rules configured : Rules) (g ready : Game) (visit : Nat → Nat → EffI)
    (config : configureAttractions rules g visit = some (configured, ready)) :
    configured.tba = variantTba ∧ ready.gT[g.gT.length]? = some visitRow := by
  unfold configureAttractions at config
  dsimp only at config
  split at config
  · simp only [Option.some.injEq, Prod.mk.injEq] at config
    obtain ⟨rfl, rfl⟩ := config
    exact ⟨rfl, by simp [List.getElem?_append]⟩
  · cases config

/-- The existing main-phase turn action rolls once when the active player
has an Attraction and no scheme is being set in motion. -/
theorem visit_main1 (rules : Rules) (pos : TurnPos) (g : Game)
    (configured : rules.tba = variantTba) (main : pos.step = .main1)
    (noScheme : (archenemy g pos.active &&
      (deck g kScheme pos.active).head?.any (ownedCommandScheme g pos.active)) = false)
    (controls : hasAttr g pos.active = true) :
    (tbaG rules pos g).evs = g.evs ++ [.roll pos.active 6 (g.dieO g.nRand 6) 1] ∧
      (tbaG rules pos g).nRand = g.nRand + 1 := by
  simp only [tbaG, configured, main, variantTba, SAct.run, decide_true, beq_self_eq_true,
    Bool.and_true, if_true, tbaF, noScheme, Bool.false_eq_true, if_false, controls, rollVisitG]
  simp

/-- 703.4g: the step-entry pipeline reads the game after its lore action. -/
theorem visit_after_lore (rules : Rules) (X : RCtx) (pos : TurnPos) (s : WG)
    (configured : rules.tba = variantTba) (main : pos.step = .main1) :
    let g := loreG pos (enterPDN X pos s.g)
    (archenemy g pos.active && (deck g kScheme pos.active).head?.any (ownedCommandScheme g pos.active)) = false →
      hasAttr g pos.active = true →
        (entW0 rules X pos s).g.evs = g.evs ++ [.roll pos.active 6 (g.dieO g.nRand 6) 1] := by
  intro g noScheme controls
  simpa [entW0, main, g] using (visit_main1 rules pos g configured main noScheme controls).1

/-- The variant priority window performs scheme cleanup after normal trigger
announcement. If cleanup affects other rules, settle those before priority. -/
def schemePriorityReady (R : Rules) (s : FC) : Bool :=
  let w := s.cc.c.ps.s
  !s.cc.c.ps.stepDone && !GameLeaveAll.waitF s && !GameLeaveAll.needProt s &&
    !gameOver R.table.n s && !schemeTriggerOutstanding w &&
    (List.range w.g.pls.length).any (fun owner =>
      archenemy w.g owner && (ups w.g kScheme owner).any (schemeToClear w.g owner))

/-- 704.6e turns a non-ongoing scheme face down and puts the new object
on the bottom without an abandon event. -/
private def clearRebornScheme (owner old : Nat) (c : CS) : CS :=
  let g := c.ps.s.g
  match objById g old with
  | some object =>
    if object.zone == .command && schemeToClear g owner old && !object.token then
      let moved := (EffI.move old .command).run g
      setGame { bottomNewScheme owner old g.fresh moved with evs := g.evs } c
    else c
  | none => c

private def clearRebornFor (owner : Nat) (c : CS) : CS :=
  if archenemy c.ps.s.g owner then
    (ups c.ps.s.g kScheme owner).foldl (fun state old => clearRebornScheme owner old state) c
  else c

private def clearRebornSchemes (c : CS) : CS :=
  if schemeTriggerOutstanding c.ps.s then c
  else (List.range c.ps.s.g.pls.length).foldl (fun state owner => clearRebornFor owner state) c

def applySchemeCleanup (s : FC) : FC :=
  { s with cc := prune { s.cc with c := clearRebornSchemes s.cc.c } }

def schemePriority (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (s : FC) : FC :=
  if schemePriorityReady R s then
    GameLeaveAll.annFC R ctr cpy dest tgt legal X (GameLeaveAll.purgeFC R (applySchemeCleanup s))
  else s

theorem schemePriority_waits (R ctr cpy dest tgt legal X) (s : FC)
    (pending : schemeTriggerOutstanding s.cc.c.ps.s = true) :
    schemePriority R ctr cpy dest tgt legal X s = s := by
  simp [schemePriority, schemePriorityReady, pending]

/-- Play one input of an Archenemy game, including its priority cleanup. -/
def archenemyStep (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) (s : FC) (i : FIn) : FC :=
  schemePriority R ctr cpy dest tgt legal X (GameLeaveAll.lstep R ctr cpy dest tgt legal X a s i)

def archenemyRun (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) (is : List FIn) (s : FC) : FC :=
  is.foldl (archenemyStep R ctr cpy dest tgt legal X a) s

private theorem clearRebornScheme_ok (owner old : Nat) (c : CS) (ok : Inv c)
    (stacked : Valid₆ c.ps.s) : Inv (clearRebornScheme owner old c) ∧
      Valid₆ (clearRebornScheme owner old c).ps.s := by
  unfold clearRebornScheme
  dsimp only
  split
  · rename_i object found
    split
    · rename_i selected
      have command : object.zone = .command := by
        simp only [Bool.and_eq_true, beq_iff_eq] at selected
        exact selected.1.1
      let effect : EffI := .move old .command
      let moved := effOf (fun _ => effect) (0, 0) c.ps.s
      let moving : CS := { c with ps.s := moved }
      have typed := effOf_T2 (fun _ => effect) (0, 0) c.ps.s ⟨ok.1, ok.2.1⟩
      have shape := planar_move_zt c.ps.s.g old object found command ok.1.2
      have movedOK : Inv moving := ⟨typed.1, typed.2, tokens_zt _ _ shape ok.2.2⟩
      have movedStack : Valid₆ moved :=
        (v6_iff moved).mpr (effOf_v6x none (fun _ => effect) (0, 0) c.ps.s ((v6_iff c.ps.s).mp stacked))
      let finished := { bottomNewScheme owner old c.ps.s.g.fresh moved.g with evs := c.ps.s.g.evs }
      have frame := bottomNewScheme_book owner old c.ps.s.g.fresh moved.g
      have same : finished.objs = moved.g.objs := frame.1
      have ids : finished.objs.map (fun o => (o.p.id, o.zone)) =
          moved.g.objs.map (fun o => (o.p.id, o.zone)) := by rw [same]
      exact ⟨setGame_inv_of_fresh_le finished moving movedOK ids frame.2.1 (congrArg (List.map zt) same),
        v6_of_back moved _ (keeps_of_map _ _ ids.symm) (fun _ entry _ => entry) movedStack⟩
    · exact ⟨ok, stacked⟩
  · exact ⟨ok, stacked⟩

private theorem clearRebornSchemes_preserves (P : CS → Prop)
    (single : ∀ owner old state, P state → P (clearRebornScheme owner old state))
    (c : CS) (initial : P c) : P (clearRebornSchemes c) := by
  have forOwner (owner : Nat) (state : CS) (ok : P state) : P (clearRebornFor owner state) := by
    have run (ids : List Nat) (state : CS) (valid : P state) :
        P (ids.foldl (fun state old => clearRebornScheme owner old state) state) := by
      induction ids generalizing state with
      | nil => exact valid
      | cons id rest ih => exact ih _ (single owner id state valid)
    unfold clearRebornFor
    split
    · exact run _ state ok
    · exact ok
  have run (owners : List Nat) (state : CS) (valid : P state) :
      P (owners.foldl (fun state owner => clearRebornFor owner state) state) := by
    induction owners generalizing state with
    | nil => exact valid
    | cons owner rest ih => exact ih _ (forOwner owner state valid)
  unfold clearRebornSchemes
  split
  · exact initial
  · exact run _ c initial

theorem applySchemeCleanup_ok (s : FC) (h : FCOK s) : FCOK (applySchemeCleanup s) := by
  have cleaned := clearRebornSchemes_preserves (fun c => Inv c ∧ Valid₆ c.ps.s)
    (fun owner old c ok => clearRebornScheme_ok owner old c ok.1 ok.2)
    s.cc.c ⟨h.1, h.2.1⟩
  exact ⟨cleaned.1, cleaned.2, prune_ok _⟩

theorem applySchemeCleanup_events (s : FC) :
    (applySchemeCleanup s).cc.c.ps.s.g.evs = s.cc.c.ps.s.g.evs := by
  apply clearRebornSchemes_preserves (fun state => state.ps.s.g.evs = s.cc.c.ps.s.g.evs)
  · intro owner old state unchanged
    unfold clearRebornScheme
    dsimp only
    split
    · split <;> exact unchanged
    · exact unchanged
  · rfl

theorem applySchemeCleanup_prio (n : Nat) (s : FC) (h : FCPrio n s) :
    FCPrio n (applySchemeCleanup s) := by
  refine ⟨clearRebornSchemes_preserves (PrioOK n) ?_ s.cc.c h.1, h.2⟩
  intro owner old state priority
  unfold clearRebornScheme
  dsimp only
  split
  · split <;> exact priority
  · exact priority

theorem schemePriority_ok (R ctr cpy dest tgt legal X) (s : FC)
    (h : FCOK s) (hp : FCPrio R.table.n s) (hs : Settled s) :
    FCOK (schemePriority R ctr cpy dest tgt legal X s) ∧
      FCPrio R.table.n (schemePriority R ctr cpy dest tgt legal X s) ∧
      Settled (schemePriority R ctr cpy dest tgt legal X s) := by
  unfold schemePriority
  split
  · have settle := GameLeaveAll.purgeFC_all R (applySchemeCleanup s) (applySchemeCleanup_ok s h) (applySchemeCleanup_prio _ s hp)
    exact GameLeaveAll.annFC_all R ctr cpy dest tgt legal X _ settle.1 settle.2.1 settle.2.2
  · exact ⟨h, hp, hs⟩

theorem archenemyRun_ok (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC)
    (h : FCOK s) (hp : FCPrio R.table.n s) (hs : Settled s) :
    FCOK (archenemyRun R ctr cpy dest tgt legal X a is s) ∧
      FCPrio R.table.n (archenemyRun R ctr cpy dest tgt legal X a is s) ∧
      Settled (archenemyRun R ctr cpy dest tgt legal X a is s) := by
  induction is generalizing s with
  | nil => exact ⟨h, hp, hs⟩
  | cons i rest ih =>
    have next := GameLeaveAll.lstep_all R ctr cpy dest tgt legal X a s i h hp hs
    have clean := schemePriority_ok R ctr cpy dest tgt legal X _ next.1 next.2.1 next.2.2
    exact ih _ clean.1 clean.2.1 clean.2.2

/-- 704.6f: once a phenomenon no longer has a trigger waiting or on the
stack, the planar controller must planeswalk before priority. -/
def phenomenonTriggerOutstanding (s : WG) (id : Nat) : Bool :=
  let fromPhenomenon := fun entry : Nat × Nat => entry.1 == id && isTriggeredEntry entry
  s.stack.any fromPhenomenon || s.pend.any (fun w => fromPhenomenon w.ab)

def readyPhenomenon (s : WG) (id : Nat) : Bool :=
  (objById s.g id).any (fun o => o.zone == .command && o.p.ctype.testBit SB.CT.phenomenon) &&
    !s.g.down.any (fun row => row.1 == id) && !phenomenonTriggerOutstanding s id

theorem readyPhenomenon_waits (s : WG) (id : Nat)
    (outstanding : phenomenonTriggerOutstanding s id = true) : readyPhenomenon s id = false := by
  simp [readyPhenomenon, outstanding]

def phenomenonWalkReady (R : Rules) (s : FC) : Bool :=
  let w := s.cc.c.ps.s
  !s.cc.c.ps.stepDone && !GameLeaveAll.waitF s && !GameLeaveAll.needProt s &&
    !gameOver R.table.n s && (idsK w.g.ext upTag kPlanar).any (readyPhenomenon w) &&
    !(planarDeckFor w.g (planarController w.g.view)).isEmpty

private def phenomenonWalkBoard (s : FC) : CC :=
  let g := s.cc.c.ps.s.g
  { s.cc with c := setGame ((planeswalkingEffect (planarController g.view)).run g) s.cc.c }

private def settlePlanarBoard (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (s : FC) (board : CC) : FC :=
  let round := fcRound (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active s.cc board
  GameLeaveAll.annFC R ctr cpy dest tgt legal X { s with cc := round }

private theorem kept_maps (g next : Game) (f : GO → GO)
    (objs : next.objs = g.objs.map f) (kept : Kept f) :
    next.objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧
      next.objs.map zt = g.objs.map zt := by
  constructor <;> rw [objs, List.map_map] <;> apply List.map_congr_left <;> intro o _
  · simp [Function.comp, (kept o).1, (kept o).2.1]
  · simp [Function.comp, zt, (kept o).2.1, (kept o).2.2.1]

private theorem settlePlanarBoard_ok_from (R ctr cpy dest tgt legal X) (s : FC) (board : CC)
    (before : Inv board.c ∧ Valid₆ board.c.ps.s) (hp : FCPrio R.table.n s)
    (boardPrio : PrioOK (rulesC s R).table.n board.c) :
    FCOK (settlePlanarBoard R ctr cpy dest tgt legal X s board) ∧
      FCPrio R.table.n (settlePlanarBoard R ctr cpy dest tgt legal X s board) ∧
      Settled (settlePlanarBoard R ctr cpy dest tgt legal X s board) := by
  have round := fcRound_ok (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
    s.cc board before.1 before.2
  exact GameLeaveAll.annFC_all R ctr cpy dest tgt legal X _
    ⟨round.1, round.2, cmove_combat _ ctr cpy dest _ legal X _ _⟩
    ⟨fcRound_prio (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active _ _ boardPrio, hp.2⟩
    (fun _ => game_window_ready (rulesC s R).abil R.table.n s.pos.active _)
private theorem settlePlanarBoard_ok (R ctr cpy dest tgt legal X) (s : FC) (g : Game)
    (ids : g.objs.map (fun o => (o.p.id, o.zone)) = s.cc.c.ps.s.g.objs.map (fun o => (o.p.id, o.zone)))
    (zoneToken : g.objs.map zt = s.cc.c.ps.s.g.objs.map zt)
    (fresh : s.cc.c.ps.s.g.fresh ≤ g.fresh) (h : FCOK s) (hp : FCPrio R.table.n s) :
    let next := settlePlanarBoard R ctr cpy dest tgt legal X s { s.cc with c := setGame g s.cc.c }
    FCOK next ∧ FCPrio R.table.n next ∧ Settled next :=
  settlePlanarBoard_ok_from _ _ _ _ _ _ _ s _
    ⟨setGame_inv_of_fresh_le _ s.cc.c h.1 ids fresh zoneToken,
      v6_of_back s.cc.c.ps.s _ (keeps_of_map _ _ ids.symm) (fun _ entry _ => entry) h.2.1⟩ hp hp.1


def phenomenonWalk (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (s : FC) : FC :=
  settlePlanarBoard R ctr cpy dest tgt legal X s (phenomenonWalkBoard s)

theorem phenomenonWalk_ok (R ctr cpy dest tgt legal X) (s : FC)
    (h : FCOK s) (hp : FCPrio R.table.n s) :
    FCOK (phenomenonWalk R ctr cpy dest tgt legal X s) ∧
      FCPrio R.table.n (phenomenonWalk R ctr cpy dest tgt legal X s) ∧
      Settled (phenomenonWalk R ctr cpy dest tgt legal X s) := by
  let g := s.cc.c.ps.s.g
  let effect := planeswalkingEffect (planarController g.view)
  have zoneToken := planeswalkingEffect_zt (planarController g.view) g h.1.1
  have before : Inv (phenomenonWalkBoard s).c ∧ Valid₆ (phenomenonWalkBoard s).c.ps.s :=
    ⟨⟨effect.valid g h.1.1,
      tap_inv s.cc.c.ps.s _ _ zoneToken (CR.GameValidStack.EffI.keeps effect g h.1.1) (fun _ mem => Or.inl mem) h.1.2.1,
      tokens_zt _ _ zoneToken h.1.2.2⟩,
      v6_of_back s.cc.c.ps.s _ (CR.GameValidStack.EffI.back effect g) (fun _ entry _ => entry) h.2.1⟩
  exact settlePlanarBoard_ok_from R ctr cpy dest tgt legal X s _ before hp hp.1

theorem phenomenonWalk_board_events (s : FC) :
    (phenomenonWalkBoard s).c.ps.s.g =
      (planeswalkingEffect (planarController s.cc.c.ps.s.g.view)).run s.cc.c.ps.s.g := rfl

def phenomenonRounds (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) : Nat → FC → FC
  | 0, s => s
  | n + 1, s =>
    if phenomenonWalkReady R s then
      phenomenonRounds R ctr cpy dest tgt legal X n (phenomenonWalk R ctr cpy dest tgt legal X s)
    else s

/-- Keep only cards still present after the owner-departure purge. -/
def trimPlanarSeat (owner : Nat) (g : Game) : Game :=
  let keep := fun id => (objById g id).isSome
  let downIds := deck g kPlanar owner
  let upIds := ups g kPlanar owner
  let gone := (downIds ++ upIds).filter (fun id => !keep id)
  if gone.isEmpty then g
  else { g with
    ext := setL deckTag kPlanar owner (downIds.filter keep)
      (setL upTag kPlanar owner (upIds.filter keep) g.ext)
    down := g.down.filter (fun row => !gone.contains row.1) }

theorem trimPlanarSeat_book (owner : Nat) : BookOnly (trimPlanarSeat owner) := by
  intro g
  unfold trimPlanarSeat
  dsimp only
  split <;> simp

theorem trimPlanarSeat_decks (owner : Nat) (g : Game) :
    let keep := fun id => (objById g id).isSome
    deck (trimPlanarSeat owner g) kPlanar owner = (deck g kPlanar owner).filter keep ∧
      ups (trimPlanarSeat owner g) kPlanar owner = (ups g kPlanar owner).filter keep := by
  dsimp only
  unfold trimPlanarSeat
  dsimp only
  split
  · rename_i h
    have empty : ((deck g kPlanar owner ++ ups g kPlanar owner).filter
        (fun id => !(objById g id).isSome)) = [] := by simpa using h
    have kept (id : Nat) (mem : id ∈ deck g kPlanar owner ++ ups g kPlanar owner) :
        (objById g id).isSome = true := by
      have retained := List.filter_eq_nil_iff.mp empty id mem
      cases found : objById g id <;> simp [found] at retained ⊢
    exact ⟨(List.filter_eq_self.mpr (fun id mem => kept id (List.mem_append_left _ mem))).symm,
      (List.filter_eq_self.mpr (fun id mem => kept id (List.mem_append_right _ mem))).symm⟩
  · simp only [deck, ups, getL_setL, getL_setL_tag deckTag upTag _ _ _ _ _ _ (by decide), and_self]

def trimPlanarDecks (g : Game) : Game :=
  (List.range g.pls.length).foldl (fun state owner => trimPlanarSeat owner state) g

def departedPlanarUps (g : Game) : List (Nat × Nat) :=
  (List.range g.pls.length).flatMap (fun owner =>
    ((ups g kPlanar owner).filter (fun id => (objById g id).isNone)).map (fun id => (owner, id)))

def planarDepartureLog (g : Game) : List Event :=
  (departedPlanarUps g).map (fun (owner, id) =>
    Event.ext botTag [(kPlanar : Int), (owner : Int), (id : Int)])

/-- 901.10 for individual decks: when a face-up card leaves in the
owner-departure purge, the new planar controller turns up their top card. -/
def planarDeparture (g : Game) : Game :=
  let trimmed := trimPlanarDecks g
  if (departedPlanarUps g).isEmpty then trimmed
  else
    let controller := planarController trimmed.view
    turnPlanarUp controller controller { trimmed with evs := trimmed.evs ++ planarDepartureLog g }

theorem planarDeparture_turns_up (g : Game) (gone : (departedPlanarUps g).isEmpty = false) :
    let trimmed := trimPlanarDecks g
    let controller := planarController trimmed.view
    planarDeparture g = turnPlanarUp controller controller { trimmed with evs := trimmed.evs ++ planarDepartureLog g } := by
  simp only [planarDeparture, gone, Bool.false_eq_true, ite_false]

theorem planarDeparture_away_event (g : Game) (owner id : Nat)
    (seat : owner < g.pls.length) (up : id ∈ ups g kPlanar owner)
    (absent : (objById g id).isNone = true) :
    Event.ext botTag [(kPlanar : Int), (owner : Int), (id : Int)] ∈ planarDepartureLog g := by
  apply List.mem_map.mpr
  refine ⟨(owner, id), List.mem_flatMap.mpr ⟨owner, List.mem_range.mpr seat, ?_⟩, rfl⟩
  exact List.mem_map.mpr ⟨id, List.mem_filter.mpr ⟨up, absent⟩, rfl⟩

/-- 701.31d: the removed face-up card's departure appears in the game
returned by the transition, even when the new controller has no top card. -/
theorem planarDeparture_records_away (g : Game) (owner id : Nat)
    (seat : owner < g.pls.length) (up : id ∈ ups g kPlanar owner)
    (absent : (objById g id).isNone = true) :
    Event.ext botTag [(kPlanar : Int), (owner : Int), (id : Int)] ∈ (planarDeparture g).evs := by
  have logged := planarDeparture_away_event g owner id seat up absent
  have departed : (departedPlanarUps g).isEmpty = false := by
    have member : (owner, id) ∈ departedPlanarUps g := by
      apply List.mem_flatMap.mpr
      exact ⟨owner, List.mem_range.mpr seat, List.mem_map.mpr
        ⟨id, List.mem_filter.mpr ⟨up, absent⟩, rfl⟩⟩
    cases list : departedPlanarUps g <;> simp_all
  rw [planarDeparture_turns_up g departed]
  unfold turnPlanarUp
  dsimp only
  split
  · rename_i empty
    unfold turnUp
    rw [empty]
    exact List.mem_append_right _ logged
  · exact List.mem_append_left _ (List.mem_append_right _ logged)

theorem planarDeparture_book : BookOnly (fun g => { planarDeparture g with objs := g.objs }) := by
  intro g
  have frame := foldl_book trimPlanarSeat trimPlanarSeat_book (List.range g.pls.length) g
  unfold planarDeparture
  dsimp only
  split
  · exact ⟨rfl, frame.2⟩
  · let trimmed := trimPlanarDecks g
    let controller := planarController trimmed.view
    have turn := turnPlanarUp_book controller controller { trimmed with evs := trimmed.evs ++ planarDepartureLog g }
    exact ⟨rfl, Nat.le_trans frame.2.1 turn.2.1, turn.2.2.1.trans frame.2.2.1,
      turn.2.2.2.1.trans frame.2.2.2.1, turn.2.2.2.2.trans frame.2.2.2.2⟩

private theorem planarDeparture_maps (g : Game) :
    (planarDeparture g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧
      (planarDeparture g).objs.map zt = g.objs.map zt := by
  have objs : (trimPlanarDecks g).objs = g.objs :=
    (foldl_book trimPlanarSeat trimPlanarSeat_book (List.range g.pls.length) g).1
  unfold planarDeparture
  dsimp only
  split
  · rw [objs]
    exact ⟨rfl, rfl⟩
  · let trimmed := trimPlanarDecks g
    let pl := planarController trimmed.view
    let next := { trimmed with evs := trimmed.evs ++ planarDepartureLog g }
    have mapped := turnPlanarUp_objs pl pl next
    rw [show next.objs = g.objs from objs] at mapped
    exact kept_maps g _ _ mapped (turnUpH_kept _ _ _)

def planarDeparturePriority (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (s : FC) : FC :=
  let g := s.cc.c.ps.s.g
  let ids := idsK g.ext deckTag kPlanar ++ idsK g.ext upTag kPlanar
  if (sharedPlanarSlot g).isNone && !gameOver R.table.n s &&
    ids.any (fun id => (objById g id).isNone) then
    settlePlanarBoard R ctr cpy dest tgt legal X s { s.cc with c := setGame (planarDeparture g) s.cc.c }
  else s

theorem planarDeparturePriority_ok (R ctr cpy dest tgt legal X) (s : FC)
    (h : FCOK s) (hp : FCPrio R.table.n s) (hs : Settled s) :
    FCOK (planarDeparturePriority R ctr cpy dest tgt legal X s) ∧
      FCPrio R.table.n (planarDeparturePriority R ctr cpy dest tgt legal X s) ∧
      Settled (planarDeparturePriority R ctr cpy dest tgt legal X s) := by
  unfold planarDeparturePriority
  dsimp only
  split
  · have frame := planarDeparture_book s.cc.c.ps.s.g
    have keep := planarDeparture_maps s.cc.c.ps.s.g
    exact settlePlanarBoard_ok R ctr cpy dest tgt legal X s _ keep.1 keep.2 frame.2.1 h hp
  · exact ⟨h, hp, hs⟩

def faceUpPlaneDeparted (before after : Game) : Bool :=
  (idsK before.ext upTag kPlanar).any (fun id =>
    (objById before id).any (fun o => o.zone == .command && o.p.ctype.testBit SB.CT.plane) &&
      (objById after id).isNone)

def dropPlaneswalkingStack (s : WG) : WG :=
  syncWG { s with stack := s.stack.filter (fun entry => !isPlaneswalkingEntry s.g entry) }

theorem dropPlaneswalkingStack_mem (s : WG) (entry : Nat × Nat) :
    entry ∈ (dropPlaneswalkingStack s).stack ↔
      entry ∈ s.stack ∧ isPlaneswalkingEntry s.g entry = false := by
  simp [dropPlaneswalkingStack, syncWG]

theorem dropPlaneswalkingStack_ok (s : WG) (h : WinOK s) (h6 : Valid₆ s) :
    WinOK (dropPlaneswalkingStack s) ∧ Valid₆ (dropPlaneswalkingStack s) := by
  refine ⟨⟨?_, h.2.1, h.2.2⟩, ?_⟩
  · intro entry mem spell
    exact h.1 entry ((dropPlaneswalkingStack_mem s entry).mp mem).1 spell
  · intro o mem stack
    apply (dropPlaneswalkingStack_mem s (o.p.id, 0)).mpr
    exact ⟨h6 o mem stack, by simp [isPlaneswalkingEntry, isGT, isKT]⟩

/-- 901.10a: if a plane was lost in the departure purge, remove the
registered planeswalking abilities before the replacement plane arrives. -/
def cancelDepartedPlaneswalks (before : Game) (next : FC) : FC :=
  if faceUpPlaneDeparted before next.cc.c.ps.s.g then
    { next with cc.c.ps.s := dropPlaneswalkingStack next.cc.c.ps.s }
  else next

theorem cancelDepartedPlaneswalks_ok (before : Game) (n : Nat) (s : FC)
    (h : FCOK s) (hp : FCPrio n s) (hs : Settled s) :
    FCOK (cancelDepartedPlaneswalks before s) ∧ FCPrio n (cancelDepartedPlaneswalks before s) ∧
      Settled (cancelDepartedPlaneswalks before s) := by
  unfold cancelDepartedPlaneswalks
  split
  · have kept := dropPlaneswalkingStack_ok s.cc.c.ps.s h.1.2.1 h.2.1
    exact ⟨⟨⟨h.1.1, kept.1, h.1.2.2⟩, kept.2, h.2.2⟩, hp, hs⟩
  · exact ⟨h, hp, hs⟩

/-- 901.15b: communal cards belong to the current planar controller.
Assign that owner before the ordinary departure purge runs. -/
def assignPlanarObject (shared : Bool) (ids : List Nat) (controller : Nat) (o : GO) : GO :=
  if o.zone == .command && ids.contains o.p.id &&
    (o.p.ctype.testBit SB.CT.plane || o.p.ctype.testBit SB.CT.phenomenon) then
    { o with owner := if shared then controller else o.owner, p := { o.p with ctrl := controller } }
  else o

def assignPlanarControl (g : Game) : Game :=
  let slot := sharedPlanarSlot g
  let ids := match slot with
    | none => idsK g.ext upTag kPlanar
    | some owner => deck g kPlanar owner ++ ups g kPlanar owner
  if ids.isEmpty then g
  else { g with objs := g.objs.map (assignPlanarObject slot.isSome ids (planarController g.view)) }

theorem communalPlanarObject_owner (g : Game) (slot : Nat) (o : GO)
    (shared : sharedPlanarSlot g = some slot) (present : o ∈ g.objs)
    (zone : o.zone = .command) (selected : o.p.id ∈ deck g kPlanar slot ++ ups g kPlanar slot)
    (planar : (o.p.ctype.testBit SB.CT.plane || o.p.ctype.testBit SB.CT.phenomenon) = true) :
    ∃ next ∈ (assignPlanarControl g).objs,
      next.p.id = o.p.id ∧ next.owner = planarController g.view ∧ next.p.ctrl = planarController g.view := by
  refine ⟨{ o with owner := planarController g.view, p := { o.p with ctrl := planarController g.view } },
    ?_, rfl, rfl, rfl⟩
  have nonempty : (deck g kPlanar slot ++ ups g kPlanar slot).isEmpty = false := by
    cases cards : deck g kPlanar slot ++ ups g kPlanar slot <;> simp [cards] at selected ⊢
  simp only [assignPlanarControl, shared, nonempty, Bool.false_eq_true, ite_false, Option.isSome_some]
  exact List.mem_map.mpr ⟨o, present, by simp [assignPlanarObject, zone, selected, planar]⟩

theorem faceUpPlanarObject_controller (g : Game) (o : GO)
    (personal : sharedPlanarSlot g = none) (present : o ∈ g.objs)
    (zone : o.zone = .command) (up : o.p.id ∈ idsK g.ext upTag kPlanar)
    (planar : (o.p.ctype.testBit SB.CT.plane || o.p.ctype.testBit SB.CT.phenomenon) = true) :
    ∃ next ∈ (assignPlanarControl g).objs,
      next.p.id = o.p.id ∧ next.owner = o.owner ∧ next.p.ctrl = planarController g.view := by
  have nonempty : (idsK g.ext upTag kPlanar).isEmpty = false := by
    cases ids : idsK g.ext upTag kPlanar <;> simp [ids] at up ⊢
  refine ⟨{ o with p.ctrl := planarController g.view }, ?_, rfl, rfl, rfl⟩
  simp only [assignPlanarControl, personal, nonempty, Bool.false_eq_true, ite_false, Option.isSome_none]
  exact List.mem_map.mpr ⟨o, present, by simp [assignPlanarObject, zone, up, planar]⟩

theorem purge_keeps_live_owner (s : WG) (o : GO) (present : o ∈ s.g.objs)
    (controls : o.p.ctrl = o.owner) (live : GameLeaveAll.lostAt s.g o.owner = false) :
    o ∈ (GameLeaveAll.purgeAll s).g.objs := by
  unfold GameLeaveAll.purgeAll
  generalize List.range s.g.pls.length = seats
  induction seats generalizing s with
  | nil => exact present
  | cons seat seats ih =>
    simp only [List.foldl_cons]
    by_cases lost : GameLeaveAll.lostAt s.g seat = true
    · rw [if_pos lost]
      have different : o.owner ≠ seat := by
        intro same
        rw [same, lost] at live
        contradiction
      apply ih
      · exact (GameLeaveAll.mem_leave seat s.g.objs o).mpr
          ⟨o, present, .inl different, by simp [GameLeaveAll.back, leaveBack, controls, different]⟩
      · simpa [GameLeaveAll.lostAt, GameLeaveAll.purge_pls, GameLeaveAll.purge_globalDraw] using live
    · rw [if_neg lost]
      exact ih s present live

def communalPlanarFC (s : FC) : FC :=
  { s with cc.c := setGame (assignPlanarControl s.cc.c.ps.s.g) s.cc.c }

/-- 800.4p: hand off communal planar objects before purging their
departed controller. Their IDs survive the purge. -/
theorem communal_handoff_before_purge (s : FC) (slot : Nat) (o : GO)
    (shared : sharedPlanarSlot s.cc.c.ps.s.g = some slot)
    (present : o ∈ s.cc.c.ps.s.g.objs) (zone : o.zone = .command)
    (selected : o.p.id ∈ deck s.cc.c.ps.s.g kPlanar slot ++ ups s.cc.c.ps.s.g kPlanar slot)
    (planar : (o.p.ctype.testBit SB.CT.plane || o.p.ctype.testBit SB.CT.phenomenon) = true)
    (live : GameLeaveAll.lostAt (communalPlanarFC s).cc.c.ps.s.g
      (planarController s.cc.c.ps.s.g.view) = false) :
    let controller := planarController s.cc.c.ps.s.g.view
    ∃ next ∈ (GameLeaveAll.purgeAll (communalPlanarFC s).cc.c.ps.s).g.objs,
      next.p.id = o.p.id ∧ next.owner = controller ∧ next.p.ctrl = controller := by
  obtain ⟨next, member, id, owner, control⟩ := communalPlanarObject_owner _ slot o shared present zone selected planar
  exact ⟨next, purge_keeps_live_owner _ next member (control.trans owner.symm) (by rw [owner]; exact live),
    id, owner, control⟩

theorem communalPlanarFC_ok (s : FC) (h : FCOK s) : FCOK (communalPlanarFC s) := by
  let g := s.cc.c.ps.s.g
  have frame {α : Type} (read : GO → α)
      (kept : ∀ shared ids controller o, read (assignPlanarObject shared ids controller o) = read o) :
      (assignPlanarControl g).objs.map read = g.objs.map read := by
    unfold assignPlanarControl
    dsimp only
    split <;> split
    all_goals first | rfl | (rw [List.map_map]; exact List.map_congr_left (fun o _ => kept _ _ _ o))
  have ids := frame (fun o => (o.p.id, o.zone)) (by intro shared ids controller o; unfold assignPlanarObject; split <;> rfl)
  have zoneToken := frame zt (by intro shared ids controller o; unfold assignPlanarObject; split <;> rfl)
  have fresh : (assignPlanarControl g).fresh = g.fresh := by
    unfold assignPlanarControl
    dsimp only
    split <;> split <;> rfl
  have onBoard (id : Nat) : onBfId (assignPlanarControl g) id = onBfId g id := by
    unfold assignPlanarControl onBfId
    dsimp only
    split <;> split
    all_goals first | rfl | (
      rw [List.any_map]
      apply List.any_congr rfl
      intro o
      unfold Function.comp assignPlanarObject
      split <;> rfl)
  refine ⟨setGame_inv _ s.cc.c h.1 ids fresh zoneToken,
    v6_of_back s.cc.c.ps.s _ (keeps_of_map _ _ ids.symm) (fun _ entry _ => entry) h.2.1, ?_⟩
  exact ⟨fun id mem => (onBoard id).trans (h.2.2.1 id mem),
    fun link mem => ⟨(onBoard link.1).trans (h.2.2.2 link mem).1, (h.2.2.2 link mem).2⟩⟩

/-- The departure exception applies to abilities, not to the phenomenon card. -/
def preservePhenomenonTrigger (g : Game) (entry : Nat × Nat) : Bool :=
  isTriggeredEntry entry && (objById g entry.1).any (fun o =>
    o.zone == .command && o.p.ctype.testBit SB.CT.phenomenon && GameLeaveAll.lostAt g o.owner)

def transferPhenomenonEntry (controller : Nat) (entry : Nat × Nat) : Nat × Nat :=
  if isGT entry then (entry.1, gtKey (ktJ entry) controller (ktX entry))
  else if isKT entry then (entry.1, kwKey (ktJ entry) (ktP entry) controller (ktX entry))
  else entry

private theorem transferredPhenomenon_not_spell (g : Game) (controller : Nat) (entry : Nat × Nat)
    (saved : preservePhenomenonTrigger g entry = true) :
    isSpell (transferPhenomenonEntry controller entry) = false := by
  have triggered : isTriggeredEntry entry = true := (Bool.and_eq_true_iff.mp saved).1
  have nonzero : entry.2 != 0 := (Bool.and_eq_true_iff.mp triggered).1
  unfold transferPhenomenonEntry
  split
  · simp [isSpell, gtKey, ktBase, wardN]
  · split
    · simp [isSpell, kwKey, ktBase, wardN]
    · simpa [isSpell] using nonzero

private theorem spell_not_saved (g : Game) (entry : Nat × Nat) (spell : isSpell entry = true) :
    preservePhenomenonTrigger g entry = false := by
  have zero : entry.2 = 0 := by simpa [isSpell] using spell
  simp [preservePhenomenonTrigger, isTriggeredEntry, zero]

/-- Preserve an owned phenomenon's triggered abilities in their stack
positions. Re-key encoded controllers and keep the targets already announced. -/
def purgePlanar (s : WG) : WG :=
  let purged := GameLeaveAll.purgeAll s
  let save := preservePhenomenonTrigger s.g
  let controller := planarController purged.g.view
  let remap := fun entry => if save entry then transferPhenomenonEntry controller entry else entry
  let transfer := fun w : Waiting (Nat × Nat) =>
    if save w.ab then { w with ctrl := controller, ab := remap w.ab } else w
  let stack := s.stack.filterMap fun entry =>
    if save entry then some (remap entry)
    else if purged.stack.contains entry then some entry else none
  let pend := s.pend.filterMap fun w =>
    if save w.ab then some (transfer w)
    else if GameLeaveAll.lostAt s.g w.ctrl then none else some w
  let plog := s.plog.take s.ann ++ (s.plog.drop s.ann).map transfer
  let etg := s.etg.map fun record => (record.1, remap record.2.1, record.2.2)
  syncWG { purged with
    stack := stack
    pend := pend
    plog := plog
    etg := etg
    modes := s.modes.map fun (w, mode) => (transfer w, mode) }

theorem purgePlanar_keeps_phenomenon_stack (s : WG) (entry : Nat × Nat)
    (mem : entry ∈ s.stack) (saved : preservePhenomenonTrigger s.g entry = true) :
    let controller := planarController (GameLeaveAll.purgeAll s).g.view
    transferPhenomenonEntry controller entry ∈ (purgePlanar s).stack := by
  simp only [purgePlanar, syncWG, List.mem_filterMap]
  exact ⟨entry, mem, by simp [saved]⟩

theorem purgePlanar_transfers_waiting (s : WG) (w : Waiting (Nat × Nat))
    (mem : w ∈ s.pend) (saved : preservePhenomenonTrigger s.g w.ab = true) :
    let controller := planarController (GameLeaveAll.purgeAll s).g.view
    (⟨controller, transferPhenomenonEntry controller w.ab⟩ : Waiting (Nat × Nat)) ∈
      (purgePlanar s).pend := by
  simp only [purgePlanar, syncWG, List.mem_filterMap]
  exact ⟨w, mem, by simp [saved]⟩

private theorem purgePlanar_stack_spell (s : WG) (entry : Nat × Nat) (spell : isSpell entry = true) :
    entry ∈ (purgePlanar s).stack ↔ entry ∈ (GameLeaveAll.purgeAll s).stack := by
  simp only [purgePlanar, syncWG, List.mem_filterMap]
  constructor
  · rintro ⟨old, _, mapped⟩
    split at mapped
    · rename_i save
      simp only [save, ite_true, Option.some.injEq] at mapped
      subst entry
      rw [transferredPhenomenon_not_spell _ _ _ save] at spell
      contradiction
    · split at mapped
      · rename_i retained
        cases mapped
        exact List.contains_iff_mem.mp retained
      · cases mapped
  · intro mem
    refine ⟨entry, (GameLeaveAll.purgeAll_stack_sub s).subset mem, ?_⟩
    simpa [spell_not_saved s.g entry spell] using mem

private theorem purgePlanar_ok (s : WG) (h : GameLeaveAll.WOK s) :
    GameLeaveAll.WOK (purgePlanar s) := by
  have normal := GameLeaveAll.purgeAll_ok s h
  refine ⟨normal.1, ⟨?_, normal.2.1.2.1, ?_⟩, normal.2.2.1, ?_⟩
  · intro entry mem spell
    exact normal.2.1.1 entry ((purgePlanar_stack_spell s entry spell).mp mem) spell
  · intro w mem
    simp only [purgePlanar, syncWG, List.mem_filterMap] at mem
    obtain ⟨old, belongs, mapped⟩ := mem
    split at mapped
    · rename_i save
      simp only [save, ite_true, Option.some.injEq] at mapped
      subst w
      exact transferredPhenomenon_not_spell _ _ _ save
    · split at mapped
      · cases mapped
      · cases mapped
        exact h.2.1.2.2 _ belongs
  · intro o mem zone
    exact (purgePlanar_stack_spell s (o.p.id, 0) rfl).mpr (normal.2.2.2 o mem zone)

private def planarPurge (s : WG) : WG :=
  let save := preservePhenomenonTrigger s.g
  if s.stack.any save || s.pend.any (fun w => save w.ab) then purgePlanar s
  else GameLeaveAll.purgeAll s

private theorem planarPurge_ok (s : WG) (h : GameLeaveAll.WOK s) :
    GameLeaveAll.WOK (planarPurge s) := by
  unfold planarPurge
  dsimp only
  split
  · exact purgePlanar_ok s h
  · exact GameLeaveAll.purgeAll_ok s h

private def planarPurgedCS (s : FC) : CS :=
  let purged := GameLeaveAll.ctlW (planarPurge s.cc.c.ps.s)
  { s.cc.c with ps.s := { purged with g := repairBattleRecords purged.g s.cc.prot } }

def purgePlanarFC (R : Rules) (s : FC) : FC :=
  let cc := prune { s.cc with c := settleC R (planarPurgedCS s) }
  { s with cc := { cc with prot := repairProtector cc.c.ps.s.g cc.prot } }

private theorem purgePlanarFC_ok (R : Rules) (s : FC) (h : FCOK s) (hp : FCPrio R.table.n s) :
    FCOK (purgePlanarFC R s) ∧ FCPrio R.table.n (purgePlanarFC R s) ∧ Settled (purgePlanarFC R s) := by
  obtain ⟨⟨h12, hw, ht⟩, h6, _⟩ := h
  have frame := GameLeaveAll.ctlW_ok _ (planarPurge_ok s.cc.c.ps.s ⟨h12, hw, ht, h6⟩)
  let before : CS := { s.cc.c with ps.s := GameLeaveAll.ctlW (planarPurge s.cc.c.ps.s) }
  have edited : Inv (planarPurgedCS s) ∧ Valid₆ (planarPurgedCS s).ps.s := by
    exact ⟨setGame_inv (repairBattleRecords before.ps.s.g s.cc.prot) before
        ⟨frame.1, frame.2.1, frame.2.2.1⟩ rfl rfl rfl,
      v6_of_back _ _ (keeps_of_map _ _ rfl) (fun x hx _ => hx) frame.2.2.2⟩
  have ok := settleC_ok R (planarPurgedCS s) edited.1 edited.2
  refine ⟨⟨ok.1, ok.2, prune_ok _⟩, ⟨settleC_prio R _ hp.1, hp.2⟩, ?_⟩
  intro hd
  change (settleC R (planarPurgedCS s)).ps.stepDone = false at hd
  change Gm.applies (settleC R (planarPurgedCS s)).ps.s.g = false ∧ (settleC R (planarPurgedCS s)).ps.s.pend = []
  generalize planarPurgedCS s = c at hd ⊢
  by_cases done : c.ps.stepDone = true
  · simp [settleC, done] at hd
  · exact settleC_settled R c (by simpa using done)

/-- Apply the Planechase departures and communal control handoff before priority. -/
def communalPlanechaseStep (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) (s : FC) (i : FIn) : FC :=
  if gameOver R.table.n s || (GameLeaveAll.needProt s && !i.isProt) then s
  else
    let moved := if GameLeaveAll.waitF s && !(i.freeIn s.cc.c.ps.s.g) then
      GameLeaveAll.dropFC R ctr cpy dest tgt legal X s
      else gstep R ctr cpy dest tgt legal X a s i
    let beforePurge := communalPlanarFC (GameLeaveAll.dnFC X moved)
    GameLeaveAll.annFC R ctr cpy dest tgt legal X (purgePlanarFC R beforePurge)

theorem communalPlanechaseStep_ok (R ctr cpy dest tgt legal X a) (s : FC) (i : FIn)
    (h : FCOK s) (hp : FCPrio R.table.n s) (hs : Settled s) :
    FCOK (communalPlanechaseStep R ctr cpy dest tgt legal X a s i) ∧
      FCPrio R.table.n (communalPlanechaseStep R ctr cpy dest tgt legal X a s i) ∧
      Settled (communalPlanechaseStep R ctr cpy dest tgt legal X a s i) := by
  unfold communalPlanechaseStep
  split
  · exact ⟨h, hp, hs⟩
  · have validMove : FCOK (if GameLeaveAll.waitF s && !(i.freeIn s.cc.c.ps.s.g) then
        GameLeaveAll.dropFC R ctr cpy dest tgt legal X s else gstep R ctr cpy dest tgt legal X a s i) ∧
      FCPrio R.table.n (if GameLeaveAll.waitF s && !(i.freeIn s.cc.c.ps.s.g) then
        GameLeaveAll.dropFC R ctr cpy dest tgt legal X s else gstep R ctr cpy dest tgt legal X a s i) := by
      split
      · have dropped := GameLeaveAll.dropFC_all R ctr cpy dest tgt legal X s h hp
        exact ⟨dropped.1, dropped.2.1⟩
      · have moved := grun_all R ctr cpy dest tgt legal X a [i] s h hp hs
        exact ⟨moved.1, moved.2.1⟩
    have day := GameLeaveAll.dnFC_all _ X _ validMove.1 validMove.2
    have purge := purgePlanarFC_ok R _ (communalPlanarFC_ok _ day.1) day.2
    exact GameLeaveAll.annFC_all R ctr cpy dest tgt legal X _ purge.1 purge.2.1 purge.2.2

/-- Use one full pass through the available planar cards as the bound for
consecutive encounters with no trigger. -/
def planechaseStep (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) (s : FC) (i : FIn) : FC :=
  let moved := communalPlanechaseStep R ctr cpy dest tgt legal X a s i
  let next := planarDeparturePriority R ctr cpy dest tgt legal X (cancelDepartedPlaneswalks s.cc.c.ps.s.g moved)
  let g := next.cc.c.ps.s.g
  phenomenonRounds R ctr cpy dest tgt legal X (idsK g.ext deckTag kPlanar).length next

def planechaseRun (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool) (is : List FIn) (s : FC) : FC :=
  is.foldl (planechaseStep R ctr cpy dest tgt legal X a) s

theorem phenomenonRounds_ok (R ctr cpy dest tgt legal X) (n : Nat) (s : FC)
    (h : FCOK s) (hp : FCPrio R.table.n s) (hs : Settled s) :
    FCOK (phenomenonRounds R ctr cpy dest tgt legal X n s) ∧
      FCPrio R.table.n (phenomenonRounds R ctr cpy dest tgt legal X n s) ∧
      Settled (phenomenonRounds R ctr cpy dest tgt legal X n s) := by
  induction n generalizing s with
  | zero => exact ⟨h, hp, hs⟩
  | succ n ih =>
    unfold phenomenonRounds
    split
    · have walk := phenomenonWalk_ok R ctr cpy dest tgt legal X s h hp
      exact ih _ walk.1 walk.2.1 walk.2.2
    · exact ⟨h, hp, hs⟩

theorem planechaseRun_ok (R ctr cpy dest tgt legal X a) (is : List FIn) (s : FC)
    (h : FCOK s) (hp : FCPrio R.table.n s) (hs : Settled s) :
    FCOK (planechaseRun R ctr cpy dest tgt legal X a is s) ∧
      FCPrio R.table.n (planechaseRun R ctr cpy dest tgt legal X a is s) ∧
      Settled (planechaseRun R ctr cpy dest tgt legal X a is s) := by
  induction is generalizing s with
  | nil => exact ⟨h, hp, hs⟩
  | cons i rest ih =>
    have next := communalPlanechaseStep_ok R ctr cpy dest tgt legal X a s i h hp hs
    let moved := communalPlanechaseStep R ctr cpy dest tgt legal X a s i
    let canceled := cancelDepartedPlaneswalks s.cc.c.ps.s.g moved
    have retained := cancelDepartedPlaneswalks_ok s.cc.c.ps.s.g R.table.n moved next.1 next.2.1 next.2.2
    have departure := planarDeparturePriority_ok R ctr cpy dest tgt legal X canceled retained.1 retained.2.1 retained.2.2
    let result := planarDeparturePriority R ctr cpy dest tgt legal X canceled
    have encounters := phenomenonRounds_ok R ctr cpy dest tgt legal X
      (idsK result.cc.c.ps.s.g.ext deckTag kPlanar).length result departure.1 departure.2.1 departure.2.2
    exact ih _ encounters.1 encounters.2.1 encounters.2.2

end CR.CZDeck
