import CR.LayerStore
import CR.PlayerCtrGame
/-!
# W4: stickers (123) as layer effects on the machine's stores

A sticker is not an object (123.1): it is a row of the sticker store (extension tag 80)
  `[owner, sticker id, kind, object id or -1, timestamp, a, b, event cursor, layer-reader flag, then position and printed characters for positioned names]`
(kind 0 name, 1 ability (a = keyword bit), 2 power/toughness (a/b), 3 art). The stickers a player has access
to (the chosen sheets, 123.2c) are rows of tag 81 `[player, sticker id, kind, a, b, ticket cost]`.
Putting a sticker on an object (`putE`):
* the object's owner must be the player (123.3b), the sticker one they have access to and not on an
  object they own (123.3), and they must pay its ticket cost in ticket counters (123.3c, 107.17);
* it gets a new timestamp (the game's next object number, 613.7k);
* The layer readers use the current holder for power/toughness and keyword stickers (123.7, 123.8).
-/
namespace CR.Sticker
open CR CR.Gm CR.GameValid

abbrev sTag : Nat := StickerTrace.tag
def accTag : Nat := 81

/-- the access row of sticker s for player pl, if any -/
def acc (g : Game) (pl s : Nat) : Option (List Int) :=
  (g.ext accTag).find? (fun r => r.take 2 == [(pl : Int), (s : Int)])

/-- 123.3a: two accessible stickers with distinct IDs are distinct even when their
effect and ticket-cost fields agree. -/
theorem access_distinct (g : Game) (pl a b : Nat) (ra rb : List Int)
    (ha : acc g pl a = some ra) (hb : acc g pl b = some rb) (hab : a ≠ b) : ra ≠ rb := by
  intro same
  subst rb
  unfold acc at ha hb
  have haKey := List.find?_some ha
  have hbKey := List.find?_some hb
  rw [beq_iff_eq] at haKey hbKey
  exact hab (Int.ofNat.inj (by simpa using haKey.symm.trans hbKey))

abbrev keepsStickers := StickerTrace.keepsStickers

def holder (g : Game) (r : List Int) : Int := StickerTrace.holder g.evs r

def placement (g : Game) (pl s : Nat) : Option (List Int) :=
  (g.ext sTag).find? (fun r => r.take 2 == [(pl : Int), (s : Int)])

/-- The object sticker s of player pl is on now, if the placement is recorded. -/
def onObj (g : Game) (pl s : Nat) : Option Int := (placement g pl s).map (holder g)

/-- 123.4: object i is stickered when at least one sticker is on it. -/
def stickered (g : Game) (i : Nat) : Bool := (g.ext sTag).any (fun r => holder g r == (i : Int))

/-- 123.9: identify an object with an art sticker. -/
def artStickered (g : Game) (i : Nat) : Bool :=
  (g.ext sTag).any (fun r => r[2]? == some 3 && holder g r == (i : Int))

private theorem holder_moveTo (g : Game) (r : List Int) (o : GO) (z : Zone)
    (cursor : (r.getD 7 0).toNat ≤ g.evs.length) :
    holder (moveTo g o z) r = StickerTrace.followMove (holder g r) (.zone o.p.id g.fresh o.zone z) := by
  simp only [holder, StickerTrace.holder, moveTo, List.drop_append_of_le_length cursor, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- 123.5 and 400.7m: the record follows the object's new ID in a public zone. -/
theorem holder_moves_public (g : Game) (r : List Int) (o : GO) (z : Zone)
    (cursor : (r.getD 7 0).toNat ≤ g.evs.length) (wasOn : holder g r = (o.p.id : Int))
    (publicZone : keepsStickers z = true) :
    holder (moveTo g o z) r = (g.fresh : Int) := by
  rw [holder_moveTo g r o z cursor]
  simp [StickerTrace.followMove, wasOn, publicZone]

/-- 123.5: moving into a hidden zone releases the sticker. -/
theorem holder_moves_hidden (g : Game) (r : List Int) (o : GO) (z : Zone)
    (cursor : (r.getD 7 0).toNat ≤ g.evs.length) (wasOn : holder g r = (o.p.id : Int))
    (hiddenZone : keepsStickers z = false) :
    holder (moveTo g o z) r = -1 := by
  rw [holder_moveTo g r o z cursor]
  simp [StickerTrace.followMove, wasOn, hiddenZone]

def ownerOf (g : Game) (i : Nat) : Option Nat := (g.objs.find? (·.p.id == i)).map (·.owner)

/-- 123.3, 123.3b, 123.3c: pl may put sticker s on object i now: they own i, have access to s, s is
on no object they own, and they have the ticket counters for its cost -/
def canPut (g : Game) (pl s i : Nat) : Bool :=
  ownerOf g i == some pl && (acc g pl s).isSome &&
  !(onObj g pl s).any (fun old => 0 ≤ old && ownerOf g old.toNat == some pl) &&
  decide (((acc g pl s).map (fun r => (r.getD 5 0).toNat)).getD 0 ≤ g.pctr pl PK.ticket)

def cost (g : Game) (pl s : Nat) : Nat := ((acc g pl s).map (fun r => (r.getD 5 0).toNat)).getD 0

def kindOf (g : Game) (pl s : Nat) : Int := ((acc g pl s).map (fun r => r.getD 2 0)).getD 0
def aOf (g : Game) (pl s : Nat) : Int := ((acc g pl s).map (fun r => r.getD 3 0)).getD 0
def bOf (g : Game) (pl s : Nat) : Int := ((acc g pl s).map (fun r => r.getD 4 0)).getD 0

/-- 123.7a: read the ability printed on an ability sticker before layer effects. -/
def printedAbility (g : Game) (pl s : Nat) : Option Nat :=
  if kindOf g pl s = 1 ∧ 0 ≤ bOf g pl s then some (aOf g pl s).toNat else none

/-- 123.8a: only a power and toughness sticker has printed power and toughness. -/
def printedPT (g : Game) (pl s : Nat) : Option (Int × Int) :=
  if kindOf g pl s = 2 then some (aOf g pl s, bOf g pl s) else none

theorem printedPT_iff (g : Game) (pl s : Nat) (power toughness : Int) :
    printedPT g pl s = some (power, toughness) ↔
      kindOf g pl s = 2 ∧ aOf g pl s = power ∧ bOf g pl s = toughness := by
  by_cases kind : kindOf g pl s = 2 <;> simp [printedPT, kind]

theorem printedAbility_iff (g : Game) (pl s ability : Nat) :
    printedAbility g pl s = some ability ↔ kindOf g pl s = 1 ∧ 0 ≤ bOf g pl s ∧ (aOf g pl s).toNat = ability := by
  by_cases kind : kindOf g pl s = 1 <;> by_cases encoded : 0 ≤ bOf g pl s <;> simp [printedAbility, kind, encoded]

/-- 123.7a: read the printed ability instance from an accessible
nonkeyword ability sticker before any layer effects. -/
def printedAbilityRef (g : Game) (pl sticker : Nat) : Option (Nat × Nat) :=
  if kindOf g pl sticker = 1 then
    StickerTrace.printedAbilityRef (aOf g pl sticker) (bOf g pl sticker)
  else none

/-- Read the printed word from a selected name sticker. Older access rows may
lack a printed word. -/
def printedName (g : Game) (pl s : Nat) : Option (List Char) := do
  let access ← acc g pl s
  let codes := access.drop 6
  if access[2]? == some 0 && !codes.isEmpty then
    some (codes.map (fun code => Char.ofNat code.toNat))
  else none

/-- 123.6d: count occurrences of the requested letters, ignoring case.
Duplicating a requested letter does not count a printed occurrence twice. -/
def printedLettersCount (g : Game) (pl s : Nat) (requested : List Char) : Option Nat :=
  (printedName g pl s).map (fun word =>
    let letters := requested.map Char.toLower
    (word.filter (fun c => letters.contains c.toLower)).length)

def printedLetterCount (g : Game) (pl s : Nat) (letter : Char) : Option Nat :=
  printedLettersCount g pl s [letter]

theorem printedLetterCount_case (g : Game) (pl s : Nat) (a b : Char)
    (sameLetter : a.toLower = b.toLower) :
    printedLetterCount g pl s a = printedLetterCount g pl s b := by
  simp only [printedLetterCount, printedLettersCount, List.map_cons, List.map_nil, sameLetter]

/-- 123.6e: each of A, E, I, O, U, and Y counts at most once. -/
def printedUniqueVowels (g : Game) (pl s : Nat) : Option Nat :=
  (printedName g pl s).map (fun word =>
    let letters := word.map Char.toLower
    (['a', 'e', 'i', 'o', 'u', 'y'].filter letters.contains).length)

theorem printedUniqueVowels_le_six (g : Game) (pl s n : Nat)
    (result : printedUniqueVowels g pl s = some n) : n ≤ 6 := by
  simp only [printedUniqueVowels, Option.map_eq_some_iff] at result
  obtain ⟨word, _, count⟩ := result
  rw [← count]
  exact List.length_filter_le _ _

/-- 123.6a: punctuation stays within a word. Runs of spaces and printed
underscore blanks do not occupy a position in the name. -/
def nameWords (name : String) : List String :=
  (name.splitOn " ").filter (fun word => !word.isEmpty && !word.toList.all (· == '_'))

theorem nameWords_mem (name word : String) :
    word ∈ nameWords name ↔
      word ∈ name.splitOn " " ∧ (!word.isEmpty && !word.toList.all (· == '_')) = true :=
  List.mem_filter

/-- 123.6b/c: insert after the chosen number of words, or at the end if
changes to the base name have left fewer preceding words. -/
def insertNameWords (position : Nat) (add name : List String) : List String :=
  name.take position ++ add ++ name.drop position

theorem insertNameWords_append (position : Nat) (add name : List String)
    (atEnd : name.length ≤ position) :
    insertNameWords position add name = name ++ add := by
  simp [insertNameWords, List.take_of_length_le atEnd, List.drop_of_length_le atEnd]

theorem insertNameWords_keeps (position : Nat) (add name : List String) :
    List.Sublist name (insertNameWords position add name) := by
  unfold insertNameWords
  conv => lhs; rw [← List.take_append_drop position name]
  rw [List.append_assoc]
  exact (List.sublist_append_right add (name.drop position)).append_left (name.take position)

private def nameEdit (g : Game) (i : Nat) (r : List Int) : Option (Nat × Nat × List String) := do
  let position ← r[9]?
  if r[2]? == some 0 && holder g r == (i : Int) then
    let word := String.ofList ((r.drop 10).map (fun code => Char.ofNat code.toNat))
    some ((r.getD 4 0).toNat, position.toNat, nameWords word)
  else none

/-- Read the name with its current stickers. The name dictionary supplies the
spelling of each name ID after the copy and face-down pass. -/
def nameNow (spelling : Nat → Option String) (g : Game) (i : Nat) : Option (List String) := do
  let o ← g.objs.find? (·.p.id == i)
  let base := (l1 g o.p).name
  let name ← if base = 0 then some "" else spelling base
  let edits := ((g.ext sTag).filterMap (nameEdit g i)).mergeSort (fun a b => a.1 ≤ b.1)
  some (edits.foldl (fun result edit => insertNameWords edit.2.1 edit.2.2 result) (nameWords name))

/-- the sticker row once placed -/
def row (g : Game) (pl s i : Nat) : List Int :=
  [(pl : Int), (s : Int), kindOf g pl s, (i : Int), (g.fresh : Int), aOf g pl s, bOf g pl s,
    (g.evs.length : Int), 2]

/-- Pay the tickets and record the placement for the layer readers. -/
def place (pl s i : Nat) (g : Game) : Game :=
  { g with
    fresh := g.fresh + 1
    pctr := fun q j => if q = pl ∧ j = PK.ticket then g.pctr q j - cost g pl s else g.pctr q j
    ext := fun t => if t = sTag then
      (g.ext sTag).filter (fun r => r.take 2 != [(pl : Int), (s : Int)]) ++ [row g pl s i]
      else g.ext t }

/-- "pl puts sticker s on object i": does nothing unless allowed (123.3b) -/
def put (pl s i : Nat) (g : Game) : Game := if canPut g pl s i then place pl s i g else g

private theorem place_book (pl s i : Nat) : BookOnly (place pl s i) := by
  intro g
  simp [place]

theorem put_book (pl s i : Nat) : BookOnly (put pl s i) := by
  intro g
  unfold put
  split
  · exact place_book pl s i g
  · simp

def putE (pl s i : Nat) : EffI := .book (put pl s i) (put_book pl s i)

/-- The chooser is the object's current controller, or its owner where it
has no controller. Position is relative to the name before placement. -/
private def canChooseName (spelling : Nat → Option String) (g : Game)
    (chooser i position : Nat) : Bool :=
  (g.objs.find? (·.p.id == i)).any
    (fun o => (if o.zone == .battlefield then ctlLive g o else holderOf o) == chooser) &&
  (nameNow spelling g i).any (fun name => position ≤ name.length)

def canPutName (spelling : Nat → Option String) (g : Game)
    (pl chooser s i position : Nat) : Bool :=
  canPut g pl s i && canChooseName spelling g chooser i position &&
  (printedName g pl s).any (fun word => !(nameWords (String.ofList word)).isEmpty)

private def placeName (pl s i position : Nat) (codes : List Int) (g : Game) : Game :=
  let placed := place pl s i g
  let stamped := row g pl s i ++ [(position : Int)] ++ codes
  { placed with ext := fun tag =>
      if tag = sTag then
        (g.ext sTag).filter (fun r => r.take 2 != [(pl : Int), (s : Int)]) ++ [stamped]
      else placed.ext tag }

/-- An announcement uses the sticker event tag with the object ID followed by
the character codes of its new name. -/
def nameAnnouncement (spelling : Nat → Option String) (g : Game) (i : Nat) : List Int :=
  (i : Int) :: (String.intercalate " " ((nameNow spelling g i).getD [])).toList.map
    (fun c => (c.toNat : Int))

def putName (spelling : Nat → Option String) (pl chooser s i position : Nat) (g : Game) : Game :=
  if canPutName spelling g pl chooser s i position then
    let codes := ((printedName g pl s).getD []).map (fun c => (c.toNat : Int))
    let placed := placeName pl s i position codes g
    Ext.emit placed sTag (nameAnnouncement spelling placed i)
  else g

private theorem putName_book (spelling : Nat → Option String) (pl chooser s i position : Nat) :
    BookOnly (putName spelling pl chooser s i position) := by
  intro g
  unfold putName
  split
  · simpa [Ext.emit, placeName] using place_book pl s i g
  · simp

def putNameE (spelling : Nat → Option String) (pl chooser s i position : Nat) : EffI :=
  .book (putName spelling pl chooser s i position) (putName_book spelling pl chooser s i position)

theorem putName_requires_choice (spelling : Nat → Option String)
    (pl chooser s i position : Nat) (g : Game)
    (illegal : canPutName spelling g pl chooser s i position = false) :
    (putNameE spelling pl chooser s i position).run g = g := by
  simp [putNameE, EffI.run, putName, illegal]

theorem putName_announces (spelling : Nat → Option String)
    (pl chooser s i position : Nat) (g : Game)
    (legal : canPutName spelling g pl chooser s i position = true) :
    let next := (putNameE spelling pl chooser s i position).run g
    next.evs = g.evs ++ [.ext sTag (nameAnnouncement spelling { next with evs := g.evs } i)] := by
  simp only [putNameE, EffI.run, putName, legal, ite_true, Ext.emit, placeName, place]

private def nameChooser (g : Game) (id : Nat) : Option Nat :=
  (g.objs.find? (·.p.id == id)).map (fun o =>
    if o.zone == .battlefield then ctlLive g o else holderOf o)

private def stickerPosition (spelling : Nat → Option String) (g : Game) (chooser id key : Nat) : Nat :=
  min (g.picks (chooser, key)) ((nameNow spelling g id).map List.length |>.getD 0)

/-- 123.3: available stickers are read from the owner's accessible sheets
at resolution. A name sticker also requires a legal position choice. -/
def placementChoices (spelling : Nat → Option String) (g : Game) (player id positionKey : Nat) :
    List Nat :=
  ((g.ext accTag).filterMap fun access => do
    let owner ← access[0]?
    let sticker ← access[1]?
    if owner = (player : Int) ∧ 0 ≤ sticker then
      let s := sticker.toNat
      if kindOf g player s = 0 then
        let chooser := (nameChooser g id).getD player
        let position := stickerPosition spelling g chooser id positionKey
        if canPutName spelling g player chooser s id position then some s else none
      else if canPut g player s id then some s else none
    else none).eraseDups

/-- A mandatory instruction uses the chosen eligible ID, or the first
eligible ID if no eligible choice was supplied. Zero is a valid sticker ID. -/
def pickPlacement (spelling : Nat → Option String) (g : Game) (player id key positionKey : Nat) :
    Option Nat :=
  let options := placementChoices spelling g player id positionKey
  let preferred := g.picks (player, key)
  if options.contains preferred then some preferred else options.head?

theorem pickPlacement_preferred (spelling : Nat → Option String) (g : Game)
    (player id key positionKey : Nat)
    (legal : g.picks (player, key) ∈ placementChoices spelling g player id positionKey) :
    pickPlacement spelling g player id key positionKey = some (g.picks (player, key)) := by
  simp [pickPlacement, legal]

theorem pickPlacement_eligible (spelling : Nat → Option String) (g : Game)
    (player id key positionKey sticker : Nat)
    (picked : pickPlacement spelling g player id key positionKey = some sticker) :
    sticker ∈ placementChoices spelling g player id positionKey := by
  unfold pickPlacement at picked
  dsimp only at picked
  split at picked
  · simp_all
  · cases options : placementChoices spelling g player id positionKey with
    | nil => simp [options] at picked
    | cons first rest => simp_all

def choosePlacement (spelling : Nat → Option String) (player id key positionKey : Nat) (g : Game) : Game :=
  match pickPlacement spelling g player id key positionKey with
  | none => g
  | some s =>
    if kindOf g player s = 0 then
      let chooser := (nameChooser g id).getD player
      let position := stickerPosition spelling g chooser id positionKey
      putName spelling player chooser s id position g
    else put player s id g

/-- An effect that instructs the player to put a sticker on an object.
The position of a name sticker reads the controller's own choice. -/
def choosePlacementE (spelling : Nat → Option String) (player id key positionKey : Nat) : EffI :=
  .book (choosePlacement spelling player id key positionKey) (by
    intro g
    unfold choosePlacement
    split
    · simp
    · split
      · exact putName_book _ _ _ _ _ _ g
      · exact put_book _ _ _ g)

theorem choosePlacement_no_options (spelling : Nat → Option String) (player id key positionKey : Nat)
    (g : Game) (unavailable : placementChoices spelling g player id positionKey = []) :
    (choosePlacementE spelling player id key positionKey).run g = g := by
  simp [choosePlacementE, EffI.run, choosePlacement, pickPlacement, unavailable]

/-- 123.3 and 123.5: a sticker on a card moved to a hidden zone is
available again. A public-zone move keeps it on the new identity. -/
theorem onObj_after_move (g : Game) (pl s : Nat) (r : List Int) (o : GO) (z : Zone)
    (placed : placement g pl s = some r) (wasOn : holder g r = (o.p.id : Int))
    (cursor : (r.getD 7 0).toNat ≤ g.evs.length) :
    onObj (moveTo g o z) pl s = some (if keepsStickers z then (g.fresh : Int) else -1) := by
  have same : placement (moveTo g o z) pl s = some r := by
    by_cases graveyard : z = .graveyard <;>
      simpa [placement, moveTo, graveyard, descentExt, descentTag, sTag, StickerTrace.tag] using placed
  simp only [onObj, same, Option.map_some, holder_moveTo g r o z cursor, StickerTrace.followMove, wasOn,
    beq_self_eq_true, ite_true]

/-- A legal placement records the timestamp used for the sticker's layer effects. -/
theorem put_timestamp (pl s i : Nat) (g : Game) (h : canPut g pl s i = true) :
    (row g pl s i) ∈ (put pl s i g).ext sTag ∧ (row g pl s i)[4]? = some (Int.ofNat g.fresh) := by
  refine ⟨?_, rfl⟩
  simp [put, h, place]

@[simp] theorem put_evs (pl s i : Nat) (g : Game) : (put pl s i g).evs = g.evs := by
  unfold put
  split <;> rfl

@[simp] theorem holder_put_row (pl s i : Nat) (g : Game) :
    holder (put pl s i g) (row g pl s i) = (i : Int) := by
  simp [holder, StickerTrace.holder, row]

/-- The printed ability is an ordinary granted instance in layer six,
with the placed sticker supplying the object and timestamp. -/
theorem printedSticker_grant_row (g : Game) (player sticker id template index : Nat)
    (legal : canPut g player sticker id = true)
    (printed : printedAbilityRef g player sticker = some (template, index)) :
    [(id : Int), abRk, 0, (template : Int), (g.fresh : Int), -1, (index : Int)] ∈
      UNow.abilityLines (put player sticker id g) := by
  have present := (put_timestamp player sticker id g legal).1
  unfold printedAbilityRef at printed
  split at printed
  · rename_i kind
    apply List.mem_append_right
    apply List.mem_filterMap.mpr
    refine ⟨row g player sticker id, present, ?_⟩
    simp [UNow.stickerAbilityLine, StickerTrace.holder, row, kind, printed]
  · cases printed

/-- 123.9: an art sticker records a marker without adding a layer effect. -/
theorem put_art_marker (pl s i : Nat) (g : Game) (legal : canPut g pl s i = true)
    (kind : kindOf g pl s = 3) :
    artStickered (put pl s i g) i = true ∧
      (put pl s i g).kweffs = g.kweffs ∧ (put pl s i g).pteffs = g.pteffs ∧
      ∀ tag, tag ≠ sTag → (put pl s i g).ext tag = g.ext tag := by
  have mem := (put_timestamp pl s i g legal).1
  refine ⟨List.any_eq_true.mpr ⟨row g pl s i, mem, by simp only [holder_put_row]; simp [row, kind]⟩, ?_⟩
  simp [put, legal, place, sTag, StickerTrace.tag]
  intro tag other
  simp [other]

/-- An older sticker with an independently stored layer effect can move after its
effect is represented by the sticker record. Art stickers have no such effect. -/
def canMove (g : Game) (pl s i : Nat) : Bool :=
  ownerOf g i == some pl &&
    (onObj g pl s).any (fun old => decide (0 ≤ old) && (ownerOf g old.toNat).isSome && old != (i : Int)) &&
    (kindOf g pl s == 3 || (placement g pl s).any (fun r =>
      (r[9]?).isNone && (decide (2 ≤ r.getD 8 0) ||
        (r.getD 2 0 == 2 && decide (1 ≤ r.getD 8 0)))))

/-- 123.3d: moving a sticker already on an object costs no tickets. -/
def moveSticker (pl s i : Nat) (g : Game) : Game :=
  if canMove g pl s i then { place pl s i g with pctr := g.pctr } else g

private theorem moveSticker_book (pl s i : Nat) : BookOnly (moveSticker pl s i) := by
  intro g
  unfold moveSticker
  split
  · exact place_book pl s i g
  · simp

def moveStickerE (pl s i : Nat) : EffI := .book (moveSticker pl s i) (moveSticker_book pl s i)

theorem moveSticker_no_tickets (pl s i : Nat) (g : Game) :
    ((moveStickerE pl s i).run g).pctr = g.pctr := by
  change (moveSticker pl s i g).pctr = g.pctr
  unfold moveSticker
  split <;> rfl

theorem moveSticker_records (pl s i : Nat) (g : Game) (allowed : canMove g pl s i = true) :
    let next := (moveStickerE pl s i).run g
    row g pl s i ∈ next.ext sTag ∧ holder next (row g pl s i) = (i : Int) ∧
      next.fresh = g.fresh + 1 := by
  simp [moveStickerE, EffI.run, moveSticker, allowed, place, holder, StickerTrace.holder, row]

def moveArt (pl s i : Nat) (g : Game) : Game :=
  if kindOf g pl s == 3 then moveSticker pl s i g else g

def moveArtE (pl s i : Nat) : EffI :=
  .book (moveArt pl s i) (by
    intro g
    unfold moveArt
    split
    · exact moveSticker_book pl s i g
    · simp)

theorem moveArt_no_tickets (pl s i : Nat) (g : Game) :
    ((moveArtE pl s i).run g).pctr = g.pctr := by
  change (moveArt pl s i g).pctr = g.pctr
  unfold moveArt
  split
  · exact moveSticker_no_tickets pl s i g
  · rfl

theorem moveArt_marker (pl s i : Nat) (g : Game) (kind : kindOf g pl s = 3)
    (own : ownerOf g i = some pl) (old : Int) (placed : onObj g pl s = some old)
    (present : 0 ≤ old) (existing : (ownerOf g old.toNat).isSome = true) (different : old ≠ (i : Int)) :
    artStickered ((moveArtE pl s i).run g) i = true ∧
      ((moveArtE pl s i).run g).fresh = g.fresh + 1 := by
  have allowed : canMove g pl s i = true := by
    simp [canMove, kind, own, placed, present, existing, different]
  have spec := moveSticker_records pl s i g allowed
  change artStickered (moveArt pl s i g) i = true ∧ (moveArt pl s i g).fresh = _
  simp only [moveArt, kind, beq_self_eq_true, if_true]
  refine ⟨List.any_eq_true.mpr ⟨row g pl s i, spec.1, ?_⟩, spec.2.2⟩
  have held : holder (moveSticker pl s i g) (row g pl s i) = (i : Int) := spec.2.1
  simp only [held]
  simp [row, kind]

/-- An instruction moving a name sticker uses a new position chosen on the
destination object and its recorded printed word. -/
private def movingNameCodes (g : Game) (pl s i : Nat) : Option (List Int) := do
  let placed ← placement g pl s
  let old := holder g placed
  let codes := placed.drop 10
  if kindOf g pl s == 0 && placed[2]? == some 0 && !codes.isEmpty &&
      0 ≤ old && old != (i : Int) && ownerOf g old.toNat == some pl && ownerOf g i == some pl then
    some codes
  else none

def moveName (spelling : Nat → Option String) (pl chooser s i position : Nat) (g : Game) : Game :=
  if canChooseName spelling g chooser i position then
    match movingNameCodes g pl s i with
    | none => g
    | some codes =>
      let placed := { placeName pl s i position codes g with pctr := g.pctr }
      Ext.emit placed sTag (nameAnnouncement spelling placed i)
  else g

def moveNameE (spelling : Nat → Option String) (pl chooser s i position : Nat) : EffI :=
  .book (moveName spelling pl chooser s i position) (by
    intro g
    unfold moveName
    split
    · split
      · simp
      · simpa [Ext.emit, placeName] using place_book pl s i g
    · simp)

theorem moveName_no_tickets (spelling : Nat → Option String)
    (pl chooser s i position : Nat) (g : Game) :
    ((moveNameE spelling pl chooser s i position).run g).pctr = g.pctr := by
  unfold moveNameE EffI.run moveName
  split
  · split <;> rfl
  · rfl

/-- A legal placement consumes its timestamp from the shared counter. -/
theorem put_fresh (pl s i : Nat) (g : Game) (h : canPut g pl s i = true) :
    ((putE pl s i).run g).fresh = g.fresh + 1 := by
  simp [putE, EffI.run, put, h, place]

/-- Two consecutive legal placements record strictly increasing timestamps. -/
theorem put_later (g : Game) (pl s i nextPl nextS nextI : Nat)
    (first : canPut g pl s i = true)
    (second : canPut (put pl s i g) nextPl nextS nextI = true) :
    (row (put pl s i g) nextPl nextS nextI)[4]? = some (Int.ofNat (g.fresh + 1)) ∧
      row (put pl s i g) nextPl nextS nextI ∈
        (put nextPl nextS nextI (put pl s i g)).ext sTag := by
  obtain ⟨recorded, stamp⟩ := put_timestamp nextPl nextS nextI (put pl s i g) second
  have fresh : (put pl s i g).fresh = g.fresh + 1 := put_fresh pl s i g first
  exact ⟨fresh ▸ stamp, recorded⟩

end CR.Sticker
