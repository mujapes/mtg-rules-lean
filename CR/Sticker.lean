import CR.LayerStore
import CR.PlayerCtrGame
/-!
# W4: stickers (123) as layer effects on the machine's stores

A sticker is not an object (123.1): it is a row of the sticker store (extension tag 80)
  `[owner, sticker id, kind, object id or -1, timestamp, a, b, event cursor, layer-reader flag]`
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
on no object they own (here: on no object), and they have the ticket counters for its cost -/
def canPut (g : Game) (pl s i : Nat) : Bool :=
  ownerOf g i == some pl && (acc g pl s).isSome && (onObj g pl s).all (· < 0) &&
  decide (((acc g pl s).map (fun r => (r.getD 5 0).toNat)).getD 0 ≤ g.pctr pl PK.ticket)

def cost (g : Game) (pl s : Nat) : Nat := ((acc g pl s).map (fun r => (r.getD 5 0).toNat)).getD 0

def kindOf (g : Game) (pl s : Nat) : Int := ((acc g pl s).map (fun r => r.getD 2 0)).getD 0
def aOf (g : Game) (pl s : Nat) : Int := ((acc g pl s).map (fun r => r.getD 3 0)).getD 0
def bOf (g : Game) (pl s : Nat) : Int := ((acc g pl s).map (fun r => r.getD 4 0)).getD 0

/-- 123.7a: read the ability printed on an ability sticker before layer effects. -/
def printedAbility (g : Game) (pl s : Nat) : Option Nat :=
  if kindOf g pl s = 1 then some (aOf g pl s).toNat else none

/-- 123.8a: only a power and toughness sticker has printed power and toughness. -/
def printedPT (g : Game) (pl s : Nat) : Option (Int × Int) :=
  if kindOf g pl s = 2 then some (aOf g pl s, bOf g pl s) else none

theorem printedPT_iff (g : Game) (pl s : Nat) (power toughness : Int) :
    printedPT g pl s = some (power, toughness) ↔
      kindOf g pl s = 2 ∧ aOf g pl s = power ∧ bOf g pl s = toughness := by
  by_cases kind : kindOf g pl s = 2 <;> simp [printedPT, kind]

theorem printedAbility_iff (g : Game) (pl s ability : Nat) :
    printedAbility g pl s = some ability ↔ kindOf g pl s = 1 ∧ (aOf g pl s).toNat = ability := by
  by_cases kind : kindOf g pl s = 1 <;> simp [printedAbility, kind]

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
    (onObj g pl s).any (fun old => decide (0 ≤ old) && old != (i : Int)) &&
    (kindOf g pl s == 3 || (placement g pl s).any (fun r =>
      decide (2 ≤ r.getD 8 0) || (r.getD 2 0 == 2 && decide (1 ≤ r.getD 8 0))))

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
    (present : 0 ≤ old) (different : old ≠ (i : Int)) :
    artStickered ((moveArtE pl s i).run g) i = true ∧
      ((moveArtE pl s i).run g).fresh = g.fresh + 1 := by
  have allowed : canMove g pl s i = true := by
    simp [canMove, kind, own, placed, present, different]
  have spec := moveSticker_records pl s i g allowed
  change artStickered (moveArt pl s i g) i = true ∧ (moveArt pl s i g).fresh = _
  simp only [moveArt, kind, beq_self_eq_true, if_true]
  refine ⟨List.any_eq_true.mpr ⟨row g pl s i, spec.1, ?_⟩, spec.2.2⟩
  have held : holder (moveSticker pl s i g) (row g pl s i) = (i : Int) := spec.2.1
  simp only [held]
  simp [row, kind]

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
