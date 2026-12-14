import CR.Events

namespace CR.StickerTrace

/-- Extension store tag for placed stickers. -/
def tag : Nat := 80

/-- A sticker stays on a card entering a public zone. Phasing keeps its holder. -/
def keepsStickers : Zone → Bool
  | .hand | .library | .outside => false
  | _ => true

def followMove (holder : Int) : Event → Int
  | .zone old new _ dest =>
    if holder == (old : Int) then (if keepsStickers dest then (new : Int) else -1) else holder
  | _ => holder

/-- The current holder of a sticker, after following zone changes since placement.
Legacy rows rely on the game’s nonreused object IDs and start at the beginning of the log. -/
def holder (events : List Event) (r : List Int) : Int :=
  (events.drop (r.getD 7 0).toNat).foldl followMove (r.getD 3 (-1))

end CR.StickerTrace
