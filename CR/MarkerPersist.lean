/-!
# GAP 33 (122.2/400.7 vs 123.5): counters vanish on zone change, stickers persist (public zones)
General rule: 400.7 makes the moved card a NEW object; everything on the old object is lost
UNLESS a rule names it as persisting. Markers carry a persistence set of zones:
counters = {} (122.2), stickers = isPublic zones (123.5). One mechanism, per-marker data.
-/
namespace CR.MarkerPersist

inductive Zone | battlefield | graveyard | exile | stack | command | hand | library
  deriving DecidableEq

def isPublic : Zone → Bool
  | .hand | .library => false
  | _ => true

structure Marker where
  persistsTo : Zone → Bool

def counter : Marker := ⟨fun _ => false⟩
def sticker : Marker := ⟨isPublic⟩

def afterMove (ms : List Marker) (z : Zone) : List Marker := ms.filter (·.persistsTo z)

theorem counters_vanish (z : Zone) : afterMove [counter] z = [] := rfl
theorem sticker_to_gy : (afterMove [sticker] .graveyard).length = 1 := rfl
theorem sticker_to_hand : afterMove [sticker] .hand = [] := rfl

end CR.MarkerPersist
