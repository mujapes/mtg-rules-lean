/-!
# GAP 89 (700.5a): devotion reads characteristics after layers 1-3 only (mid-layer read point)
Engine: the layer pipeline exposes a snapshot after L3; devotion is a function of that snapshot,
so later layers (e.g. L4+ type/ability changes) can't change it.
# GAP 90 (700.7): "this [quality]" refers to the OBJECT by id, not a filter.
# GAP 88 (700.2e): several possible choosers -> the controller picks one (player choice).
-/
namespace CR.DevotionSnap

structure Chars where
  manaSymbolsOfColor : Nat
  isCreature : Bool

abbrev Layer := Chars → Chars

def runLayers (ls : List Layer) (c : Chars) : Chars := ls.foldl (fun acc l => l acc) c

def devotion (l1to3 _later : List Layer) (c : Chars) : Nat :=
  (runLayers l1to3 c).manaSymbolsOfColor

theorem later_irrelevant (a b1 b2 : List Layer) (c : Chars) :
    devotion a b1 c = devotion a b2 c := rfl

/-- "this creature" keeps pointing at object 7 even if it stops being a creature -/
def thisRef (id : Nat) (_stillMatches : Bool) : Nat := id
theorem ref_stable (b : Bool) : thisRef 7 b = 7 := rfl

end CR.DevotionSnap
