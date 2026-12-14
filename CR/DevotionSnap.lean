import CR.GameValidP3
import CR.LayerType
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

open CR CR.Gm CR.GameValid CR.LayerMap

structure DevotionObject where
  id : Nat
  view : UNow.CV
  symbols : List Nat

/-- Each entry describes one printed mana symbol by its color mask.
Hybrid symbols can have several bits but still occupy one entry. -/
def countSymbols (colors : Nat) (symbols : List Nat) : Nat :=
  symbols.countP fun symbol => (symbol &&& colors) != 0

/-- Take the layer-3 view before later rows or the legacy layer-4 type
fold can affect the board a devotion adjustment reads. -/
def devotionSnapshot (manaSymbols : Nat → List Nat) (g : Game) : List DevotionObject :=
  let ext := fun tag => if tag = 20 then [] else g.ext tag
  let early : Game := { g with teffs := [], teffAP := [], ext }
  let rows := (UNow.uRows early).filter (fun row => row.layer.rank ≤ 3)
  (g.objs.filter (fun o => onBf o && !(g.out.any (·.1 == o.p.id)))).map fun o =>
    let own := (UNow.uOwn early o).filter (fun effect => effect.layer.rank ≤ 3)
    let view := UNow.uPass (objIds early) (UNow.uBase early.tbase early o) own rows o.p.id
    let mana := if downNow early o.p.id then [] else manaSymbols (l1k early o).name
    ⟨o.p.id, view, mana⟩

def baseDevotion (board : List DevotionObject) (player colors : Nat) : Nat :=
  (board.filter (fun o => o.view.ctrl == player)).foldl
    (fun total o => total + countSymbols colors o.symbols) 0

/-- A devotion adjustment sees the same early board as the symbol count. -/
def liveDevotion (manaSymbols : Nat → List Nat)
    (adjust : List DevotionObject → Nat → Nat → Int) (g : Game) (player colors : Nat) : Nat :=
  let board := devotionSnapshot manaSymbols g
  ((baseDevotion board player colors : Int) + adjust board player colors).toNat

/-- Read devotion when the instruction resolves so control and copy
changes made earlier in the same effect are visible. -/
def withDevotion (manaSymbols : Nat → List Nat) (adjust : List DevotionObject → Nat → Nat → Int)
    (player colors : Nat) (effect : Nat → EffI) : EffI :=
  .look (fun g => liveDevotion manaSymbols adjust g player colors) effect

theorem withDevotion_run (manaSymbols : Nat → List Nat)
    (adjust : List DevotionObject → Nat → Nat → Int) (g : Game)
    (player colors : Nat) (effect : Nat → EffI) :
    (withDevotion manaSymbols adjust player colors effect).run g =
      (effect (liveDevotion manaSymbols adjust g player colors)).run g := rfl

theorem countSymbols_bound (colors : Nat) (symbols : List Nat) :
    countSymbols colors symbols ≤ symbols.length :=
  List.countP_le_length

theorem countHybrid_once (colors symbol : Nat) (hit : symbol &&& colors ≠ 0) :
    countSymbols colors [symbol] = 1 := by
  simp [countSymbols, hit]

theorem devotion_legacy_types_irrelevant (manaSymbols : Nat → List Nat) (g : Game) (types) :
    devotionSnapshot manaSymbols { g with teffs := types } = devotionSnapshot manaSymbols g := rfl

/-- "this creature" keeps pointing at object 7 even if it stops being a creature -/
def thisRef (id : Nat) (_stillMatches : Bool) : Nat := id
theorem ref_stable (b : Bool) : thisRef 7 b = 7 := rfl

end CR.DevotionSnap
