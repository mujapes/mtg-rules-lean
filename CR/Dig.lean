import CR.GameValid
import CR.MVSymbols
import CR.FlipCard
/-!
# One general dig: "exile cards from the top of your library until ..." (701.57a, 702.85a)

Shared by discover (CR/Discover.lean) and cascade (here, wired into the loop by
GameValidAll.rulesC): exile the top card while it is not a hit (`stop`), collecting the misses;
on a hit the `take` effect gets the misses and the hit; an empty library puts the misses back.
The step-by-step "until" is a forced 608.2d choice (`EffI.choose` with exactly one possible
option: the state of the top card). Misses go to the bottom in a random order (EffI.bottom).
Free casts are permissions in Game.fcast (`grantTo`), used in the loop's free-cast window.
-/
namespace CR.Dig
open CR CR.Gm CR.GameValid

/-- the top card of pl's library (the first of pl's library objects) -/
def topOf (g : Game) (pl : Nat) : Option GO := g.objs.find? (isZ .library pl)

/-- the state of the top card for a stop rule: 0 = no card, 1 = a hit, 2 = a miss -/
def topK (stop : GO → Bool) (pl : Nat) (g : Game) : Nat :=
  match topOf g pl with
  | none => 0
  | some o => if stop o then 1 else 2

/-- 608.2g: pl may cast object h now; z = where it goes if not cast (none = it stays) -/
def grantTo (pl h : Nat) (z : Option Zone) : EffI :=
  .book (fun g => { g with fcast := g.fcast ++ [(pl, h, z)] }) (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

/-- exiled cards back into the library (new ids collected), then to the bottom in random order -/
def backE (pl : Nat) : List Nat → List Nat → EffI
  | [], acc => .bottom pl (fun o => acc.contains o.p.id)
  | m :: r, acc => .bind (.move m .library) (fun x => backE pl r (acc ++ [x]))

/-- the general dig with at most `fuel` exiles; kb = key of the forced choice -/
def dig (pl kb : Nat) (stop : GO → Bool) (take : List Nat → Nat → EffI) : Nat → List Nat → EffI
  | 0, ms => backE pl ms []
  | f + 1, ms => .choose pl kb false 0 3 (fun g i => i == topK stop pl g) (fun i =>
      if i == 1 then .bind (.first (isZ .library pl) .exile) (take ms)
      else if i == 2 then .bind (.first (isZ .library pl) .exile) (fun x => dig pl kb stop take f (ms ++ [x]))
      else backE pl ms [])

/-- 702.85a stop: a nonland card with mana value less than N -/
def cascHit (isLand : Nat → Bool) (mv : Nat → Nat) (N : Nat) (o : GO) : Bool :=
  !isLand o.p.name && decide (mv o.p.name < N)

/-- 702.85a/c: the hit h may be cast without paying its mana cost if the resulting spell's mana
value is less than N; then the misses go to the bottom in random order. Not cast (declined, or
too big) = it goes to the bottom with them. A granted but unused permission sends h to the
library bottom when the window closes (fallback .library: moveTo puts it last = bottom) -/
def cascTake (pl k N : Nat) (smv : Game → Nat → Nat) (ms : List Nat) (h : Nat) : EffI :=
  .choose pl k false 1 2 (fun g i => i != 0 || decide (smv g h < N))
    (fun i => if i == 0 then .seq (grantTo pl h (some .library)) (backE pl ms []) else backE pl (ms ++ [h]) [])

/-- 702.85a: cascade for player pl from a spell with mana value N -/
def cascE (pl k kb N : Nat) (isLand : Nat → Bool) (mv : Nat → Nat) (smv : Game → Nat → Nat) (fuel : Nat) : EffI :=
  dig pl kb (cascHit isLand mv N) (cascTake pl k N smv) fuel []

/-- the card name of object sid, or (last known, 608.2h) of the object it became by zone moves -/
def lastObj (g : Game) : Nat → Nat → Option GO
  | 0, _ => none
  | f + 1, sid => match g.objs.find? (·.p.id == sid) with
    | some o => some o
    | none => match g.evs.findSome? (fun e => match e with | .zone a b _ _ => if a == sid then some b else none | _ => none) with
      | some n => lastObj g f n
      | none => none

/-- Read the X chosen for a particular cast. None distinguishes a cast
without a record from a player who chose zero. -/
def recordedCastX (g : Game) (spell : Nat) : Option Nat :=
  (((g.ext 55).find? (fun row => row.head? == some (spell : Int))).bind
    (fun row => row[1]?)).map Int.toNat

/-- 107.3g/h: an object's printed mana-cost X is zero off the stack. A
spell retains the X chosen for its casting cost. -/
def manaCostX (g : Game) (o : GO) : Nat :=
  if o.zone = .stack then (recordedCastX g o.p.id).getD 0 else 0

/-- Names whose printed mana costs contribute to this object's mana
value. The layout and component records distinguish the ordinary special
faces, while a layer-one copy supplies the copied name. -/
def manaCostNames (g : Game) (o : GO) : List Nat :=
  let liveName := (l1 g o.p).name
  let frontName := (o.nrm.getD (o.cvo.getD o.p)).name
  if downNow g o.p.id then []
  else if l1Hit g o.p.id then [liveName]
  else if o.lay == Lay.meld && onBf o &&
      (g.objs.any fun part => part.partOf == some o.p.id) then
    frontName :: ((g.objs.filter fun part => part.partOf == some o.p.id).map fun part =>
      (part.nrm.getD part.p).name)
  else if o.lay == Lay.tdfc &&
      (g.tback.any (·.1 == o.p.id) ||
        (o.zone == .stack && o.alt.any (fun face => face.name == liveName))) then
    if o.copy then [] else [frontName]
  else if o.lay == Lay.flip && onBf o && CR.Flip.isFlipped o then [frontName]
  else if o.lay == Lay.split && onBf o && o.nrm.isSome then
    (splitAbilityNames g o).getD []
  else if (o.lay == Lay.split || o.lay == Lay.fuse) && !o.alt.isEmpty &&
      (o.zone != .stack || (o.lay == Lay.fuse && liveName == frontName)) then
    (o.alt.take 2).map (·.name)
  else [liveName]

def manaValueWithX (R : Rules) (g : Game) (o : GO) (x : Nat) : Nat :=
  ((manaCostNames g o).map fun name => R.mv name + R.xs name * x).sum

def manaValueNow (R : Rules) (g : Game) (o : GO) : Nat :=
  manaValueWithX R g o (manaCostX g o)

theorem off_stack_mana_value (R : Rules) (g : Game) (o : GO) (h : o.zone ≠ .stack) :
    manaValueNow R g o = ((manaCostNames g o).map R.mv).sum := by
  simp [manaValueNow, manaValueWithX, manaCostX, h]

/-- 709.5: only unlocked Room doors contribute to battlefield mana value. -/
theorem room_mana_value (R : Rules) (g : Game) (o : GO)
    (room : o.lay = Lay.split) (battlefield : o.zone = .battlefield)
    (normal : o.nrm.isSome = true) (faceup : downNow g o.p.id = false)
    (original : l1Hit g o.p.id = false) :
    manaValueNow R g o = (((splitAbilityNames g o).getD []).map R.mv).sum := by
  have offStack : o.zone ≠ .stack := by simp [battlefield]
  rw [off_stack_mana_value _ _ _ offStack]
  simp [manaCostNames, room, battlefield, onBf, normal, faceup, original, Lay.split, Lay.fuse,
    Lay.meld, Lay.tdfc, Lay.flip]

theorem flipped_card_mana_value (R : Rules) (g : Game) (o : GO)
    (layout : o.lay = Lay.flip) (battlefield : o.zone = .battlefield)
    (flipped : CR.Flip.isFlipped o = true) (faceup : downNow g o.p.id = false)
    (original : l1Hit g o.p.id = false) :
    manaValueNow R g o = R.mv (o.nrm.getD (o.cvo.getD o.p)).name := by
  have offStack : o.zone ≠ .stack := by simp [battlefield]
  rw [off_stack_mana_value _ _ _ offStack]
  simp [manaCostNames, layout, battlefield, onBf, flipped, faceup, original, Lay.flip,
    Lay.meld, Lay.tdfc]

/-- 202.3e: on the stack each printed X contributes the announced value. -/
theorem on_stack_mana_value (R : Rules) (g : Game) (o : GO) (x : Nat)
    (stack : o.zone = .stack) (recorded : recordedCastX g o.p.id = some x) :
    manaValueNow R g o = manaValueWithX R g o x := by
  simp [manaValueNow, manaCostX, stack, recorded]

theorem face_down_mana_value (R : Rules) (g : Game) (o : GO) (down : downNow g o.p.id = true) :
    manaValueNow R g o = 0 := by
  simp [manaValueNow, manaValueWithX, manaCostNames, down]

theorem transform_back_mana_cost (g : Game) (o : GO) (faceUp : downNow g o.p.id = false)
    (ordinary : l1Hit g o.p.id = false) (layout : o.lay = Lay.tdfc)
    (back : g.tback.any (·.1 == o.p.id) = true) :
    manaCostNames g o = if o.copy then [] else [(o.nrm.getD (o.cvo.getD o.p)).name] := by
  simp [manaCostNames, faceUp, ordinary, layout, back, Lay.tdfc, Lay.meld, Lay.flip]

theorem split_mana_cost_off_stack (g : Game) (o : GO) (faceUp : downNow g o.p.id = false)
    (ordinary : l1Hit g o.p.id = false) (layout : o.lay = Lay.split ∨ o.lay = Lay.fuse)
    (outside : o.zone ≠ .stack) (offBattlefield : o.zone ≠ .battlefield) (halves : o.alt.isEmpty = false) :
    manaCostNames g o = (o.alt.take 2).map (·.name) := by
  rcases layout with l | l <;>
    simp [manaCostNames, faceUp, ordinary, l, outside, offBattlefield, onBf, halves, Lay.split, Lay.fuse, Lay.meld, Lay.tdfc, Lay.flip]

theorem fused_spell_mana_cost (g : Game) (o : GO) (faceUp : downNow g o.p.id = false)
    (ordinary : l1Hit g o.p.id = false) (layout : o.lay = Lay.fuse) (stack : o.zone = .stack)
    (combined : o.p.name = (o.nrm.getD (o.cvo.getD o.p)).name) (halves : o.alt.isEmpty = false) :
    manaCostNames g o = (o.alt.take 2).map (·.name) := by
  rw [manaCostNames, l1_plain g o.p ordinary]
  simp [faceUp, ordinary, layout, stack, combined, halves, Lay.split, Lay.fuse, Lay.meld, Lay.tdfc, Lay.flip]

theorem meld_mana_cost (g : Game) (o : GO) (faceUp : downNow g o.p.id = false)
    (ordinary : l1Hit g o.p.id = false) (layout : o.lay = Lay.meld) (field : onBf o = true)
    (components : (g.objs.any fun part => part.partOf == some o.p.id) = true) :
    manaCostNames g o =
      (o.nrm.getD (o.cvo.getD o.p)).name ::
        ((g.objs.filter fun part => part.partOf == some o.p.id).map fun part => (part.nrm.getD part.p).name) := by
  simp [manaCostNames, faceUp, ordinary, layout, field, components]

/-- Printed options count the largest mana component of each symbol.
An X is kept separately from symbols whose value is fixed. -/
inductive PrintedManaSymbol where
  | fixed (options : List MVSymbols.Opt)
  | x

def printedManaPart : PrintedManaSymbol → Nat
  | .fixed options => MVSymbols.symMV options
  | .x => 0

def printedManaColors : PrintedManaSymbol → Nat
  | .fixed options => SB.printedColor (options.map MVSymbols.colorOf) none
  | .x => 0

/-- Build the base color from printed symbols before any payment choice. -/
def withPrintedManaColor (card : SB.Perm) (symbols : List PrintedManaSymbol)
    (indicator : Option Nat) : SB.Perm :=
  { card with color := SB.printedColor (symbols.map printedManaColors) indicator }

private def manaComponent : MVSymbols.Opt → Option Cost
  | .mana amount => some { colored := {}, generic := amount }
  | .colored color => some
      { colored := ofList (0 :: (List.range 5).map (fun index => if index = color.val then 1 else 0)),
        generic := 0 }
  | .life _ => none

/-- Derive the two mana halves of a hybrid symbol from the same printed
description used for color and mana value. -/
def printedHybridHalves : PrintedManaSymbol → Option (Cost × Cost)
  | .fixed [first, second] => do
    if MVSymbols.colorOf first == 0 && MVSymbols.colorOf second == 0 then none else
      return (← manaComponent first, ← manaComponent second)
  | _ => none

/-- The fixed base cost supplied by the caller contains the remaining
symbols. A provided printed entry supplies only its hybrid components. -/
def withPrintedHybridCosts (R : Rules)
    (printed : Nat → Option Nat → Option (List PrintedManaSymbol)) : Rules :=
  { R with hybridSymbols := fun name alt =>
      ((printed name alt).map (·.filterMap printedHybridHalves)).getD (R.hybridSymbols name alt) }

theorem printed_mono_hybrid_halves :
    printedHybridHalves (.fixed [.mana 2, .colored 2]) =
      some ({ colored := {}, generic := 2 }, { colored := { b := 1 }, generic := 0 }) := rfl

theorem hybridManaValue (a b : Nat) :
    printedManaPart (.fixed [.mana a, .mana b]) = max a b := by
  simp [printedManaPart, MVSymbols.symMV, MVSymbols.manaOf]

theorem phyrexianManaValue (life : Nat) :
    printedManaPart (.fixed [.mana 1, .life life]) = 1 := rfl

def printedXs (symbols : List PrintedManaSymbol) : Nat :=
  (symbols.filter fun symbol => match symbol with | .x => true | _ => false).length

/-- Install printed symbol data for the shared mana-value readers.
Cards with an existing numeric definition keep it when no entry is supplied. -/
def withManaCostSymbols (R : Rules) (printed : Nat → Option (List PrintedManaSymbol)) : Rules :=
  { R with mv := fun name => ((printed name).map fun symbols => (symbols.map printedManaPart).sum).getD (R.mv name)
           xs := fun name => ((printed name).map printedXs).getD (R.xs name)
           smv := fun g id => match g.objs.find? (·.p.id == id) with
             | none => R.smv g id
             | some o => ((printed o.p.name).map fun symbols => (symbols.map printedManaPart).sum).getD (R.smv g id) }

theorem manaValue_fromSymbols (R : Rules) (printed : Nat → Option (List PrintedManaSymbol))
    (g : Game) (o : GO) (symbols : List PrintedManaSymbol) (available : printed o.p.name = some symbols)
    (costNames : manaCostNames g o = [o.p.name]) :
    manaValueNow (withManaCostSymbols R printed) g o =
      (symbols.map printedManaPart).sum + printedXs symbols * manaCostX g o := by
  simp [manaValueNow, manaValueWithX, withManaCostSymbols, available, costNames]

theorem manaValue_noPrintedCost (R : Rules) (printed : Nat → Option (List PrintedManaSymbol))
    (g : Game) (o : GO) (available : printed o.p.name = some [])
    (costNames : manaCostNames g o = [o.p.name]) :
    manaValueNow (withManaCostSymbols R printed) g o = 0 := by
  simp [manaValue_fromSymbols R printed g o _ available costNames, printedXs]

theorem manaValue_hybrid_phyrexian (R : Rules) (printed : Nat → Option (List PrintedManaSymbol))
    (g : Game) (o : GO)
    (available : printed o.p.name = some [.fixed [.mana 2, .mana 1], .fixed [.mana 1, .life 2]])
    (costNames : manaCostNames g o = [o.p.name]) :
    manaValueNow (withManaCostSymbols R printed) g o = 3 := by
  simp [manaValue_fromSymbols R printed g o _ available costNames, printedManaPart, printedXs, MVSymbols.hybrid_2B, MVSymbols.phyrexian_B]

/-- 202.3e: the cascading spell's mana value (card MV + X times the {X} count, X from its cast
choices), and its controller, read when the trigger resolves -/
def cascLoop (R : Rules) (g : Game) (chs : List (Nat × (Nat × Nat × List Tgt))) (sid : Nat) : EffI :=
  match lastObj g (g.evs.length + 1) sid with
  | none => .prims sid []
  | some o =>
    let x := (recordedCastX g sid).getD (((chs.lookup sid).map (·.2.1)).getD 0)
    let value := if o.zone == .stack then manaValueWithX R g o x else R.mv o.p.name + R.xs o.p.name * x
    cascE o.p.ctrl (cascKey + 1 + sid) cascKey value R.isLand R.mv R.smv (g.objs.length + 1)

end CR.Dig
