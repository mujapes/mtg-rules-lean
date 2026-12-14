import CR.GameValid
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

def manaValueNow (R : Rules) (g : Game) (o : GO) : Nat :=
  R.mv o.p.name + R.xs o.p.name * manaCostX g o

theorem off_stack_mana_value (R : Rules) (g : Game) (o : GO) (h : o.zone ≠ .stack) :
    manaValueNow R g o = R.mv o.p.name := by
  simp [manaValueNow, manaCostX, h]

/-- 202.3e: on the stack each printed X contributes the announced value. -/
theorem on_stack_mana_value (R : Rules) (g : Game) (o : GO) (x : Nat)
    (stack : o.zone = .stack) (recorded : recordedCastX g o.p.id = some x) :
    manaValueNow R g o = R.mv o.p.name + R.xs o.p.name * x := by
  simp [manaValueNow, manaCostX, stack, recorded]

/-- 202.3e: the cascading spell's mana value (card MV + X times the {X} count, X from its cast
choices), and its controller, read when the trigger resolves -/
def cascLoop (R : Rules) (g : Game) (chs : List (Nat × (Nat × Nat × List Tgt))) (sid : Nat) : EffI :=
  match lastObj g (g.evs.length + 1) sid with
  | none => .prims sid []
  | some o =>
    let x := (recordedCastX g sid).getD (((chs.lookup sid).map (·.2.1)).getD 0)
    cascE o.p.ctrl (cascKey + 1 + sid) cascKey (R.mv o.p.name + R.xs o.p.name * x) R.isLand R.mv R.smv (g.objs.length + 1)

end CR.Dig
