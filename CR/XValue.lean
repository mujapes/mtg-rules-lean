import CR.GameValidAllP4
/-!
# GAP 13: one function decides X (107.3a/b/f/n)
Inputs: does text define X (then that), is X in a cost being paid, is it cast without paying a cost
containing X (107.3b -> 0), is this a delayed trigger inheriting a parent X (107.3n), else the
controller's choice (107.3a when announced, 107.3f at the appropriate time).
-/
namespace CR.XVal

inductive Src where
  | defined (v : Nat)           -- text defines X
  | costFree                    -- {X} in mana cost, cast paying neither mana cost nor alt cost with X
  | inherited (parent : Nat)    -- delayed trigger from a spell whose X was chosen (107.3n)
  | chosen (v : Nat)            -- 107.3a / 107.3f controller's choice

def x : Src → Nat
  | .defined v => v
  | .costFree => 0
  | .inherited p => p
  | .chosen v => v

theorem free_zero : x .costFree = 0 := rfl
theorem delayed_same (p : Nat) : x (.inherited p) = p := rfl

/-- classification is total and text wins: an X defined by text is never a free choice -/
def classify (textDef : Option Nat) (inCost freeCast : Bool) (parent : Option Nat) (choice : Nat) : Src :=
  match textDef with
  | some v => .defined v
  | none => if inCost && freeCast then .costFree else
      match parent with
      | some p => .inherited p
      | none => .chosen choice

theorem text_wins (v inC fc par ch) : x (classify (some v) inC fc par ch) = v := rfl
theorem free_cast_zero (par ch) : x (classify none true true par ch) = 0 := rfl

open CR CR.Gm CR.GameValid CR.GameValidAll

/-- An unrestricted number choice is a player input in the resolution
record. Read it when the continuation runs, without imposing a finite cap. -/
def chooseNumber (controller key : Nat) (body : Nat → EffI) : EffI :=
  .look (fun g => g.picks (controller, key)) body

theorem chooseNumber_resolves (controller key number : Nat) (body : Nat → EffI)
    (g : Game) (h : g.picks (controller, key) = number) :
    (chooseNumber controller key body).run g = (body number).run g := by
  simp [chooseNumber, EffI.run, h]

theorem chooseNumber_input (controller key number : Nat) (body : Nat → EffI) (g : Game) :
    let selected := setOrd g controller [] [(key, number)]
    (chooseNumber controller key body).run selected = (body number).run selected := by
  apply chooseNumber_resolves
  simp [setOrd, List.lookup]

/-- 107.3p: X and Y use the same choice machinery, with a separate key
for each variable. -/
def chooseXY (controller xKey yKey : Nat) (body : Nat → Nat → EffI) : EffI :=
  chooseNumber controller xKey (fun x => chooseNumber controller yKey (body x))

theorem chooseXY_input (controller xKey yKey x y : Nat) (body : Nat → Nat → EffI)
    (g : Game) (h : xKey ≠ yKey) :
    let selected := setOrd g controller [] [(xKey, x), (yKey, y)]
    (chooseXY controller xKey yKey body).run selected = (body x y).run selected := by
  have distinct : (yKey == xKey) = false := by simpa using Ne.symm h
  simp [chooseXY, chooseNumber, EffI.run, setOrd, List.lookup, distinct]

/-- A gained ability uses its own definition of X, or zero if it has
no definition. The receiving object's other X values are irrelevant. -/
def gainedX (value : Game → Option Nat) (body : Nat → EffI) : EffI :=
  .look (fun g => (value g).getD 0) body

theorem gainedX_undefined (value : Game → Option Nat) (body : Nat → EffI) (g : Game)
    (h : value g = none) : (gainedX value body).run g = (body 0).run g := by
  simp [gainedX, EffI.run, h]

/-- Build a delayed trigger effect with the casting record of its creator.
Card data supplies the creator's spell ID when it builds the trigger. -/
def inheritedCastX (creator : Nat) (body : Nat → EffI) : EffI :=
  .look (fun g => (Dig.recordedCastX g creator).getD 0) body

theorem inheritedCastX_resolves (creator x : Nat) (body : Nat → EffI) (g : Game)
    (h : Dig.recordedCastX g creator = some x) :
    (inheritedCastX creator body).run g = (body x).run g := by
  simp [inheritedCastX, EffI.run, h]

end CR.XVal
