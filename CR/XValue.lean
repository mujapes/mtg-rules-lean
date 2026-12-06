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
end CR.XVal
