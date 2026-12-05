/-! State-trigger granularity (HOLES #65). 603.8: a state trigger fires "as soon as the game
state matches". The size of a "moment" is undefined: inside "discard your hand, then
draw that many", the hand is empty between the two parts.
Model: hand size trace; trigger "when you have no cards in hand".
Proved: checking after every atomic event fires; checking only after whole
instructions does not. Perfected: check after every atomic event (matches the
rulings' example). -/

def anyZero : List Nat → Bool
  | [] => false
  | x :: xs => x == 0 || anyZero xs

/-- hand sizes after each atomic event: start 3, discard -> 0, draw 3 -> 3 -/
def trace : List Nat := [3, 0, 3]

def atomic : Bool := anyZero trace
def perInstruction : Bool := anyZero [trace.head!, trace.getLast!]

theorem differ : atomic = true ∧ perInstruction = false := by decide
