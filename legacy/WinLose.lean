/-! Win vs lose at the same moment (HOLES #17). 104.2a: a player still in the game
wins when all opponents have left, overriding effects that preclude winning.
104.3f: a player who would win and lose simultaneously loses.
Case: your loss condition and your last opponent's departure happen together.
Proved: reading 104.2a as "wins" and 104.3f as "loses" assigns both outcomes —
inconsistent; perfected rule (104.3f first: simultaneous loss beats 104.2a) gives
one outcome and agrees with 104.2a when you are not losing. -/

inductive Res where | win | lose | cont
deriving DecidableEq

def r2a (oppsLeft : Bool) : Option Res := if oppsLeft then some .win else none
def r3f (wouldWin wouldLose : Bool) : Option Res :=
  if wouldWin && wouldLose then some .lose else none

theorem clash : r2a true ≠ r3f true true := by decide

def resP (oppsLeft losing : Bool) : Res :=
  if losing then .lose else if oppsLeft then .win else .cont

theorem agrees_2a (o : Bool) (h : o = true) : resP o false = .win := by simp [resP, h]
theorem agrees_3f : resP true true = .lose := rfl
