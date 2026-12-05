/-! Same-zone moves (HOLES #49). 400.8/406.7: exile->exile and command->command make a new
object without a zone change. Graveyard->graveyard, library->library,
battlefield->battlefield are not covered.
Model: result of "move o from z to z" = new object? The written rules define it only
for exile and command (partial). Perfected: one rule for all zones — a same-zone move
makes a new object (as exile/command already do) except on the battlefield, where it
is a no-op (a permanent "returned to the battlefield" while already there stays the same).
Proved: the perfected rule is total and agrees with the written rules where defined. -/

inductive Z where | library | hand | battlefield | graveyard | stack | exile | command
deriving DecidableEq

def writtenNew : Z → Option Bool
  | .exile => some true
  | .command => some true
  | _ => none

/-- DECIDED 12-05: no-op everywhere except exile/command (new object) -/
def newP : Z → Bool
  | .exile => true
  | .command => true
  | _ => false

theorem refines (z : Z) (b : Bool) (h : writtenNew z = some b) : newP z = b := by
  cases z <;> simp [writtenNew] at h <;> simp [newP, h]

theorem total_gap : writtenNew .graveyard = none ∧ writtenNew .library = none := ⟨rfl, rfl⟩
