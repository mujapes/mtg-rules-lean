/-! Entering attached to an illegal object (HOLES #45). 301.5e: Equipment that would enter
attached to something it can't equip enters unattached. 303.4i: an Aura that can't
legally be attached stays in its current zone (graveyard if it was on the stack).
Proved: for the same situation (attachment kind, illegal host) the two rules give
different zones; the outcome depends on the subtype, not on the situation.
Perfected (one rule): an attachment that can't attach enters unattached; an
unattached Aura then goes to the graveyard by SBA 704.5m — for Auras this differs
from 303.4i only in that it briefly enters (enter triggers fire). The proof records
the difference precisely. -/

inductive Zone where | battlefield | stays | graveyard
deriving DecidableEq

inductive Kind where | equipment | aura
deriving DecidableEq

def written (k : Kind) (fromStack : Bool) : Zone :=
  match k with
  | .equipment => .battlefield
  | .aura => if fromStack then .graveyard else .stays

/-- perfected: enters unattached; does it ever enter? -/
def entersP (_k : Kind) : Bool := true

theorem asymmetric : written .equipment false ≠ written .aura false := by decide

/-- the perfected rule makes Auras enter (observable: enter triggers), unlike 303.4i -/
theorem perfected_differs_for_aura : entersP .aura = true ∧ written .aura false ≠ .battlefield := by
  decide
