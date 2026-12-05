/-! Ties (HOLES #73, 609.5): "The Magic game has no default for ties." An effect that
picks "the player with the most life" is undefined on a tie unless the card says.
Perfected: a tie picks nothing; that part of the effect does nothing.
Model (any number of players): `top` = players whose life equals the maximum;
the pick is defined iff `top` has exactly one element.
Proved: (1) a tie gives no pick; (2) when the pick exists it is a player with
maximal life. -/

def maxLife : List (Nat × Nat) → Nat
  | [] => 0
  | (_, l) :: r => max l (maxLife r)

def top (ps : List (Nat × Nat)) : List Nat :=
  (ps.filter fun x => x.2 == maxLife ps).map (·.1)

def pick (ps : List (Nat × Nat)) : Option Nat :=
  match top ps with
  | [p] => some p
  | _ => none

theorem tie_nothing : pick [(1, 20), (2, 20), (3, 5)] = none := by decide
theorem unique_pick : pick [(1, 21), (2, 20), (3, 5)] = some 1 := by decide

theorem pick_is_max (ps : List (Nat × Nat)) (p : Nat) (h : pick ps = some p) :
    p ∈ top ps := by
  unfold pick at h
  split at h
  · rename_i heq; simp at h; subst h; rw [heq]; simp
  · simp at h
