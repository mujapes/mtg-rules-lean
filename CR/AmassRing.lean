/-!
# GAP 124 (701.47c): "the amassed Army" = the Army chosen during amass, even if no counters
were put on it -> amass stores the chosen object id.
# GAP 126 (701.54c): the Ring's abilities depend on how many times that player has been tempted
this game -> per-player cumulative tempt count; ability k is active iff count ≥ k.
-/
namespace CR.AmassRing

def amass (chosenArmy : Nat) (_n : Nat) : Nat := chosenArmy   -- returns the bound "amassed Army"

theorem amass_zero_still_binds (a : Nat) : amass a 0 = a := rfl

def ringActive (tempts : Nat) (k : Nat) : Bool := decide (k ≤ tempts)

theorem first_ring : ringActive 1 1 = true := rfl
theorem fourth_needs_four : ringActive 3 4 = false := rfl
theorem cumulative (t k : Nat) (h : k ≤ t) : ringActive (t + 1) k = true := by
  simp [ringActive]; omega

end CR.AmassRing
