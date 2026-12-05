/-! Drawing from a short library (HOLES #16). 104.3c: a player required to draw more
cards than are in their library loses (via SBA). 704.5b: a player who attempted to
draw from an empty library loses.
Model: required draws n, library size L, r of the draws replaced (e.g. dredge).
Proved: the rules disagree when replacements cut the real draws (n=2, L=1, r=1);
they agree when nothing is replaced. Perfected: 704.5b (count real attempts). -/

def lose104 (n L : Nat) : Bool := decide (n > L)
def lose704 (n L r : Nat) : Bool := decide (n - r > L)

theorem differ : lose104 2 1 ≠ lose704 2 1 1 := by decide

theorem agree_no_repl (n L : Nat) : lose104 n L = lose704 n L 0 := by
  simp [lose104, lose704]
