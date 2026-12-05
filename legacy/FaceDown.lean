/-! Face-down copy reveal (708.12 vs 708.10, HOLES #234). Revealing a face-down
permanent uses its characteristics "ignoring any continuous effects"; a face-down
permanent that became a copy has a layer-1 copy effect (a continuous effect).
Two readings: ignore ALL continuous effects (reveal printed card) or ignore all but
copy effects (reveal copied card).
Proved: the readings disagree whenever a copy effect is present, and agree
otherwise; perfected rule = ignore all (printed card), stated explicitly. -/

structure FD where
  printed : Nat            -- printed card id
  copyOf  : Option Nat     -- layer-1 copy effect, if any

def revealAll (p : FD) : Nat := p.printed
def revealKeepCopy (p : FD) : Nat := p.copyOf.getD p.printed

theorem disagree (p : FD) (c : Nat) (h : p.copyOf = some c) (hne : c ≠ p.printed) :
    revealAll p ≠ revealKeepCopy p := by
  simp [revealAll, revealKeepCopy, h]; exact fun e => hne e.symm

theorem agree (p : FD) (h : p.copyOf = none) : revealAll p = revealKeepCopy p := by
  simp [revealAll, revealKeepCopy, h]
