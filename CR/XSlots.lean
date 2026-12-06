/-!
# GAP 21 (107.3i vs 107.3j/k/m): one object can hold several X values at once
107.3i: all X on an object share one value. 107.3m: an ETB/replacement ability of a permanent uses
the X its spell was cast with, while X in the permanent's other text is 0.
General rule: X is looked up per (ability slot); 107.3i is the case of one shared slot.
-/
namespace CR.XSlots

inductive Slot | spellCast | permanentText | ability (n : Nat)
  deriving DecidableEq

abbrev XMap := Slot → Nat

/-- the permanent made from a spell cast with X = x (107.3m) -/
def fromSpell (x : Nat) : XMap
  | .spellCast => x
  | _ => 0

/-- the ETB ability reads the spellCast slot -/
def etbX (m : XMap) : Nat := m .spellCast
def textX (m : XMap) : Nat := m .permanentText

theorem two_values (x : Nat) (h : x ≠ 0) : etbX (fromSpell x) ≠ textX (fromSpell x) := by
  simp [etbX, textX, fromSpell, h]

end CR.XSlots
