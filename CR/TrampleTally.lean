/-!
# GAP 148 (702.19b, 510.1c-d): the trample lethal check for a blocker counts damage already
ASSIGNED to it this step by other creatures (earlier in the APNAP/assignment order), and
ignores prevention/replacement. Attackers assign sequentially; a running tally per blocker
lowers what later attackers must assign before trampling over.
-/
namespace CR.TrampleTally

/-- need = toughness - marked damage - damage already assigned this step (floored at 0) -/
def need (left assigned : Nat) : Nat := left - assigned

/-- one attacker's assignment: per-blocker amounts (same order as `lefts`), rest to player -/
def legalT (power : Nat) (lefts tally : List Nat) (toB : List Nat) (toP : Nat) : Bool :=
  toB.length == lefts.length && toB.foldr (· + ·) 0 + toP == power &&
  (toP == 0 || ((toB.zip (lefts.zip tally)).all fun (n, l, t) => n ≥ need l t))

def bump (tally toB : List Nat) : List Nat := (tally.zip toB).map fun (a, b) => a + b

/-- general: a larger tally never makes a legal trample assignment illegal -/
theorem need_anti (l t t' : Nat) (h : t ≤ t') : need l t' ≤ need l t := by
  simp [need]; omega

/-- general: once the tally covers a blocker's toughness, nothing more is needed for it -/
theorem covered_free (l t : Nat) (h : l ≤ t) : need l t = 0 := by simp [need]; omega

/-- second attacker tramples fully over a blocker the first one already killed -/
example : legalT 3 [2] [2] [0] 3 = true := rfl
example : legalT 3 [2] [0] [0] 3 = false := rfl   -- without the tally it must assign 2 first

end CR.TrampleTally
