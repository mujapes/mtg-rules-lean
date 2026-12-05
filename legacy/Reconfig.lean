/-! Reconfigure (702.151b, HOLES #223): an attached reconfigure Equipment "stops being a
creature" — no layer or timestamp stated. With a type-adding effect such as
"each noncreature artifact is an artifact creature" (layer 4), the result depends on
which applies last.
Proved: (1) the two orders give different answers (so the rule must fix the order);
(2) perfected rule: it is a layer-4 effect with timestamp = attach time; then the
result is decided by timestamps alone. -/

/-- layer-4 effects on the "is creature" bit -/
def removeCreature : Bool → Bool := fun _ => false
def addCreature : Bool → Bool := fun _ => true

def applyAll : List (Bool → Bool) → Bool → Bool
  | [], b => b
  | f :: fs, b => applyAll fs (f b)

theorem order_matters :
    applyAll [removeCreature, addCreature] true ≠ applyAll [addCreature, removeCreature] true := by
  decide

/-- perfected: effects sorted by timestamp; reconfigure's timestamp = attach time `ta`,
type-adder timestamp `tm`. Last-applied wins. -/
def resultP (ta tm : Nat) : Bool := if ta < tm then true else false

theorem attach_after_wins (ta tm : Nat) (h : tm < ta) : resultP ta tm = false := by
  simp [resultP]; omega

theorem adder_after_wins (ta tm : Nat) (h : ta < tm) : resultP ta tm = true := by
  simp [resultP, h]
