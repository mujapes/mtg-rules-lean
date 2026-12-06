/-!
# GAP 221 (702.124e): "your commander" with two commanders
Actions: choose one at application. Conditions ("if you control your commander"): ANY — true iff the
condition holds for at least one of your commanders. OWN CALL (Commander rulings not found locally).
With one commander both readings coincide, so single-commander games are unaffected.
-/
namespace CR.YourCmd

def cond (cmds : List Nat) (p : Nat → Bool) : Bool := cmds.any p

theorem single_same (c : Nat) (p : Nat → Bool) : cond [c] p = p c := by simp [cond]

theorem either_enough (a b : Nat) (p : Nat → Bool) (h : p a = true) : cond [a, b] p = true := by simp [cond, h]

theorem neither_false (a b : Nat) (p : Nat → Bool) (ha : p a = false) (hb : p b = false) : cond [a, b] p = false := by
  simp [cond, ha, hb]
end CR.YourCmd
