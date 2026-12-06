/-!
# GAP 223 (702.151b): reconfigure's "not a creature" as a layer-4 effect, timestamp = attach time
Interaction with "all artifacts are creatures" (layer 4) is then plain 613.7 timestamp order:
the later one wins. Our rule, consistent with treating every type change as layer 4.
-/
namespace CR.RecLayer

/-- layer-4 effects on "is a creature": (timestamp, makes creature?) applied in timestamp order -/
def latest : Option (Nat × Bool) → List (Nat × Bool) → Option (Nat × Bool)
  | acc, [] => acc
  | none, e :: es => latest (some e) es
  | some a, e :: es => latest (if a.1 ≤ e.1 then some e else some a) es

def isCreature (base : Bool) (effs : List (Nat × Bool)) : Bool :=
  match latest none effs with
  | some e => e.2
  | none => base

/-- attached at t=5, animate-all at t=3: reconfigure later -> not a creature -/
example : isCreature true [(5, false), (3, true)] = false := by decide
/-- animate-all cast later (t=7) -> creature again while attached -/
example : isCreature true [(5, false), (7, true)] = true := by decide
/-- no effects: printed type -/
theorem printed (b : Bool) : isCreature b [] = b := by simp [isCreature, latest]
end CR.RecLayer
