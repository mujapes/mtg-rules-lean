/-!
# 719 prototype cards
* 719.3a,b cast prototyped: the spell AND the permanent it becomes use only the alternative
  P/T and mana cost (and the colors of that cost)
* 719.3c copies of a prototyped spell are prototyped too: the flag is a copiable value (CopyVal, not yet wired)
* 719.4 in every other zone, and when not cast prototyped, normal characteristics
-/
namespace CR.Proto

structure Face where
  pt : Int × Int
  cost : Nat
  colors : List Nat

inductive Z where | hand | stack | bf | gy | exile
deriving DecidableEq

def view (normal proto : Face) (prototyped : Bool) (z : Z) : Face :=
  if prototyped && (z == .stack || z == .bf) then proto else normal

theorem proto_stack_bf (n p : Face) : view n p true .stack = p ∧ view n p true .bf = p := by simp [view]

/-- leaving stack/battlefield: back to normal (a new object, 400.7, not prototyped) -/
theorem proto_gy (n p : Face) : view n p true .gy = n := by simp [view]

theorem normal_cast (n p : Face) (z : Z) : view n p false z = n := by simp [view]

end CR.Proto
