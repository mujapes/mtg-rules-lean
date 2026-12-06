/-!
# GAP 22 (110.2b): "controller by default" used beyond 800.4c without a definition
General rule: every permanent stores defaultController (set when it enters: 110.2 = the player
who put it there, else its owner). Control effects are layer-2 overrides on top of it; with no
active override, controller = defaultController. 800.4c (leaving player) removes the overrides.
-/
namespace CR.DefaultController

structure Perm where
  defaultCtl : Nat
  overrides  : List Nat    -- layer-2 control effects, in timestamp order

def controller (p : Perm) : Nat := p.overrides.getLast?.getD p.defaultCtl

/-- 800.4c: the controlling player leaves -> its control effects end -> back to default -/
def dropOverridesOf (p : Perm) (pl : Nat) : Perm := { p with overrides := p.overrides.filter (· != pl) }

theorem no_override (d : Nat) : controller ⟨d, []⟩ = d := rfl

theorem latest_override (d : Nat) (os : List Nat) (c : Nat) : controller ⟨d, os ++ [c]⟩ = c := by
  simp [controller]

theorem leave_returns (d pl : Nat) : controller (dropOverridesOf ⟨d, [pl]⟩ pl) = d := by
  simp [controller, dropOverridesOf]

end CR.DefaultController
