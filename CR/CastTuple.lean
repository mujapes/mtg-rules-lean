/-!
# GAP 62 (601.2 "in order" vs 601.2b/601.4/601.5): casting choices look ahead
Engine: the caster picks the WHOLE tuple (modes, X, targets, costs, payment plan) at once,
then each 601.2 step validates its part in order using the full tuple. Look-ahead rules
(601.4 modes consider later costs, 601.5 targets consider later payment) are then automatic.
# GAP 63 (602.5a vs 302.6): one sickness test = 302.6 (continuous control) OR haste.
# GAP 61: empty heading, n/a.
-/
namespace CR.CastTuple

structure Tuple where
  mode : Nat
  x : Nat
  cost : Nat

/-- validators for each step, in 601.2 order; each sees the whole tuple -/
def castOK (steps : List (Tuple → Bool)) (t : Tuple) : Bool := steps.all (· t)

/-- 601.4 example: mode 1 legal only if the later-chosen cost covers it -/
def modeStep : Tuple → Bool := fun t => t.mode != 1 || t.cost ≥ 3
def costStep : Tuple → Bool := fun t => t.cost ≤ 5

theorem lookahead_ok : castOK [modeStep, costStep] ⟨1, 0, 4⟩ = true := rfl
theorem lookahead_bad : castOK [modeStep, costStep] ⟨1, 0, 2⟩ = false := rfl

def canTap (continuous haste : Bool) : Bool := continuous || haste

theorem haste_ok : canTap false true = true := rfl

end CR.CastTuple
