/-!
# GAP 73 (609.5): no default for ties -> an unresolved "the player with the most X" picks nobody;
that part of the effect does nothing (like an impossible instruction, 609.3).
# GAP 75 (611.2e): "is/has" applies AS it enters (triggers see it); "becomes/gains" applies after.
Engine: a compile-time flag per effect; the ETB event sees the characteristic iff asEnters.
# GAP 74 (609.2): "clearly other zones" -> per-card zone mask, as FunctionZones.lean (gap 26).
-/
namespace CR.TieVerb

def uniqueMax (xs : List (Nat × Nat)) : Option Nat :=   -- (player, value)
  match xs.foldl (fun m p => max m p.2) 0, xs with
  | _, [] => none
  | m, _ => match xs.filter (·.2 == m) with
    | [p] => some p.1
    | _ => none

theorem tie_nobody : uniqueMax [(1, 5), (2, 5)] = none := rfl
theorem clear_winner : uniqueMax [(1, 5), (2, 3)] = some 1 := rfl

inductive Verb | isHas | becomesGains

def seenByEtb : Verb → Bool
  | .isHas => true
  | .becomesGains => false

theorem is_seen : seenByEtb .isHas = true := rfl
theorem becomes_not_seen : seenByEtb .becomesGains = false := rfl

end CR.TieVerb
