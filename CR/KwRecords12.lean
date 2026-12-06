/-!
# GAP 217 (702.112c, 603.4): renown ×2: both trigger, first resolves and sets renowned, the second's
intervening-if ("if it isn't renowned") fails -> does nothing.
# GAP 218 (702.116a): myriad: one token per opponent OTHER than the defending player, each
attacking that opponent (or a planeswalker they control); no declaration.
# GAP 219 (702.117a): surge: you or a teammate cast another spell this turn (per-player cast log).
-/
namespace CR.KwRecords12

-- 217: state = (renowned, counters); a renown instance resolves only if not renowned
def renownRes (n : Nat) (s : Bool × Nat) : Bool × Nat := if s.1 then s else (true, s.2 + n)
theorem renown_twice (n m c : Nat) : renownRes m (renownRes n (false, c)) = (true, c + n) := by
  simp [renownRes]

-- 218
def myriadTargets (opps : List Nat) (defending : Nat) : List Nat := opps.filter (· != defending)
theorem myriad_not_defender (o : List Nat) (d : Nat) : d ∉ myriadTargets o d := by simp [myriadTargets]
-- 219
def surgeOK (castLog : List Nat) (team : List Nat) : Bool := castLog.any (team.contains ·)
theorem surge_teammate (log team : List Nat) (t : Nat) (ht : t ∈ team) : surgeOK (t :: log) team = true := by
  simp [surgeOK, ht]

end CR.KwRecords12
