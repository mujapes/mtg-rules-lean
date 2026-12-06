/-!
# GAP 227 (702.179a/b/f): speed is absent OR 0..4 — "no speed" is not speed 0
702.179a: a player with no speed gets speed 1 (SBA-like inherent trigger condition).
Effects reading "your speed" see 0 for no speed, but the SBA must tell them apart.
General rule: Option Nat; `read` maps none -> 0 only for effects.
-/
namespace CR.SpeedNull

abbrev Speed := Option Nat

/-- value seen by effects ("your speed") -/
def read (s : Speed) : Nat := s.getD 0

/-- 702.179a condition: player HAS NO speed (not: speed is 0) -/
def needsStart (s : Speed) : Bool := s.isNone

/-- 702.179f: speed never exceeds 4 -/
def raise (s : Speed) : Speed := some (min 4 (read s + 1))

theorem read_conflates : read none = read (some 0) := rfl
theorem sba_separates : needsStart none ≠ needsStart (some 0) := by decide
theorem raise_le4 (s : Speed) : read (raise s) ≤ 4 := by simp only [raise, read, Option.getD]; exact Nat.min_le_left _ _
theorem raise_starts (s : Speed) : needsStart (raise s) = false := rfl

end CR.SpeedNull
