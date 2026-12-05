/-! Recompute before trigger check (702.131d, 702.195c; HOLES #220/#228).
The rules say "continuous effects are reapplied before trigger check" only for city's
blessing and enduring story; monarch, initiative, speed, day/night lack the sentence.
Model: a designation change flips a flag; a static effect grants an ability iff the flag
is set; a trigger fires iff the (current) ability is present when the event is checked.
Proved: checking with stale characteristics vs recomputed ones gives different
trigger results, so the omission changes play; perfected rule = always recompute
before trigger matching (one general sentence in 603), which agrees with the two
existing patches. -/

structure St where
  flag : Bool          -- e.g. has city's blessing / is monarch
  hasAb : Bool         -- cached characteristic

def recompute (s : St) : St := { s with hasAb := s.flag }

def gain (s : St) : St := { s with flag := true }      -- designation event

def fires (s : St) : Bool := s.hasAb

/-- stale check (no recompute) vs perfected (recompute first) -/
def stale (s : St) : Bool := fires (gain s)
def perfected (s : St) : Bool := fires (recompute (gain s))

theorem differ : stale ⟨false, false⟩ ≠ perfected ⟨false, false⟩ := by decide

/-- perfected always matches the patched rules (702.131d): trigger sees new flag -/
theorem perfected_sees_flag (s : St) : perfected s = true := rfl
