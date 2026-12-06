/-!
# GAP 154 (702.26f): a "for as long as" duration watching a permanent ENDS when it phases out
(it is treated as nonexistent) and does not restart when it phases in.
# GAP 155 (702.26i): a directly phased-out attachment phases in attached to its old host if the
host is still there (and legal), else it phases in unattached (then SBA).
# GAP 156 (702.26n): a player who left: their phased-out permanents never phase in — they leave
the game with the player (800.4a); no counterfactual turn needed.
# GAP 157 (702.29b, 113.6): abilities exist in every zone; "functions in" is a mask, existence is not.
# GAP 158 (702.29c-d): one physical discard is ONE event with tags; "cycles or discards" triggers once.
-/
namespace CR.PhaseCycle

/-- 154: a duration is live only while every step so far saw the object (phased-in) -/
def durLive (l : List Bool) : Bool := l.all id
theorem dur_no_restart (seen more : List Bool) : durLive (seen ++ [false] ++ more) = false := by
  simp [durLive]

/-- 155: phase-in host for a direct attachment -/
def rehost (oldHost : Nat) (present : Nat → Bool) : Option Nat :=
  if present oldHost then some oldHost else none
theorem rehost_back (h : Nat) (p : Nat → Bool) (hp : p h = true) : rehost h p = some h := by simp [rehost, hp]
theorem rehost_gone (h : Nat) (p : Nat → Bool) (hp : p h = false) : rehost h p = none := by simp [rehost, hp]

/-- 156: objects owned by a departed player are removed regardless of phased status -/
def leaveGame (owner : Nat → Nat) (pl : Nat) (objs : List Nat) : List Nat := objs.filter (owner · != pl)
theorem left_none (owner : Nat → Nat) (pl : Nat) (objs) : ∀ o ∈ leaveGame owner pl objs, owner o ≠ pl := by
  intro o h; simp [leaveGame] at h; exact h.2

/-- 157: an ability = existence (always) + function zones (mask) -/
structure Ab where
  activated : Bool
  zones : List Nat           -- zones where it functions
def hasActivated (abs : List Ab) : Bool := abs.any (·.activated)    -- zone-independent query
def canUse (a : Ab) (z : Nat) : Bool := a.zones.contains z

/-- 158: event with tag set; a trigger on a tag set fires once per event -/
structure Ev where tags : List String
def fires (want : List String) (e : Ev) : Nat := if want.any (e.tags.contains ·) then 1 else 0
theorem once_per_event (e : Ev) (w : List String) : fires w e ≤ 1 := by
  unfold fires; split <;> omega
example : fires ["cycle", "discard"] ⟨["cycle", "discard"]⟩ = 1 := rfl

end CR.PhaseCycle
