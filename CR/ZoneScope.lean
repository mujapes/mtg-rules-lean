/-!
# GAP 225 (109.2 vs 702.16a, 702.167b): zone scope of a type word is a per-clause field
109.2: a bare type word ("creature", "artifact") means a permanent on the battlefield.
Exceptions (protection 702.16a, craft materials 702.167b) widen it, with no list.
General rule: each clause carries its own zone set; default = {battlefield}.
-/
namespace CR.ZoneScope

inductive Zone | battlefield | graveyard | hand | library | exile | stack
  deriving DecidableEq

/-- a clause's type-word scope: the default (109.2) or a set of zones given by an exception -/
structure Scope where
  zones : List Zone

def default : Scope := ⟨[.battlefield]⟩
/-- 702.167b craft "with <type>": permanent you control OR card in your graveyard -/
def craft : Scope := ⟨[.battlefield, .graveyard]⟩

def inScope (s : Scope) (z : Zone) : Bool := s.zones.contains z

/-- 109.2: the default never matches a graveyard card -/
theorem default_no_gy : inScope default .graveyard = false := rfl

/-- every exception seen so far only widens the default (never loses the battlefield) -/
theorem craft_widens (z : Zone) : inScope default z = true → inScope craft z = true := by
  cases z <;> simp [inScope, default, craft]

theorem craft_gy : inScope craft .graveyard = true := rfl

end CR.ZoneScope
