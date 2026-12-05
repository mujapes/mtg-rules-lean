/-!
# 702.88 rebound: if cast from your HAND, on resolution exile it instead of the graveyard and
create a delayed trigger (603.7) "at the beginning of your next upkeep, you may cast it from exile
free". Cast from anywhere else (incl. the rebound cast itself) => normal graveyard.
-/
namespace CR.Reb

inductive From where | hand | exile | gy | other
deriving DecidableEq
inductive Z where | gy | exile
deriving DecidableEq

def resolveTo (castFrom : From) : Z := if castFrom == .hand then .exile else .gy

theorem hand_exiles : resolveTo .hand = .exile := rfl
/-- the free rebound cast comes from exile: it goes to the graveyard, so rebound happens once -/
theorem rebound_once : resolveTo .exile = .gy := rfl
theorem not_from_hand (f : From) (h : f ≠ .hand) : resolveTo f = .gy := by
  simp [resolveTo, h]
end CR.Reb
