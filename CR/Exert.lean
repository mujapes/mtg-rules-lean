/-!
# 701.43 exert: a "doesn't untap during your next untap step" flag
* 701.43a/b exerting sets the flag; exerting again before that untap step changes nothing
  (all such effects expire at the same untap step)
* 701.43c only battlefield objects can be exerted
* the controller's next untap step: exerted permanents stay as they are, and the flag clears
-/
namespace CR.Exert

structure P where
  onBf : Bool
  tapped : Bool
  exerted : Bool := false

def exert (p : P) : P := if p.onBf then { p with exerted := true } else p

/-- the controller's untap step (502.3) with 701.43 -/
def untap (p : P) : P := if p.exerted then { p with exerted := false } else { p with tapped := false }

theorem exert_twice (p : P) : exert (exert p) = exert p := by unfold exert; split <;> simp_all

theorem exert_offbf (p : P) (h : p.onBf = false) : exert p = p := by simp [exert, h]

theorem exerted_stays_tapped (p : P) (h : p.onBf = true) : (untap (exert p)).tapped = p.tapped := by
  simp [exert, untap, h]

/-- the effect lasts one untap step only -/
theorem untaps_after (p : P) (h : p.onBf = true) : (untap (untap (exert p))).tapped = false := by
  simp [exert, untap, h]

/-- exerting twice expires at the same untap step as once (701.43b) -/
theorem twice_same_expiry (p : P) : untap (exert (exert p)) = untap (exert p) := by rw [exert_twice]
end CR.Exert
