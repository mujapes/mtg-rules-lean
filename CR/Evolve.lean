/-!
# 702.100 evolve
"Whenever a creature you control enters, if that creature's power is greater than this
creature's power and/or its toughness is greater than this creature's toughness, put a +1/+1
counter on this creature." Intervening-if (603.4): checked when it triggers AND on resolution;
the entering creature's values are its LKI if it left (702.100c).
-/
namespace CR.Evo

structure PT where
  p : Int
  t : Int

def bigger (new me : PT) : Bool := decide (new.p > me.p) || decide (new.t > me.t)

/-- trigger then resolve: counter only if the condition holds at both times -/
def evolve (newAtTrig meAtTrig newAtRes meAtRes : PT) : Nat :=
  if bigger newAtTrig meAtTrig && bigger newAtRes meAtRes then 1 else 0

theorem same_size_no (x : PT) : bigger x x = false := by simp [bigger]

/-- 603.4: if this creature has grown to at least the new one's size by resolution, no counter
(e.g. a second evolve trigger from the same creature after the first resolved) -/
theorem grown_no (a b c d : PT) (hp : c.p ≤ d.p) (ht : c.t ≤ d.t) : evolve a b c d = 0 := by
  have : bigger c d = false := by simp [bigger]; omega
  simp [evolve, this]

/-- grows by at most one per trigger and never below -/
theorem at_most_one (a b c d : PT) : evolve a b c d ≤ 1 := by unfold evolve; split <;> omega

/-- bigger in power only is enough -/
theorem power_only (n m : PT) (h : n.p > m.p) : bigger n m = true := by simp [bigger, h]
end CR.Evo
