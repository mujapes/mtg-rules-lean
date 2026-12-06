/-!
# GAP 149 (702.19e-f): trampler attacking a planeswalker/battle that left combat: ALL its damage
may go to that permanent's controller/protector (no attacking-that-player status needed).
# GAP 150 (702.21b, 702.1b): ward X is read when the ward trigger RESOLVES (lazy cost).
# GAP 152 (702.24a): cumulative upkeep N × "sacrifice a creature" = N DISTINCT creatures,
all-or-nothing.
-/
namespace CR.TrampleWardCum

/-- 149: where trample excess goes; `tgtGone` = attacked PW/battle no longer in combat -/
def excessTo (attacked : Nat) (ctrlOf : Nat → Nat) (tgtGone : Bool) : Nat :=
  if tgtGone then ctrlOf attacked else attacked

theorem gone_to_controller (a : Nat) (c : Nat → Nat) : excessTo a c true = c a := rfl

/-- 150: ward cost as a function of the game at resolution, not at trigger -/
def wardCost {G : Type} (x : G → Nat) (gRes : G) : Nat := x gRes

theorem ward_lazy {G : Type} (x : G → Nat) (gTrig gRes : G) (h : x gTrig ≠ x gRes) :
    wardCost x gRes ≠ x gTrig := by simp [wardCost]; exact fun e => h e.symm

/-- 152: paying N sacrifices needs a duplicate-free pick of N creatures you control -/
def canPaySac (n : Nat) (pick yours : List Nat) : Bool :=
  pick.length == n && pick.Nodup && pick.all (yours.contains ·)

theorem no_reuse : canPaySac 2 [5, 5] [5] = false := by decide
theorem distinct_ok : canPaySac 2 [5, 6] [5, 6] = true := by decide

end CR.TrampleWardCum
