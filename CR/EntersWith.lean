/-!
# "enters with counters" keywords as ONE replacement rule (614.1c): count is read as it enters
* 702.44 sunburst: one +1/+1 (creature) or charge counter per COLOR of mana spent to cast it
* 702.38 amplify N: N per creature card revealed from hand sharing a type
* 702.82 devour N: N per creature sacrificed as it enters
* 702.54 bloodthirst N: N if an opponent was dealt damage this turn
* 702.123 fabricate N: (trigger) N counters OR N 1/1 Servos — choice
* 702.136 riot: +1/+1 counter OR haste — choice
Not cast (e.g. put onto battlefield) => sunburst reads 0 colors (702.44c).
-/
namespace CR.EW

def sunburst (spent : List Nat) : Nat := ((List.range 5).filter (spent.contains ·)).length
def perUnit (n k : Nat) : Nat := n * k
def bloodthirst (n : Nat) (oppDamaged : Bool) : Nat := if oppDamaged then n else 0

theorem sunburst_not_cast : sunburst [] = 0 := rfl
theorem sunburst_le_five (cs : List Nat) : sunburst cs ≤ 5 := by
  have := List.length_filter_le (cs.contains ·) (List.range 5); simpa [sunburst] using this
theorem sunburst_one_color (c : Nat) (k : Nat) (h : c < 5) : sunburst (List.replicate (k+1) c) = 1 := by
  simp [sunburst, List.contains_replicate]; revert h; decide +revert
theorem devour_zero (n : Nat) : perUnit n 0 = 0 := by simp [perUnit]
theorem bloodthirst_none (n : Nat) : bloodthirst n false = 0 := rfl
end CR.EW
