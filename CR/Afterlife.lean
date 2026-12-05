/-!
# 702.135 afterlife / 702.97 scavenge
* afterlife N: when it dies, create N 1/1 white-and-black flying Spirit tokens (each instance separately)
* scavenge: exile this card from your graveyard (cost, sorcery speed): put +1/+1 counters equal to
  this card's power (as in the graveyard) on target creature
-/
namespace CR.AL

def afterlife (instances : List Nat) : Nat := instances.sum
theorem afterlife_split (a b : List Nat) : afterlife (a ++ b) = afterlife a + afterlife b := by simp [afterlife, List.sum_append]

/-- scavenge counters = card's power in the graveyard; negative power gives none -/
def scavenge (power : Int) : Nat := power.toNat
theorem scavenge_neg (p : Int) (h : p ≤ 0) : scavenge p = 0 := by simp [scavenge]; omega
theorem scavenge_pos (n : Nat) : scavenge n = n := by simp [scavenge]
end CR.AL
