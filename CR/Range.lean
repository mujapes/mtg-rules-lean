/-!
# 801 limited range of influence

* 801.2  distance in seats around the table among players still in the game (`ring` = seating
         order of remaining players, recomputed as each turn begins, 801.2c)
* 801.2b a player is always within their own range
* 801.2a range 1 = you and your two neighbours; a big enough range = everyone (= no option)
* 801.3-801.13 targets, attacks, activations, triggers, auras ... are gated by `inRange`
-/
namespace CR

def seat (ring : List Nat) (p : Nat) : Nat := ring.idxOf p

def dist (ring : List Nat) (a b : Nat) : Nat :=
  let d := if seat ring a ≤ seat ring b then seat ring b - seat ring a else seat ring a - seat ring b
  min d (ring.length - d)

def inRange (ring : List Nat) (r : Nat) (a b : Nat) : Bool := decide (dist ring a b ≤ r)

/-- 801.2b -/
theorem self_in_range (ring : List Nat) (r a : Nat) : inRange ring r a a = true := by
  simp [inRange, dist]

/-- range of influence is symmetric in distance (different players may still have different r) -/
theorem dist_symm (ring : List Nat) (a b : Nat) : dist ring a b = dist ring b a := by
  unfold dist
  by_cases h : seat ring a ≤ seat ring b <;> by_cases h' : seat ring b ≤ seat ring a <;> simp [h, h'] <;> omega

/-- a range at least half the table reaches every player: the option changes nothing -/
theorem big_range_all (ring : List Nat) (r a b : Nat) (h : ring.length ≤ 2 * r) (ha : a ∈ ring) (hb : b ∈ ring) :
    inRange ring r a b = true := by
  have h1 : seat ring a < ring.length := List.idxOf_lt_length_of_mem ha
  have h2 : seat ring b < ring.length := List.idxOf_lt_length_of_mem hb
  simp only [seat] at h1 h2; unfold inRange dist seat; apply decide_eq_true; simp only [Nat.min_def]
  generalize ring.idxOf a = x at *; generalize ring.idxOf b = y at *; generalize ring.length = n at *
  by_cases hxy : x ≤ y <;> simp only [hxy, ite_true, ite_false] <;> split <;> omega

/-- 801.2a: neighbours in the seating order are within range 1 -/
theorem neighbour_in_range (ring : List Nat) (a b : Nat) (h : seat ring b = seat ring a + 1) :
    inRange ring 1 a b = true := by
  simp only [inRange, dist, decide_eq_true_eq, h]; split <;> omega

end CR
