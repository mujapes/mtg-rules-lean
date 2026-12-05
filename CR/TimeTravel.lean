/-!
# 701.56 time travel: for each permanent you control and each suspended card you own in exile
with a time counter, you may put one more time counter on it or remove one.
Choice per object: +1, -1, or 0 (skip). Objects without time counters are untouched.
-/
namespace CR.TT

def travel (tc : Nat → Nat) (ch : Nat → Int) : Nat → Nat :=
  fun x => if tc x = 0 then 0 else if ch x > 0 then tc x + 1 else if ch x < 0 then tc x - 1 else tc x

theorem no_counter_untouched (tc : Nat → Nat) (ch : Nat → Int) (x : Nat) (h : tc x = 0) : travel tc ch x = 0 := by
  simp [travel, h]

/-- changes by at most one -/
theorem at_most_one (tc : Nat → Nat) (ch : Nat → Int) (x : Nat) :
    travel tc ch x ≤ tc x + 1 ∧ tc x ≤ travel tc ch x + 1 := by
  unfold travel; split <;> (try split) <;> (try split) <;> omega

/-- can bring a suspended card with one counter to zero (it then triggers suspend's cast, 702.62) -/
theorem to_zero (tc : Nat → Nat) (ch : Nat → Int) (x : Nat) (h1 : tc x = 1) (hc : ch x = -1) : travel tc ch x = 0 := by
  simp [travel, h1, hc]
end CR.TT
