import CR.TimeTravel
/-!
# 702.62 suspend
* suspend N: exile with N time counters (special action, no stack)
* upkeep trigger: remove one time counter (if suspended)
* last counter removed => trigger: cast it without paying (if creature: gains haste)
Any removal of the LAST counter triggers the cast, including time travel (701.56) and other
effects. Fires = counter went from 1 to 0.
-/
namespace CR.Susp2

def upkeep (n : Nat) : Nat := n - 1
def fires (before after : Nat) : Bool := before ≥ 1 && after = 0

/-- counters after k upkeeps -/
def after : Nat → Nat → Nat
  | 0, n => n
  | k+1, n => upkeep (after k n)

theorem after_eq (k n : Nat) : after k n = n - k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [after, ih, upkeep]; omega

/-- suspend N (N ≥ 1) fires on exactly the N-th upkeep -/
theorem fires_nth (n : Nat) (h : 1 ≤ n) : fires (after (n-1) n) (after n n) = true := by
  simp [fires, after_eq]; omega

theorem not_before (n k : Nat) (hk : k + 1 < n) : fires (after k n) (after (k+1) n) = false := by
  simp [fires, after_eq]; omega

/-- time travel removing the last counter also fires -/
theorem travel_fires (tc : Nat → Nat) (ch : Nat → Int) (x : Nat) (h1 : tc x = 1) (hc : ch x = -1) :
    fires (tc x) (CR.TT.travel tc ch x) = true := by
  simp [fires, h1, CR.TT.to_zero tc ch x h1 hc]
end CR.Susp2
