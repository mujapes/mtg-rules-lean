/-!
# 107.14 {E} energy and 107.17a ticket costs: paying by removing counters from yourself

"To pay {E}, a player removes one energy counter from themselves" (107.14); "a ticket symbol with
a number inside it represents a ticket cost. To pay that cost, a player removes that many ticket
counters from themselves" (107.17a). One rule for both: a cost of n counters of a kind is paid by
removing n of them, and only if the player has n (118.3). Standalone on a player's counts by kind
(`Bag`, kind -> count); the real `Game` has no player counters other than poison yet (SB.Pl: GAPS).
-/
namespace CR.PlayerCtrPay

/-- a player's counters: how many of each kind -/
abbrev Bag := Nat → Nat

/-- remove n counters of kind k, if there are n (118.3: a cost can't be paid in part) -/
def payC (b : Bag) (k n : Nat) : Option Bag :=
  if n ≤ b k then some (fun j => if j = k then b k - n else b j) else none

/-- 118.3: you can't pay more than you have -/
theorem too_few (b : Bag) (k n : Nat) (h : b k < n) : payC b k n = none := by
  simp [payC]; omega

/-- 107.14/107.17a: paying removes exactly n of that kind -/
theorem removes (b : Bag) (k n : Nat) (h : n ≤ b k) (b' : Bag) (e : payC b k n = some b') : b' k = b k - n := by
  simp [payC, h] at e; subst e; simp

/-- other kinds are untouched (energy pays no ticket cost and the other way round) -/
theorem other_kinds (b : Bag) (k n j : Nat) (hj : j ≠ k) (b' : Bag) (e : payC b k n = some b') : b' j = b j := by
  unfold payC at e; split at e
  · simp at e; subst e; simp [hj]
  · cases e

/-- a cost of no counters is always paid and changes nothing -/
theorem zero_free (b : Bag) (k : Nat) : payC b k 0 = some b := by
  simp [payC]; funext j; split <;> simp_all

/-- paying m then n of one kind = paying m + n at once -/
theorem twice (b : Bag) (k m n : Nat) :
    (payC b k m).bind (fun b' => payC b' k n) = payC b k (m + n) := by
  unfold payC
  by_cases h1 : m ≤ b k <;> by_cases h2 : m + n ≤ b k <;> simp [h1, h2]
  · refine ⟨by omega, ?_⟩; funext j; by_cases hj : j = k <;> simp [hj]; omega
  · omega
  · omega

end CR.PlayerCtrPay
