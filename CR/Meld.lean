/-!
# 701.42 meld / 713 meld cards
* 701.42b only the two cards of one meld pair (no tokens, no non-meld cards) can be melded
* 701.42c otherwise they stay in their current zones
* 713.5c melded: combined back face; mana value = sum of the front faces' mana values
* 713.8c leaving: both cards go; an effect that finds the new object finds both
-/
namespace CR.Meld

structure Card where
  id : Nat
  token : Bool
  pair : Option Nat     -- meld pair id
  mv : Nat

def canMeld (a b : Card) : Bool := !a.token && !b.token && a.id != b.id && a.pair.isSome && a.pair == b.pair

/-- result: some melded (ids, mv) or none (stay where they are) -/
def meld (a b : Card) : Option (List Nat × Nat) := if canMeld a b then some ([a.id, b.id], a.mv + b.mv) else none

theorem token_no (a b : Card) (h : a.token = true) : meld a b = none := by simp [meld, canMeld, h]
theorem other_pair_no (a b : Card) (h : a.pair ≠ b.pair) : meld a b = none := by
  simp [meld, canMeld, h]

theorem mv_sum (a b : Card) (ids : List Nat) (m : Nat) (h : meld a b = some (ids, m)) : m = a.mv + b.mv ∧ ids.length = 2 := by
  unfold meld at h; split at h <;> simp_all; obtain ⟨rfl, rfl⟩ := h; simp

/-- 713.8c: leaving moves every card of the melded permanent -/
def leave (ids : List Nat) : List Nat := ids
theorem both_leave (a b : Card) (ids : List Nat) (m : Nat) (h : meld a b = some (ids, m)) : a.id ∈ leave ids ∧ b.id ∈ leave ids := by
  unfold meld at h; split at h <;> simp_all; obtain ⟨rfl, rfl⟩ := h; simp [leave]
end CR.Meld
