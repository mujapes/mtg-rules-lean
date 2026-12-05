/-!
# 702.124 partner (Commander)
* 124a two commanders allowed when both have a matching partner ability
* 124c color identity = union of both
* 124d otherwise independent: own commander tax counts (903.8), own 21-damage count (903.10a)
-/
namespace CR.Part

def identity (a b : List Nat) : List Nat := a ++ b.filter (fun c => !a.contains c)

theorem identity_left (a b : List Nat) (c : Nat) (h : c ∈ a) : c ∈ identity a b := by simp [identity, h]
theorem identity_right (a b : List Nat) (c : Nat) (h : c ∈ b) : c ∈ identity a b := by
  simp [identity]; by_cases hc : c ∈ a <;> simp_all


/-- 21 damage checked per commander: two commanders at 20 each => no loss -/
def loses (dmgFrom : List Nat) : Bool := dmgFrom.any (21 ≤ ·)
/-- no single commander at 21: no loss, however large the sum (124d) -/
theorem all_below (ds : List Nat) (h : ∀ d ∈ ds, d < 21) : loses ds = false := by
  simp [loses]; intro d hd; have := h d hd; omega
theorem one_reaches (a b : Nat) (h : 21 ≤ a) : loses [a, b] = true := by simp [loses, h]
end CR.Part
