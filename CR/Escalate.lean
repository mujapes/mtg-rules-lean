/-!
# 702.120 escalate: "for each mode chosen beyond the first, pay [cost] more" (additional cost, 601.2f)
Same arithmetic family as CostMod (additional costs added to the total).
-/
namespace CR.Esc

def extra (esc modes : Nat) : Nat := esc * (modes - 1)

theorem one_mode_free (e : Nat) : extra e 1 = 0 := by simp [extra]
theorem each_more (e m : Nat) (h : 1 ≤ m) : extra e (m+1) = extra e m + e := by
  simp only [extra]; obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m-1, by omega⟩; simp [Nat.mul_succ]
end CR.Esc
