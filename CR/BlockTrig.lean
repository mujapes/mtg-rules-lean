/-!
# block-triggered pump keywords as one family (509.3 "becomes blocked" triggers)
* 702.23 rampage N: whenever it becomes blocked, +N/+N for each creature blocking it beyond the first
* 702.25 flanking: whenever blocked by a creature without flanking, that blocker gets minus one / minus one
* 702.45 bushido N: whenever it blocks or becomes blocked, +N/+N
All until end of turn; each instance triggers separately (702.23c, 702.25b, 702.45b).
Values are read on resolution of the trigger from the then-current blockers (702.23b).
-/
namespace CR.BT

def rampage (n blockers : Nat) : Int := n * (blockers - 1 : Nat)

/-- one blocker: no bonus; k blockers: N*(k-1) -/
theorem rampage_one (n : Nat) : rampage n 1 = 0 := by simp [rampage]
theorem rampage_more (n k : Nat) (h : 1 ≤ k) : rampage n (k+1) - rampage n k = n := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  simp only [rampage, Nat.add_sub_cancel]; push_cast; rw [Int.mul_add, Int.mul_one]; omega

/-- flanking: minus one each per flanking instance to each blocker without flanking -/
def flank (instances : Nat) (blockerHasFlanking : Bool) : Int := if blockerHasFlanking then 0 else -(instances : Int)

theorem flank_immune (i : Nat) : flank i true = 0 := rfl
theorem flank_stacks (i : Nat) : flank i false = -(i : Int) := rfl

/-- bushido: total bonus = sum over instances; same whether blocking or blocked -/
def bushido (ns : List Nat) : Int := (ns.map Int.ofNat).sum

theorem bushido_split (a b : List Nat) : bushido (a ++ b) = bushido a + bushido b := by
  simp [bushido, List.sum_append]
end CR.BT
