import CR.GameValidP2
import CR.GameWin

/-! # 608.2f: resolution actions that must be performed individually -/

namespace CR.GameValid.APNAPEffects

private def sequence : List (Waiting EffI) → EffI
  | [] => .prims 0 []
  | action :: rest => .seq action.ab (sequence rest)

/-- Record each recipient's APNAP rank before performing any action. All ranks
read the same game. Equal ranks retain the controller's supplied order. -/
private def readRanks : List (Waiting EffI) → (List (Waiting EffI) → EffI) → EffI
  | [], finish => finish []
  | action :: rest, finish =>
    .look (fun g => CR.Gm.triggerOrderKey g g.pls.length g.apl action.ctrl) fun key =>
      readRanks rest fun ranked => finish (⟨key, action.ab⟩ :: ranked)

/-- Perform an instruction that cannot apply to all recipients simultaneously.
Supply the controller's chosen order within each affected player's group. -/
def individually (actions : List (Waiting EffI)) : EffI :=
  readRanks actions fun ranked => sequence (orderWaiting id ranked)

/-- Sorting scheduled actions can only change their order. -/
theorem ranked_perm (ranked : List (Waiting EffI)) :
    (orderWaiting id ranked).Perm ranked := List.mergeSort_perm _ _

/-- The rank of an earlier action never exceeds the rank of a later one. -/
theorem ranked_sorted (ranked : List (Waiting EffI)) :
    (orderWaiting id ranked).Pairwise (fun a b => a.ctrl ≤ b.ctrl) := by
  simpa [orderWaiting] using
    (List.pairwise_mergeSort (le := fun (a b : Waiting EffI) => decide (a.ctrl ≤ b.ctrl))
      (fun a b c hab hbc => by simp at *; omega) (fun a b => by simp; omega) ranked)

/-- The controller's order is preserved among actions in any one group. -/
theorem ranked_own_order (ranked : List (Waiting EffI)) (key : Nat) :
    (ranked.filter fun action => action.ctrl == key).Sublist (orderWaiting id ranked) := by
  unfold orderWaiting
  apply List.sublist_mergeSort
  · intro a b c hab hbc; simp at *; omega
  · intro a b; simp; omega
  · apply List.Pairwise.imp_of_mem (R := fun _ _ => True)
    · intro a b ha hb _
      simp only [List.mem_filter, beq_iff_eq] at ha hb
      simp [ha.2, hb.2]
    · exact List.pairwise_of_forall (fun _ _ => trivial)
  · exact List.filter_sublist

end CR.GameValid.APNAPEffects
