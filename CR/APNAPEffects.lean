import CR.GameValidP3
import CR.GameWin

/-! # 608.2f: resolution actions that must be performed individually -/

namespace CR.GameValid.APNAPEffects

private def sequence : List (Waiting EffI) → EffI
  | [] => .prims 0 []
  | action :: rest => .seq action.ab (sequence rest)

/-- Record each recipient's APNAP rank before performing any action. All ranks
read the same game. Equal ranks retain the controller's supplied order. -/
private def readRanks {α : Type} : List (Waiting α) → (List (Waiting α) → EffI) → EffI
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

/-- The choice one player makes for a clause, using the same choice
lookup and feasibility rules as an ordinary resolving choice. -/
structure ClauseChoice where
  player : Nat
  key : Nat
  options : Nat
  fallback : Nat
  feasible : Gm.Game → Nat → Bool

def ClauseChoice.read (choice : ClauseChoice) (g : Gm.Game) : Nat × Nat :=
  (choice.player, pickC g choice.player choice.key false choice.fallback choice.options choice.feasible)

private def readChoices : List (Waiting ClauseChoice) → (List (Nat × Nat) → EffI) → EffI
  | [], finish => finish []
  | choice :: rest, finish =>
    .look (fun g => (choice.ab.read g).2) fun selected =>
      readChoices rest fun others => finish ((choice.ab.player, selected) :: others)

/-- Collect every player's choice in APNAP order before applying the
clause's single effect. Sequence clauses with EffI.seq so the following
clause reads the game after this application. -/
def resolveClause (choices : List ClauseChoice) (apply : List (Nat × Nat) → EffI) : EffI :=
  let waiting := choices.map fun choice => (⟨choice.player, choice⟩ : Waiting ClauseChoice)
  readRanks waiting fun ranked => readChoices (orderWaiting id ranked) apply

private theorem readChoices_run (g : Gm.Game) (choices : List (Waiting ClauseChoice))
    (apply : List (Nat × Nat) → EffI) :
    (readChoices choices apply).run g = (apply (choices.map (fun choice => choice.ab.read g))).run g := by
  induction choices generalizing apply with
  | nil => rfl
  | cons choice rest ih => simp [readChoices, EffI.run, ih, ClauseChoice.read]

private theorem readRanks_run {α : Type} (g : Gm.Game) (rows : List (Waiting α))
    (finish : List (Waiting α) → EffI) :
    (readRanks rows finish).run g = (finish (rows.map fun w =>
      ⟨Gm.triggerOrderKey g g.pls.length g.apl w.ctrl, w.ab⟩)).run g := by
  induction rows generalizing finish with
  | nil => rfl
  | cons row rest ih => simp [readRanks, EffI.run, ih]

theorem resolveClause_run (g : Gm.Game) (choices : List ClauseChoice)
    (apply : List (Nat × Nat) → EffI) :
    let ranked := choices.map fun choice => (⟨Gm.triggerOrderKey g g.pls.length g.apl choice.player, choice⟩ :
      Waiting ClauseChoice)
    (resolveClause choices apply).run g =
      (apply ((orderWaiting id ranked).map fun choice => choice.ab.read g)).run g := by
  simp [resolveClause, readRanks_run, readChoices_run, List.map_map, Function.comp_def]

end CR.GameValid.APNAPEffects
