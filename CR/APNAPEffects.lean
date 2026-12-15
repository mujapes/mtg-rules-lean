import CR.GameValidP3
import CR.GameWin
import CR.ExtStore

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

private def waitingChoices (choices : List ClauseChoice) : List (Waiting ClauseChoice) :=
  choices.map fun choice => ⟨choice.player, choice⟩

private def resolveOutstanding
    (additional : ClauseChoice → Nat → List ClauseChoice)
    (apply : List (Nat × Nat) → EffI) : Nat → List (Waiting ClauseChoice) → List (Nat × Nat) → EffI
  | fuel, pending, chosen =>
    match orderWaiting id pending with
    | [] => apply chosen.reverse
    | choice :: rest =>
      match fuel with
      | 0 => .prims 0 []
      | fuel + 1 =>
        .look (fun g => (choice.ab.read g).2) fun selected =>
          readRanks (waitingChoices (additional choice.ab selected)) fun new =>
            resolveOutstanding additional apply fuel (rest ++ new) ((choice.ab.player, selected) :: chosen)

/-- A choice can add obligations for earlier players. Reorder all
outstanding choices after adding them and apply the effect only when the
list is empty. Pass a bound for the number of choices the clause can make. -/
def resolveGrowingClause (budget : Nat) (choices : List ClauseChoice)
    (additional : ClauseChoice → Nat → List ClauseChoice)
    (apply : List (Nat × Nat) → EffI) : EffI :=
  readRanks (waitingChoices choices) fun pending => resolveOutstanding additional apply budget pending []

theorem growing_clause_empty (g : Gm.Game) (budget : Nat)
    (additional : ClauseChoice → Nat → List ClauseChoice) (apply : List (Nat × Nat) → EffI) :
    (resolveGrowingClause budget [] additional apply).run g = (apply []).run g := by
  change (resolveOutstanding additional apply budget [] []).run g = (apply []).run g
  rw [resolveOutstanding]
  simp [orderWaiting]

theorem growing_clause_unfinished (g : Gm.Game) (choice : ClauseChoice) (more : List ClauseChoice)
    (additional : ClauseChoice → Nat → List ClauseChoice) (apply : List (Nat × Nat) → EffI) :
    (resolveGrowingClause 0 (choice :: more) additional apply).run g = g := by
  simp only [resolveGrowingClause, readRanks_run]
  generalize expression : List.map _ _ = pending
  have nonempty : pending ≠ [] := by
    rw [← expression]
    simp [waitingChoices]
  cases sorted : orderWaiting id pending with
  | nil =>
    have h : (orderWaiting id pending).Perm pending := List.mergeSort_perm _ _
    rw [sorted] at h
    exact False.elim (nonempty h.nil_eq.symm)
  | cons c rest =>
    simp [resolveOutstanding, sorted, EffI.run, Gm.runPrims]

def hiddenChoiceTag : Nat := 169

structure HiddenCardChoice where
  player : Nat
  key : Nat
  zone : Zone

/-- The public record indicates the chosen card by its current identity. It
does not contain the face, and it gives no viewer permission to look. -/
def indicateHiddenChoice (g : Gm.Game) (player key card : Nat) : Gm.Game :=
  Ext.put g hiddenChoiceTag [Int.ofNat player, Int.ofNat key, Int.ofNat card]

private def chosenHiddenId (choice : HiddenCardChoice) (g : Gm.Game) : Option Nat :=
  if choice.zone == .hand || choice.zone == .library then
    let id := g.picks (choice.player, choice.key)
    (g.objs.find? fun card => card.p.id == id && Gm.isZ choice.zone choice.player card).map (·.p.id)
  else none

private def hiddenDecisions (choices : List (Waiting HiddenCardChoice))
    (finish : List (HiddenCardChoice × Nat) → EffI) : EffI :=
  match choices with
  | [] => finish []
  | choice :: rest =>
    .look (fun g => ((chosenHiddenId choice.ab g).map (· + 1)).getD 0) fun
      | 0 => .prims 0 []
      | id + 1 => hiddenDecisions rest fun others => finish ((choice.ab, id) :: others)

private def indicateHiddenChoices (choices : List (HiddenCardChoice × Nat)) : EffI :=
  choices.foldr (fun (choice, card) next =>
    let row := [Int.ofNat choice.player, Int.ofNat choice.key, Int.ofNat card]
    .seq (.book (fun g => indicateHiddenChoice g choice.player choice.key card)
      (Ext.put_book hiddenChoiceTag (fun _ => row))) next)
    (.prims 0 [])

/-- Gather and validate hidden-zone choices before the clause runs. The
public indications keep APNAP order and identify the cards without
revealing their faces. -/
def resolveHiddenClause (choices : List HiddenCardChoice) (apply : List (Nat × Nat) → EffI) : EffI :=
  readRanks (choices.map fun choice => ⟨choice.player, choice⟩) fun ranked =>
    hiddenDecisions (orderWaiting id ranked) fun picked =>
      .seq (indicateHiddenChoices picked) (apply (picked.map fun (choice, id) => (choice.player, id)))

theorem hidden_choice_indicates_card (g : Gm.Game) (player key card : Nat) :
    (indicateHiddenChoice g player key card).ext hiddenChoiceTag =
      g.ext hiddenChoiceTag ++ [[Int.ofNat player, Int.ofNat key, Int.ofNat card]] := by
  simp [indicateHiddenChoice, Ext.put]

theorem hidden_choice_keeps_reveal_permissions (g : Gm.Game) (player key card : Nat) :
    (indicateHiddenChoice g player key card).rvl = g.rvl ∧
      (indicateHiddenChoice g player key card).dlook = g.dlook := ⟨rfl, rfl⟩

end CR.GameValid.APNAPEffects
