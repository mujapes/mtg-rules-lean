import CR.GameValidAllP2

namespace CR.ReflexiveTrigger
open CR CR.Gm CR.GameValid CR.GameValidAll

def eventTag : Nat := 158

inductive TriggerWhen
  | each
  | paid
  | didNot

/-- Count only events produced by the resolving instruction. -/
def occurrences (g : Game) (start : Nat) (matchesEvent : Event → Bool) (when : TriggerWhen) : Nat :=
  let events := (g.evs.drop start).filter matchesEvent
  match when with
  | .each => events.length
  | .paid => (!events.isEmpty).toNat
  | .didNot => events.isEmpty.toNat

private def marker (source ability index : Nat) : Event :=
  .ext eventTag [source, ability, index]

private def waitingAt (source controller ability index cleanup : Nat) : DT :=
  { src := source, ctrl := controller, k := ability, born := index, dur := .once, ref := none,
    tag := cleanup, pat := (· == marker source ability index) }

/-- Make the delayed instances and a single marker for this instruction.
Each instance is one-shot and uses the normal trigger window. -/
def record (g : Game) (source controller ability count : Nat) : Game :=
  if count = 0 then g else
    let index := g.evs.length
    { g with evs := g.evs ++ [marker source ability index]
             dnew := g.dnew ++ List.replicate count (waitingAt source controller ability index g.cleanups) }

private theorem record_book (source controller ability : Nat) (count : Game → Nat) :
    BookOnly (fun g => record g source controller ability (count g)) := by
  intro g
  unfold record
  dsimp only
  split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩

def onInstruction (action : EffI) (source controller ability : Nat)
    (matchesEvent : Event → Bool) (when : TriggerWhen := .each) : EffI :=
  .look (·.evs.length) fun start =>
    let count (g : Game) := occurrences g start matchesEvent when
    .seq action (.book (fun g => record g source controller ability (count g))
      (record_book source controller ability count))

theorem onInstruction_registers (g : Game) (action : EffI) (source controller ability : Nat)
    (matchesEvent : Event → Bool) (when : TriggerWhen) :
    let after := action.run g
    ((onInstruction action source controller ability matchesEvent when).run g).dnew.length =
      after.dnew.length + occurrences after g.evs.length matchesEvent when := by
  simp only [onInstruction, EffI.run]
  unfold record
  dsimp only
  split <;> simp_all

theorem recorded_instance_fires (g : Game) (source controller ability count : Nat)
    (positive : count ≠ 0) (start : Nat) (reaches : start ≤ g.evs.length) :
    let trigger := waitingAt source controller ability g.evs.length g.cleanups
    let after := record g source controller ability count
    dfire trigger (devs after start trigger) = [⟨controller, (source, 2 * ability + 2)⟩] ∧
      dleft trigger (devs after start trigger) = false := by
  simp [record, positive, waitingAt, devs, Nat.max_eq_left reaches, dfire, dleft, DT.lasting, DDur.isOnce]

/-- Conditions may be satisfied by different events in the period. The
check uses actual events even if no corresponding ability triggered. -/
def allConditionsOccurred (g : Game) (start stop : Nat) (conditions : List (Event → Bool)) : Bool :=
  let period := (g.evs.drop start).take (stop - start)
  conditions.all (fun condition => period.any condition)

theorem conditions_in_period (g : Game) (start stop : Nat) (conditions : List (Event → Bool)) :
    allConditionsOccurred g start stop conditions = true ↔
      ∀ condition ∈ conditions, ∃ event ∈ (g.evs.drop start).take (stop - start), condition event = true := by
  simp [allConditionsOccurred, List.all_eq_true, List.any_eq_true]

end CR.ReflexiveTrigger
