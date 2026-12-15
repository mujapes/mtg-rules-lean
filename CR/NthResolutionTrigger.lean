import CR.GameValidAllP2

/-! # 603.7h: a delayed trigger created by the qualifying resolution -/

namespace CR.NthResolutionTrigger
open CR.Gm CR.GameValid CR.GameValidAll CR.GameValidStack

def firstTurnEvent (g : Game) : Nat :=
  match g.ext turnResolutionStartTag with
  | [[offset]] => offset.toNat
  | _ => 0

def countThisTurn (g : Game) (entry : Nat × Nat) : Nat :=
  (g.evs.drop (firstTurnEvent g)).count (resolutionEvent entry)

/-- Create the one-shot trigger just before the engine reports the
qualifying ability's completed resolution. The count only includes earlier
completed resolutions of this source and ability. -/
def delayOnNth (entry : Nat × Nat) (controller delayedAbility threshold : Nat) (action : EffI) : EffI :=
  .seq action (.look (fun g => countThisTurn g entry + 1) fun count =>
    if count == threshold then
      .delay entry.1 controller delayedAbility { dur := .once } (· == resolutionEvent entry)
    else .prims 0 [])

/-- Use the actual controller of this stack entry, which is recorded
independently of the source's controller and survives a source zone change. -/
def delayOnNthFromAbility (entry : Nat × Nat) (delayedAbility threshold : Nat) (action : EffI) : EffI :=
  .look (fun g => ((resolvingAbilityController g entry).map (· + 1)).getD 0) fun
    | 0 => action
    | controller + 1 => delayOnNth entry controller delayedAbility threshold action

theorem delayOnNthFromAbility_run (g : Game) (entry : Nat × Nat)
    (controller delayedAbility threshold : Nat) (action : EffI)
    (controllerFound : resolvingAbilityController g entry = some controller) :
    (delayOnNthFromAbility entry delayedAbility threshold action).run g =
      (delayOnNth entry controller delayedAbility threshold action).run g := by
  simp [delayOnNthFromAbility, EffI.run, controllerFound]

theorem starts_empty (steps : List TurnPos) (seats : Nat) (pos : TurnPos) (s : FS)
    (newTurn : pos.turn ≠ s.pos.turn) (entry : Nat × Nat) :
    countThisTurn (withXqT steps seats pos s).g entry = 0 := by
  simp [countThisTurn, firstTurnEvent, withXqT, newTurn, turnResolutionStartTag,
    detainTag, discardReceiptTag]

theorem logs_one_more (s : WG) (entry : Nat × Nat)
    (bound : firstTurnEvent s.g ≤ s.g.evs.length) :
    countThisTurn (logResolution entry s).g entry = countThisTurn s.g entry + 1 := by
  simp only [countThisTurn, logResolution, firstTurnEvent] at *
  rw [List.append_assoc, List.drop_append_of_le_length bound]
  simp only [List.count_append]
  cases members : recordedCrewMembers s entry <;>
    simp [crewResolutionEvents, members, crewResolutionEvent, resolutionEvent,
      crewResolutionEventTag, resolutionEventTag]

theorem delay_only_at_threshold (g : Game) (entry : Nat × Nat)
    (controller delayedAbility threshold : Nat) (action : EffI)
    (miss : countThisTurn (action.run g) entry + 1 ≠ threshold) :
    ((delayOnNth entry controller delayedAbility threshold action).run g).dnew =
      (action.run g).dnew := by
  simp [delayOnNth, EffI.run, miss, runPrims]

theorem delay_at_threshold (g : Game) (entry : Nat × Nat)
    (controller delayedAbility threshold : Nat) (action : EffI)
    (hit : countThisTurn (action.run g) entry + 1 = threshold) :
    let after := action.run g
    ((delayOnNth entry controller delayedAbility threshold action).run g).dnew =
      after.dnew ++ [{ ctrl := controller, src := entry.1, k := delayedAbility, dur := .once, born := after.evs.length, pat := (· == resolutionEvent entry), tag := after.cleanups }] := by
  simp [delayOnNth, EffI.run, hit]

end CR.NthResolutionTrigger
