import CR.GameLeaveAll
import CR.NthResolutionTrigger
import CR.PTFixed
import CR.ExtStore

/-! # 500.10: an extra phase containing only an explicitly requested step -/

namespace CR.AfterPhaseStep
open CR.Gm CR.GameValid CR.GameValidAll CR.GameLeaveAll CR.SeatOK

def tag : Nat := 172

def phase : Step → Nat
  | .untap | .upkeep | .draw => 0
  | .main1 => 1
  | .beginCombat | .attackers | .blockers | .damage | .endCombat => 2
  | .main2 => 3
  | .endStep | .cleanup => 4

def stepFromCode : Nat → Option Step
  | 0 => some .untap
  | 1 => some .upkeep
  | 2 => some .draw
  | 3 => some .main1
  | 4 => some .beginCombat
  | 5 => some .attackers
  | 6 => some .blockers
  | 7 => some .damage
  | 8 => some .endCombat
  | 9 => some .main2
  | 10 => some .endStep
  | 11 => some .cleanup
  | _ => none

theorem step_code_roundtrip (step : Step) : stepFromCode (stepCode step) = some step := by
  cases step <;> rfl

private def currentStep (g : Game) : Option Step :=
  g.evs.reverse.findSome? fun
    | .begin code _ => stepFromCode code
    | _ => none

private def recordRequest (g : Game) (player count : Nat) (step : Step) : Game :=
  if seatAllowed g g.apl player then
    match currentStep g with
    | some previous => Ext.put g tag [0, (NthResolutionTrigger.firstTurnEvent g : Int), phase previous, stepCode step, count]
    | none => g
  else g

/-- The resolving effect requests singleton phases after the current
phase. The request belongs to the active side. -/
def request (player count : Nat) (step : Step) : EffI :=
  .book (fun g => recordRequest g player count step) (fun g => by
    unfold recordRequest
    dsimp only
    split
    · split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩
    · exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

theorem wrong_side_does_not_schedule (g : Game) (player count : Nat) (step : Step)
    (wrong : seatAllowed g g.apl player = false) : (request player count step).run g = g := by
  simp [request, EffI.run, recordRequest, wrong]

private def recordAfter (g : Game) (player count : Nat) (after step : Step) : Game :=
  if seatAllowed g g.apl player then
    Ext.put g tag [0, (NthResolutionTrigger.firstTurnEvent g : Int), phase after, stepCode step, count]
  else g

/-- A request may name the phase it follows explicitly. The next
occurrence of that phase in this turn consumes the request. -/
def requestAfter (player count : Nat) (after step : Step) : EffI :=
  .book (fun g => recordAfter g player count after step) (fun g => by
    unfold recordAfter
    dsimp only
    split <;> exact ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

def cancel (g : Game) : Game :=
  { g with ext := fun key => if key == tag then [] else g.ext key }

theorem cancelled_phase_records (g : Game) : (cancel g).ext tag = [] := by
  simp [cancel]

private def belongsTo (g : Game) (previous : Step) : List Int → Bool
  | [0, turnStart, originalPhase, _, _] | [turnStart, originalPhase, _, _] =>
    turnStart == (NthResolutionTrigger.firstTurnEvent g : Int) && originalPhase == (phase previous : Int)
  | _ => false

private def rowSteps : List Int → List Step
  | [0, _, _, code, count] | [_, _, code, count] =>
    (stepFromCode code.toNat).toList.flatMap (List.replicate count.toNat)
  | _ => []

def requestedSteps (g : Game) (previous : Step) : List Step :=
  ((g.ext tag).filter (belongsTo g previous)).flatMap rowSteps

def consume (g : Game) (previous : Step) : Game :=
  { g with ext := fun key => if key == tag then
      (g.ext tag).filter (fun row => !(belongsTo g previous row))
      else g.ext key }

theorem consumed_requests (g : Game) (previous : Step) : requestedSteps (consume g previous) previous = [] := by
  have cursor : NthResolutionTrigger.firstTurnEvent (consume g previous) = NthResolutionTrigger.firstTurnEvent g := by
    simp [NthResolutionTrigger.firstTurnEvent, consume, tag, turnResolutionStartTag]
  have same : belongsTo (consume g previous) previous = belongsTo g previous := by
    funext row
    unfold belongsTo
    split <;> (try rw [cursor]) <;> rfl
  unfold requestedSteps
  rw [same]
  simp only [consume, beq_self_eq_true, ite_true, List.filter_filter, Bool.and_not_self]
  have empty : (g.ext tag).filter (fun _ => false) = [] := by simp
  rw [empty]
  rfl

private structure Resumption where
  previous : Step
  step : Option Step
  queue : List TurnPos

private def readResumption (g : Game) : Option Resumption :=
  (g.ext tag).findSome? fun
    | [1, previous, next] => (stepFromCode previous.toNat).map fun anchor =>
      let queued := (g.ext tag).filterMap fun
        | [2, -1, turn, active, step] =>
          (stepFromCode step.toNat).map fun code => ⟨turn.toNat, active.toNat, code⟩
        | _ => none
      ⟨anchor, if next < 0 then none else stepFromCode next.toNat, queued⟩
    | _ => none

private def isResumptionRow : List Int → Bool
  | [1, _, _] | [2, -1, _, _, _] => true
  | _ => false

private def resumptionRows (returnTo : Resumption) : List (List Int) :=
  let queued := returnTo.queue.map fun p => [2, -1, (p.turn : Int), (p.active : Int), (stepCode p.step : Int)]
  let resume : List Int := [1, stepCode returnTo.previous, (returnTo.step.map fun step => (stepCode step : Int)).getD (-1)]
  resume :: queued

private structure PhaseUpdate where
  step : Step
  again : Bool
  queue : List TurnPos
  rows : List (List Int)

private def phaseUpdate (R : Rules) (attacked : Bool) (s : FC) : Option PhaseUpdate :=
  let g := s.cc.c.ps.s.g
  let positions := (requestedSteps g s.pos.step).map fun step => { s.pos with step }
  let pending := (consume g s.pos.step).ext tag
  match readResumption g with
  | some returnTo =>
    if !positions.isEmpty then
      some ⟨s.pos.step, s.again, positions ++ g.xq, pending⟩
    else if g.xq.isEmpty then
      let queue := (returnTo.step.toList.map fun step => { s.pos with step }) ++ returnTo.queue
      some ⟨returnTo.previous, false, queue, (g.ext tag).filter (fun row => !isResumptionRow row)⟩
    else none
  | none =>
    let (next, remaining) := pnextQ R attacked (fsOf s)
    if !positions.isEmpty && (next.turn != s.pos.turn || phase next.step != phase s.pos.step) then
      let resume := if next.turn == s.pos.turn then some next.step else none
      some ⟨s.pos.step, s.again, positions, resumptionRows ⟨s.pos.step, resume, remaining⟩ ++ pending⟩
    else none

/-- An inserted phase contains only its requested step. When it ends,
new requests take precedence over the older queue. Once the queue is
empty the normal successor is restored, including a move to a new turn. -/
def prepare (R : Rules) (attacked : Bool) (s : FC) : FC :=
  if s.cc.c.ps.stepDone && !gameOver R.table.n s && !needProt s && !waitF s &&
      !holdC R s && !(s.pos.step == .cleanup && s.again) then
    match phaseUpdate R attacked s with
    | some update => { s with
        pos.step := update.step
        again := update.again
        cc.c.ps.s.g := { s.cc.c.ps.s.g with
          xq := update.queue
          ext := fun key => if key == tag then update.rows else s.cc.c.ps.s.g.ext key } }
    | none => s
  else s

theorem prepare_ok (R : Rules) (attacked : Bool) (s : FC)
    (valid : FCOK s) (priority : FCPrio R.table.n s) (settled : Settled s) :
    let ready := prepare R attacked s
    FCOK ready ∧ FCPrio R.table.n ready ∧ Settled ready := by
  unfold prepare
  split
  · rename_i conditions
    split
    · have closed : s.cc.c.ps.stepDone = true := by
        simp only [Bool.and_eq_true] at conditions
        exact conditions.1.1.1.1.1
      exact ⟨valid, priority, by intro impossible; simp [closed] at impossible⟩
    · exact ⟨valid, priority, settled⟩
  · exact ⟨valid, priority, settled⟩

theorem prepare_seats {n : Nat} (R : Rules) (attacked : Bool) (s : FC)
    (seated : Seats n s.cc.c.ps.s.g) : Seats n (prepare R attacked s).cc.c.ps.s.g := by
  unfold prepare
  split
  · split <;> exact seated
  · exact seated

theorem prepare_pt (R : Rules) (attacked : Bool) (s : FC) :
    (prepare R attacked s).cc.c.ps.s.pt = s.cc.c.ps.s.pt := by
  unfold prepare
  split
  · split <;> rfl
  · rfl

/-- The next inserted phase when combat ends by effect. The ordinary
successor of combat remains the postcombat main phase. -/
structure CombatSuccessor where
  step : Step
  queue : List TurnPos
  rows : List (List Int)
  resumeFrom : Option Step

def combatSuccessor (s : FC) : Option CombatSuccessor :=
  let g := s.cc.c.ps.s.g
  let pending := (consume g s.pos.step).ext tag
  match requestedSteps g s.pos.step with
  | first :: rest =>
    let positions := rest.map fun step => { s.pos with step }
    match readResumption g with
    | some _ => some ⟨first, positions ++ g.xq, pending, none⟩
    | none =>
      let returnTo : Resumption := ⟨.endCombat, some .main2, []⟩
      some ⟨first, positions, resumptionRows returnTo ++ pending, none⟩
  | [] =>
    match readResumption g with
    | none => none
    | some returnTo =>
      match g.xq with
      | first :: rest => some ⟨first.step, rest, g.ext tag, none⟩
      | [] =>
        let rows := (g.ext tag).filter (fun row => !isResumptionRow row)
        match returnTo.step with
        | some step => some ⟨step, returnTo.queue, rows, none⟩
        | none => some ⟨.untap, returnTo.queue, rows, some returnTo.previous⟩

end CR.AfterPhaseStep
