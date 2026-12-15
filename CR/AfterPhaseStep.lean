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
    | some previous => Ext.put g tag [(NthResolutionTrigger.firstTurnEvent g : Int), phase previous, stepCode step, count]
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

private def belongsTo (g : Game) (previous : Step) : List Int → Bool
  | [turnStart, originalPhase, _, _] =>
    turnStart == (NthResolutionTrigger.firstTurnEvent g : Int) && originalPhase == (phase previous : Int)
  | _ => false

private def rowSteps : List Int → List Step
  | [_, _, code, count] =>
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
    split
    · rw [cursor]
    · rfl
  unfold requestedSteps
  rw [same]
  simp only [consume, beq_self_eq_true, ite_true, List.filter_filter, Bool.and_not_self]
  have empty : (g.ext tag).filter (fun _ => false) = [] := by simp
  rw [empty]
  rfl

/-- Insert the requested steps before the ordinary successor. Keeping
that successor behind the inserted steps resumes the interrupted turn
sequence without entering the other steps of each new phase. -/
def prepare (R : Rules) (attacked : Bool) (s : FC) : FC :=
  let g := s.cc.c.ps.s.g
  let (next, remaining) := pnextQ R attacked (fsOf s)
  let inserted := AfterPhaseStep.requestedSteps g s.pos.step
  if s.cc.c.ps.stepDone && !gameOver R.table.n s && !needProt s && !waitF s &&
      next.turn == s.pos.turn && AfterPhaseStep.phase next.step != AfterPhaseStep.phase s.pos.step &&
      !inserted.isEmpty then
    let positions := inserted.map fun step => { s.pos with step }
    { s with cc.c.ps.s.g := { AfterPhaseStep.consume g s.pos.step with
      xq := positions ++ next :: remaining } }
  else s

theorem prepare_ok (R : Rules) (attacked : Bool) (s : FC)
    (valid : FCOK s) (priority : FCPrio R.table.n s) (settled : Settled s) :
    let ready := prepare R attacked s
    FCOK ready ∧ FCPrio R.table.n ready ∧ Settled ready := by
  unfold prepare
  dsimp only
  split
  · rename_i conditions
    have closed : s.cc.c.ps.stepDone = true := by
      simp only [Bool.and_eq_true] at conditions
      exact conditions.1.1.1.1.1.1
    exact ⟨valid, priority, by intro impossible; simp [closed] at impossible⟩
  · exact ⟨valid, priority, settled⟩

theorem prepare_seats {n : Nat} (R : Rules) (attacked : Bool) (s : FC)
    (seated : Seats n s.cc.c.ps.s.g) : Seats n (prepare R attacked s).cc.c.ps.s.g := by
  unfold prepare
  dsimp only
  split <;> exact seated

theorem prepare_pt (R : Rules) (attacked : Bool) (s : FC) :
    (prepare R attacked s).cc.c.ps.s.pt = s.cc.c.ps.s.pt := by
  unfold prepare
  dsimp only
  split <;> rfl

end CR.AfterPhaseStep
