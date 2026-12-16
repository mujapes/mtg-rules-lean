import CR.AfterPhaseStep
import CR.GameValidAll
import CR.PhaseOrder
import CR.SeatOK
import CR.PTFixed

/-! # 725.1–2: the stack and state-based actions when an effect ends a phase -/

namespace CR.EndPhase
open CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.SeatOK

/-- Include the resolving spell, whose object is still in the stack zone
even after its stack entry has been popped for resolution. -/
def stackObjects (s : WG) : List Nat :=
  (s.g.objs.filter (·.zone == .stack)).map (·.p.id)

theorem stack_objects_include_resolving_spell (s : WG) (o : GO)
    (present : o ∈ s.g.objs) (zone : o.zone = .stack) : o.p.id ∈ stackObjects s := by
  exact List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨present, by simp [zone]⟩, rfl⟩

/-- Drop the waiting triggers from before the process while moving each
spell through the usual stack-zone move and replacement machinery. -/
def exileStack (s : WG) : WG :=
  let moved := (stackObjects s).foldl (fun state id => leaveStack state id .exile) s
  { moved with
    stack := [], pend := [], etg := [], eControllers := [],
    eActivationX := [], eCrewMembers := [], eAbilityCopies := [], eCopiedCrewReferences := [], spellCopies := [], ann := moved.plog.length }

theorem previous_stack_and_waits_gone (s : WG) :
    (exileStack s).stack = [] ∧ (exileStack s).pend = [] := ⟨rfl, rfl⟩

private theorem remaining_stack_object (s : WG) (id : Nat) (o : GO)
    (present : o ∈ (leaveStack s id .exile).g.objs) (stacked : o.zone = .stack) :
    o ∈ s.g.objs ∧ o.p.id ≠ id := by
  obtain ⟨ext, extEq⟩ := leaveStack_eq s id .exile
  rw [extEq] at present
  have notStack := lsZ_ne_stack s id .exile (by decide)
  unfold leaveRaw moveStackObj at present
  split at present
  · rename_i missing
    refine ⟨present, ?_⟩
    intro eq
    have impossible := List.find?_eq_none.mp missing o present
    simp [eq, stacked] at impossible
  · simp only [StickerClock.renewSelected_objs, List.mem_append, List.mem_filter,
      List.mem_singleton, bne_iff_ne, ne_eq] at present
    rcases present with retained | rfl
    · exact retained
    · exact absurd stacked notStack

private theorem stack_objects_after_exiles (ids : List Nat) (s : WG) (o : GO)
    (present : o ∈ (ids.foldl (fun state id => leaveStack state id .exile) s).g.objs)
    (stacked : o.zone = .stack) : o ∈ s.g.objs ∧ o.p.id ∉ ids := by
  induction ids generalizing s with
  | nil => exact ⟨present, List.not_mem_nil⟩
  | cons id rest inductionHypothesis =>
    obtain ⟨remaining, excluded⟩ := inductionHypothesis (leaveStack s id .exile) present
    obtain ⟨original, other⟩ := remaining_stack_object s id o remaining stacked
    exact ⟨original, by simp [other, excluded]⟩

theorem no_stack_objects_after_exile (s : WG) (o : GO) (present : o ∈ (exileStack s).g.objs) :
    o.zone ≠ .stack := by
  intro stacked
  obtain ⟨prior, excluded⟩ := stack_objects_after_exiles (stackObjects s) s o present stacked
  exact excluded (stack_objects_include_resolving_spell s o prior stacked)

private theorem exile_steps_typed (ids : List Nat) (s : WG) (valid : T2 s) :
    T2 (ids.foldl (fun state id => leaveStack state id .exile) s) := by
  induction ids generalizing s with
  | nil => exact valid
  | cons id rest ih =>
    exact ih (leaveStack s id .exile)
      (leave_inv s id .exile (by decide) (by decide) valid.1 valid.2)

theorem exile_stack_typed (s : WG) (valid : T2 s) : T2 (exileStack s) := by
  have moved := exile_steps_typed (stackObjects s) s valid
  exact ⟨moved.1, ⟨by simp [Valid₄, exileStack], moved.2.2.1, by simp [exileStack]⟩⟩

/-- Collect triggers produced during the exile and run SBAs to completion.
The trigger window remains closed for the rest of the current phase. -/
def prepare (R : Rules) (s : CC) : CC :=
  let cleared := { s with c.ps.s := exileStack s.c.ps.s }
  let waiting := trigC R.abil R.tmore R.tonce s.c.ps.s.g cleared
  { waiting with c.ps.s := sbaFix (wsys R.abil).toSBASys waiting.c.ps.s }

theorem prepare_sbas_finished (R : Rules) (s : CC) :
    (wsys R.abil).applies (prepare R s).c.ps.s = false := by
  unfold prepare
  exact sbaFix_done _ _

theorem prepare_keeps_stack_empty (R : Rules) (s : CC) :
    (prepare R s).c.ps.s.stack = [] := by
  unfold prepare
  apply sbaFix_pres (wsys R.abil).toSBASys (fun state => state.stack = [])
  · intro state
    apply wstepL_pres R.abil (fun state => state.stack = [])
    · exact fun _ same => same
    · exact fun _ same => same
    · intro before same
      unfold wstep
      split <;> exact same
  · rfl

theorem prepare_inv (R : Rules) (s : CC) (valid : T2 s.c.ps.s) :
    Inv (prepare R s).c ∧ Valid₆ (prepare R s).c.ps.s := by
  let cleared := { s with c.ps.s := exileStack s.c.ps.s }
  let queued := trigC R.abil R.tmore R.tonce s.c.ps.s.g cleared
  have queuedOK := trigC_T2 R.abil R.tmore R.tonce s.c.ps.s.g cleared (exile_stack_typed _ valid)
  have queuedObjects : Valid₆ queued.c.ps.s :=
    fun o present stack => False.elim (no_stack_objects_after_exile _ o present stack)
  let system := (wsys R.abil).toSBASys
  let stabilized := sbaFix system queued.c.ps.s
  change (Valid12 stabilized.g ∧ WinOK stabilized ∧ TokensOnBf stabilized.g) ∧ Valid₆ stabilized
  have shape := sbaFix_pres system (fun state => Valid12 state.g)
    (fun state => wstepL_pres R.abil (fun state => Valid12 state.g)
      (fun state => setPT_valid state.pt state.g)
      (fun state => setTY_valid state.tyOf state.ty state.g) (wstep_valid R.abil) state)
    _ queuedOK.1
  have waits := sbaFix_pres system WinOK
    (fun state => wstepL_pres R.abil WinOK (fun state => setPT_ok state.pt state)
      (fun state => setTY_ok state.tyOf state.ty state) (wstep_ok R.abil) state)
    _ queuedOK.2
  have objects := sbaFix_pres system Valid₆
    (fun state => wstepL_pres R.abil Valid₆ (fun state => setPT_v6 state.pt state)
      (fun state => setTY_v6 state.tyOf state.ty state) (wstep_v6 R.abil) state)
    _ queuedObjects
  have tokens := window_tokens R.abil R.table.n s.c.ps.active queued.c.ps.s
  change TokensOnBf (lay stabilized.tyOf stabilized.ty stabilized.pt stabilized.g) at tokens
  have sameTokens : stabilized.g.objs.map zt =
      (lay stabilized.tyOf stabilized.ty stabilized.pt stabilized.g).objs.map zt := by
    simp only [lay, setPT, setTY, List.map_map]
    apply List.map_congr_left
    intro o _
    rfl
  exact ⟨⟨shape, waits, tokens_zt _ _ sameTokens tokens⟩, objects⟩

private theorem prepare_seats {n : Nat} (R : Rules) (s : CC) (seated : Seats n s.c.ps.s.g) :
    Seats n (prepare R s).c.ps.s.g := by
  have exiles (ids : List Nat) (state : WG) (valid : Seats n state.g) :
      Seats n (ids.foldl (fun state id => leaveStack state id .exile) state).g := by
    induction ids generalizing state with
    | nil => exact valid
    | cons id rest ih => exact ih _ (leaveStack_seats state id .exile valid)
  let cleared := { s with c.ps.s := exileStack s.c.ps.s }
  let queued := trigC R.abil R.tmore R.tonce s.c.ps.s.g cleared
  have before : Seats n queued.c.ps.s.g :=
    seats_objs (trigC_objs R.abil R.tmore R.tonce s.c.ps.s.g cleared) (exiles _ _ seated)
  exact sbaFix_pres (wsys R.abil).toSBASys (fun state => Seats n state.g)
    (fun state => wstepL_pres R.abil (fun state => Seats n state.g)
      (fun state => setPT_seats state.pt state.g)
      (fun state => setTY_seats state.tyOf state.ty state.g) (wstep_seats R.abil) state)
    _ before

private def skipCombatExitStep (R : Rules) (allowSkip : Bool) (p : TurnPos) (g : Game) : Bool :=
  allowSkip &&
    (R.skips p || (skipTeammates g p.active).any (fun seat => R.skips { p with active := seat }) ||
      (skipReplacement g p).isSome)

private def jumpNight (s : FC) (p : TurnPos) : Option CR.DayNightPrev.DN :=
  if p.turn == s.pos.turn then s.dn
  else dayNightCheck s.cc.c.ps.s.g s.pos.active s.casts s.dn

private def jumpContext (R : Rules) (X : RCtx) (s : FC) (p : TurnPos) : RCtx :=
  { skipX R s X with dnNow := jumpNight s p }

private def enterJump (R : Rules) (X : RCtx) (s : FC) (p : TurnPos) (allowSkip : Bool) (w : WG) : WG :=
  if skipCombatExitStep R allowSkip p w.g then
    { w with g := ReplGame.skipWb w.g (skipWriteSeat w.g p) p.step }
  else
    let context := jumpContext R X s p
    let state := { w with g := ReplGame.clrSk w.g }
    entW R context p (thenW R context p (thenSrc w.g) state)

private theorem enterJump_seats {n : Nat} (R : Rules) (X : RCtx) (s : FC) (p : TurnPos)
    (allowSkip : Bool) (w : WG) (hX : RCtxOK n X) (seated : Seats n w.g) :
    Seats n (enterJump R X s p allowSkip w).g := by
  unfold enterJump
  split
  · exact seated
  · have contextOK := skipX_ok R s X hX
    apply entW_seats R (jumpContext R X s p) contextOK
    exact thenW_seats R (jumpContext R X s p) contextOK p (thenSrc w.g) _ seated

private theorem enterJump_pt (R : Rules) (X : RCtx) (s : FC) (p : TurnPos)
    (allowSkip : Bool) (w : WG) : (enterJump R X s p allowSkip w).pt = w.pt := by
  unfold enterJump
  split
  · rfl
  · exact (PTFixed.entW_pt R (jumpContext R X s p) p _).trans (PTFixed.thenW_pt R (jumpContext R X s p) p (thenSrc w.g) _)

/-- End the current combat independently of the destination. An immediately
following combat phase begins with its own empty battle-attack links. -/
private def jumpState (R : Rules) (s : FC) (ready : CC) (p : TurnPos) : WG :=
  let state := withXqT ready.c.ps.s.g.xq R.table.n p (fsOf { s with cc := ready })
  if PhaseOrder.isCombat s.pos.step then
    { state with g := { state.g with
        atkB := []
        ext := fun tag => if tag == lsTag then (state.g.ext tag).filter (fun row => !expiresAtCombatEnd row)
          else state.g.ext tag } }
  else state

theorem jump_state_clears_combat (R : Rules) (s : FC) (ready : CC) (p : TurnPos)
    (combat : PhaseOrder.isCombat s.pos.step = true) :
    (jumpState R s ready p).g.atkB = [] ∧
      ∀ row ∈ (jumpState R s ready p).g.ext lsTag, expiresAtCombatEnd row = false := by
  refine ⟨by simp [jumpState, combat], ?_⟩
  intro row present
  simp only [jumpState, combat, ite_true, beq_self_eq_true, List.mem_filter] at present
  cases value : expiresAtCombatEnd row
  · rfl
  · have impossible := present.2
    simp [value] at impossible

private def jumpPosition (R : Rules) (s : FC) (ready : WG) (step : Step) (resumeFrom : Option Step) : TurnPos :=
  match resumeFrom with
  | none => { s.pos with step }
  | some previous => advanceG R.table.n ready.g false { s.pos with step := previous }

private theorem jumpPosition_active (R : Rules) (s : FC) (ready : WG) (step : Step)
    (resumeFrom : Option Step) (active : s.pos.active < R.table.n) :
    (jumpPosition R s ready step resumeFrom).active < R.table.n := by
  cases resumeFrom
  · exact active
  · exact advanceG_active_lt R.table.n R.table.hn _ _ _ active

/-- Advance directly to the requested step, without entering the steps
that were skipped. In cleanup, excess cards must be discarded before
the ordinary cleanup priority check. -/
private def jump (R : Rules) (X : RCtx) (s : FC) (step : Step) (allowSkip : Bool) (resumeFrom : Option Step) : FC :=
  let ready := prepare (rulesC s R) s.cc
  let p := jumpPosition R s ready.c.ps.s step resumeFrom
  let state := jumpState R s ready p
  let entered := enterJump R X s p allowSkip state
  let skipped := skipCombatExitStep R allowSkip p state.g
  let again := !skipped && p.step == .cleanup && cleanupActs entered
  let ps : PS := {
    s := entered, active := p.active, holder := p.active, passes := 0,
    stepDone := skipped || (noPrio p.step && (!again || (p.step == .cleanup && turnOverMax R entered.g p.active))) }
  let c := settleC R { ready.c with ps, pools := emptyPoolsK (fun _ => 0) ready.c.pools, fireK := fun _ => 0 }
  let newTurn := p.turn != s.pos.turn
  { s with
    pos := p, again, cc := { c, prot := ready.prot, joined := c.ps.s.g.joinAtk.length,
                             joinedB := c.ps.s.g.joinBlk.length
                             joinedR := c.ps.s.g.reatk.length
                             chosenCombatDefender := beginningCombatDefender c.ps.s.g p.active p.step skipped }
    casts := if newTurn then 0 else s.casts
    acts := if newTurn then [] else s.acts
    turnNo := if newTurn then s.turnNo + 1 else s.turnNo
    dn := if p.step == .untap && !skipped then jumpNight s p else s.dn }

def endTurn (R : Rules) (X : RCtx) (s : FC) : FC :=
  jump R X { s with cc.c.ps.s.g := { AfterPhaseStep.cancel s.cc.c.ps.s.g with xq := [] } } .cleanup false none

/-- Choose the first waiting phase before entering it. Its remaining
queue is kept for the ordinary turn flow after the new phase begins. -/
private def preparedCombatExit (s : FC) : FC × (Step × Option Step) :=
  match AfterPhaseStep.combatSuccessor s with
  | none => (s, .main2, none)
  | some next =>
    let g := s.cc.c.ps.s.g
    ({ s with cc.c.ps.s.g := { g with
        xq := next.queue
        ext := fun key => if key == AfterPhaseStep.tag then next.rows else g.ext key } }, next.step, next.resumeFrom)

def endCombat (R : Rules) (X : RCtx) (s : FC) : FC :=
  if PhaseOrder.isCombat s.pos.step then
    let (ready, step, resumeFrom) := preparedCombatExit s
    jump R X ready step true resumeFrom
  else s

/-- Ending combat retires every reselection from the combat it closes. -/
theorem end_combat_retires_reselections (R : Rules) (X : RCtx) (s : FC)
    (combat : PhaseOrder.isCombat s.pos.step = true) :
    let next := endCombat R X s
    next.cc.c.ps.s.g.reatk.drop next.cc.joinedR = [] := by
  simp [endCombat, combat, jump]

theorem end_combat_retires_block_requests (R : Rules) (X : RCtx) (s : FC)
    (combat : PhaseOrder.isCombat s.pos.step = true) :
    let next := endCombat R X s
    next.cc.c.ps.s.g.joinBlk.drop next.cc.joinedB = [] := by
  simp [endCombat, combat, jump]

/-- If an effect ends combat and enters another combat, its replacement
defender is chosen from the live opponents in the destination state. -/
theorem end_combat_chosen_defender_is_live (R : Rules) (X : RCtx) (s : FC) (defender : Nat)
    (combat : PhaseOrder.isCombat s.pos.step = true)
    (chosen : (endCombat R X s).cc.chosenCombatDefender = some defender) :
    let result := endCombat R X s
    let g := result.cc.c.ps.s.g
    defender < g.pls.length ∧ opposingTeam g result.pos.active defender = true ∧ liveP g defender = true := by
  simp only [endCombat, combat, ite_true] at chosen ⊢
  exact beginningCombatDefender_is_live_opponent _ _ _ _ _ chosen

private theorem combatExit_typed (s : FC) (valid : T2 s.cc.c.ps.s) :
    T2 (preparedCombatExit s).1.cc.c.ps.s := by
  unfold preparedCombatExit
  split <;> exact valid

private theorem combatExit_active (s : FC) : (preparedCombatExit s).1.pos.active = s.pos.active := by
  unfold preparedCombatExit
  split <;> rfl

private theorem combatExit_seats {n : Nat} (s : FC) (seated : Seats n s.cc.c.ps.s.g) :
    Seats n (preparedCombatExit s).1.cc.c.ps.s.g := by
  unfold preparedCombatExit
  split <;> exact seated

private theorem combatExit_pt (s : FC) : (preparedCombatExit s).1.cc.c.ps.s.pt = s.cc.c.ps.s.pt := by
  unfold preparedCombatExit
  split <;> rfl

private theorem jump_ok (R : Rules) (X : RCtx) (s : FC) (step : Step) (allowSkip : Bool) (resumeFrom : Option Step) (valid : T2 s.cc.c.ps.s) :
    FCOK (jump R X s step allowSkip resumeFrom) := by
  let ready := prepare (rulesC s R) s.cc
  let p := jumpPosition R s ready.c.ps.s step resumeFrom
  let state := jumpState R s ready p
  let before : CS := { ready.c with ps.s := state }
  have stable := prepare_inv (rulesC s R) s.cc valid
  have compatible : Inv before ∧ Valid₆ state := by
    unfold before state jumpState
    split <;> exact stable
  let w := enterJump R X s p allowSkip state
  have entered : Inv { before with ps.s := w } ∧ Valid₆ w := by
    unfold w enterJump
    split
    · exact compatible
    · let cleared := { before with ps.s.g := ReplGame.clrSk state.g }
      have action := thenW_ok R (jumpContext R X s p) p (thenSrc state.g) cleared compatible.1 compatible.2
      exact entW_ok R (jumpContext R X s p) p { cleared with ps.s := thenW R (jumpContext R X s p) p (thenSrc state.g) cleared.ps.s }
        action.1 action.2
  let skipped := skipCombatExitStep R allowSkip p state.g
  let again := !skipped && p.step == .cleanup && cleanupActs w
  let c : CS := { ready.c with
    ps := {
      s := w, active := p.active, holder := p.active, passes := 0,
      stepDone := skipped || (noPrio p.step && (!again || (p.step == .cleanup && turnOverMax R w.g p.active))) }
    pools := emptyPoolsK (fun _ => 0) ready.c.pools
    fireK := fun _ => 0 }
  have good := settleC_ok R c entered.1 entered.2
  exact ⟨good.1, good.2, by simp [jump, CombatOK]⟩

theorem end_turn_valid (R : Rules) (X : RCtx) (s : FC) (valid : T2 s.cc.c.ps.s) :
    FCOK (endTurn R X s) := jump_ok R X _ .cleanup false none valid

theorem end_combat_valid_in_combat (R : Rules) (X : RCtx) (s : FC)
    (valid : T2 s.cc.c.ps.s) (combat : PhaseOrder.isCombat s.pos.step = true) :
    FCOK (endCombat R X s) := by
  simp only [endCombat, combat, ite_true]
  exact jump_ok R X _ _ true _ (combatExit_typed s valid)

private theorem jump_prio (R : Rules) (X : RCtx) (s : FC) (step : Step) (allowSkip : Bool) (resumeFrom : Option Step)
    (active : s.pos.active < R.table.n) : FCPrio R.table.n (jump R X s step allowSkip resumeFrom) := by
  have next := jumpPosition_active R s (prepare (rulesC s R) s.cc).c.ps.s step resumeFrom active
  exact ⟨settleC_prio R _ ⟨next, next, R.table.hn⟩, next⟩

theorem end_turn_prio (R : Rules) (X : RCtx) (s : FC)
    (active : s.pos.active < R.table.n) : FCPrio R.table.n (endTurn R X s) :=
  jump_prio R X _ .cleanup false none active

theorem end_combat_prio (R : Rules) (X : RCtx) (s : FC) (active : s.pos.active < R.table.n)
    (combat : PhaseOrder.isCombat s.pos.step = true) : FCPrio R.table.n (endCombat R X s) := by
  simp only [endCombat, combat, ite_true]
  exact jump_prio R X _ _ true _ (combatExit_active s ▸ active)

theorem end_combat_valid (R : Rules) (X : RCtx) (s : FC) (valid : FCOK s) :
    FCOK (endCombat R X s) := by
  unfold endCombat
  split
  · exact jump_ok R X _ _ true _ (combatExit_typed s ⟨valid.1.1, valid.1.2.1⟩)
  · exact valid

private theorem jump_settled (R : Rules) (X : RCtx) (s : FC) (step : Step) (allowSkip : Bool) (resumeFrom : Option Step) :
    Settled (jump R X s step allowSkip resumeFrom) := by
  have closed (c : CS) : (settleC R c).ps.stepDone = false →
      applies (settleC R c).ps.s.g = false ∧ (settleC R c).ps.s.pend = [] := by
    intro priority
    by_cases done : c.ps.stepDone = true
    · simp [settleC, done] at priority
    · exact settleC_settled R c (by simpa using done)
  exact closed _

theorem end_turn_priority_settled (R : Rules) (X : RCtx) (s : FC) :
    Settled (endTurn R X s) := jump_settled R X _ .cleanup false none

theorem end_combat_settled_in_combat (R : Rules) (X : RCtx) (s : FC)
    (combat : PhaseOrder.isCombat s.pos.step = true) : Settled (endCombat R X s) := by
  simp only [endCombat, combat, ite_true]
  exact jump_settled R X _ _ true _

theorem end_combat_priority_settled (R : Rules) (X : RCtx) (s : FC) (valid : Settled s) :
    Settled (endCombat R X s) := by
  unfold endCombat
  split
  · exact jump_settled R X _ _ true _
  · exact valid

private theorem jump_seats {n : Nat} (R : Rules) (X : RCtx) (s : FC) (step : Step) (allowSkip : Bool) (resumeFrom : Option Step)
    (hX : RCtxOK n X) (seated : Seats n s.cc.c.ps.s.g) : Seats n (jump R X s step allowSkip resumeFrom).cc.c.ps.s.g := by
  unfold jump
  dsimp only
  apply settleC_seats
  apply enterJump_seats R X s _ allowSkip _ hX
  unfold jumpState
  split <;> exact prepare_seats (rulesC s R) s.cc seated

theorem end_turn_seats {n : Nat} (R : Rules) (X : RCtx) (hX : RCtxOK n X) (s : FC)
    (seated : Seats n s.cc.c.ps.s.g) : Seats n (endTurn R X s).cc.c.ps.s.g :=
  jump_seats R X _ .cleanup false none hX seated

theorem end_combat_seats {n : Nat} (R : Rules) (X : RCtx) (hX : RCtxOK n X) (s : FC)
    (seated : Seats n s.cc.c.ps.s.g) : Seats n (endCombat R X s).cc.c.ps.s.g := by
  unfold endCombat
  split
  · exact jump_seats R X _ _ true _ hX (combatExit_seats s seated)
  · exact seated

private theorem prepare_pt (R : Rules) (s : CC) : (prepare R s).c.ps.s.pt = s.c.ps.s.pt := by
  have exiles (ids : List Nat) (state : WG) :
      (ids.foldl (fun state id => leaveStack state id .exile) state).pt = state.pt := by
    induction ids generalizing state with
    | nil => rfl
    | cons id rest ih => exact ih (leaveStack state id .exile)
  unfold prepare
  apply sbaFix_pres (wsys R.abil).toSBASys (fun state => state.pt = s.c.ps.s.pt)
  · intro state equal
    exact (LayerWindow.Main.wstepL_pt R.abil state).trans equal
  · exact exiles _ _

private theorem jump_pt (R : Rules) (X : RCtx) (s : FC) (step : Step) (allowSkip : Bool) (resumeFrom : Option Step) :
    (jump R X s step allowSkip resumeFrom).cc.c.ps.s.pt = s.cc.c.ps.s.pt := by
  unfold jump
  dsimp only
  rw [PTFixed.settleC_pt]
  refine (enterJump_pt R X s _ allowSkip _).trans ?_
  unfold jumpState
  split <;> exact prepare_pt (rulesC s R) s.cc

theorem end_turn_pt (R : Rules) (X : RCtx) (s : FC) :
    (endTurn R X s).cc.c.ps.s.pt = s.cc.c.ps.s.pt := jump_pt R X _ .cleanup false none

theorem end_combat_pt (R : Rules) (X : RCtx) (s : FC) :
    (endCombat R X s).cc.c.ps.s.pt = s.cc.c.ps.s.pt := by
  unfold endCombat
  split
  · exact (jump_pt R X (preparedCombatExit s).1 (preparedCombatExit s).2.1 true (preparedCombatExit s).2.2).trans (combatExit_pt s)
  · rfl

theorem end_turn_enters_cleanup (R : Rules) (X : RCtx) (s : FC) :
    (endTurn R X s).pos.step = .cleanup := rfl

theorem combat_ends_in_main (R : Rules) (X : RCtx) (s : FC)
    (combat : PhaseOrder.isCombat s.pos.step = true) (ordinary : AfterPhaseStep.combatSuccessor s = none) :
    (endCombat R X s).pos.step = .main2 := by
  simp [endCombat, combat, preparedCombatExit, ordinary, jump, jumpPosition]

theorem combat_ends_in_extra_phase (R : Rules) (X : RCtx) (s : FC)
    (combat : PhaseOrder.isCombat s.pos.step = true) (next : AfterPhaseStep.CombatSuccessor)
    (scheduled : AfterPhaseStep.combatSuccessor s = some next) (sameTurn : next.resumeFrom = none) :
    (endCombat R X s).pos.step = next.step := by
  simp [endCombat, combat, preparedCombatExit, scheduled, jump, jumpPosition, sameTurn]

/-- A queued phase entered within the current turn retains its history. -/
theorem combat_extra_phase_keeps_turn_history (R : Rules) (X : RCtx) (s : FC)
    (combat : PhaseOrder.isCombat s.pos.step = true) (next : AfterPhaseStep.CombatSuccessor)
    (scheduled : AfterPhaseStep.combatSuccessor s = some next) (sameTurn : next.resumeFrom = none) :
    let result := endCombat R X s
    result.pos.turn = s.pos.turn ∧ result.turnNo = s.turnNo ∧
      result.casts = s.casts ∧ result.acts = s.acts := by
  simp [endCombat, combat, preparedCombatExit, scheduled, jump, jumpPosition, sameTurn]

/-- Ending the last added combat after cleanup begins the new turn and
resets the prior turn's spell and activation counts. -/
theorem combat_resumes_next_turn (R : Rules) (X : RCtx) (s : FC)
    (combat : PhaseOrder.isCombat s.pos.step = true) (next : AfterPhaseStep.CombatSuccessor)
    (scheduled : AfterPhaseStep.combatSuccessor s = some next)
    (afterCleanup : next.resumeFrom = some .cleanup) :
    let result := endCombat R X s
    result.pos.step = .untap ∧ result.pos.turn = s.pos.turn + 1 ∧
      result.turnNo = s.turnNo + 1 ∧ result.casts = 0 ∧ result.acts = [] := by
  simp [endCombat, combat, preparedCombatExit, scheduled, jump, jumpPosition, afterCleanup,
    advanceG, advance, Step.next]

/-- A skipped extra phase keeps the waiting triggers and emits no new
events during the jump out of combat. -/
theorem skipped_extra_phase_waits (R : Rules) (X : RCtx) (s : FC)
    (combat : PhaseOrder.isCombat s.pos.step = true) (next : AfterPhaseStep.CombatSuccessor)
    (scheduled : AfterPhaseStep.combatSuccessor s = some next) (sameTurn : next.resumeFrom = none)
    (skipped : R.skips { s.pos with step := next.step } = true) :
    let ready := (preparedCombatExit s).1
    let state := prepare (rulesC ready R) ready.cc
    let result := endCombat R X s
    result.cc.c.ps.stepDone = true ∧ result.cc.c.ps.s.pend = state.c.ps.s.pend ∧
      result.cc.c.ps.s.g.evs = state.c.ps.s.g.evs := by
  simp [endCombat, combat, preparedCombatExit, scheduled, jump, enterJump, skipCombatExitStep,
    skipped, settleC, ReplGame.skipWb, jumpPosition, sameTurn, jumpState, withXqT, fsOf]

theorem cannot_end_combat_outside_combat (R : Rules) (X : RCtx) (s : FC)
    (outside : PhaseOrder.isCombat s.pos.step = false) : endCombat R X s = s := by
  simp [endCombat, outside]

end CR.EndPhase
