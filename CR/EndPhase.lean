import CR.GameValidAll
import CR.PhaseOrder

/-! # 725.1–2: the stack and state-based actions when an effect ends a phase -/

namespace CR.EndPhase
open CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll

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
    eActivationX := [], eCrewMembers := [], spellCopies := [], ann := moved.plog.length }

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

private theorem exile_step_inv (c : CS) (id : Nat) (valid : Inv c) :
    Inv { c with ps.s := leaveStack c.ps.s id .exile } := by
  let s := c.ps.s
  obtain ⟨shape, window⟩ := leave_inv s id .exile (by decide) (by decide) valid.1 valid.2.1
  refine ⟨shape, window, ?_⟩
  intro o present token
  obtain ⟨ext, extEq⟩ := leaveStack_eq s id .exile
  change o ∈ (leaveStack s id .exile).g.objs at present
  rw [extEq] at present
  unfold leaveRaw moveStackObj at present
  split at present
  · exact valid.2.2 o present token
  · rename_i card found
    simp only [StickerClock.renewSelected_objs, List.mem_append, List.mem_filter,
      List.mem_singleton, bne_iff_ne, ne_eq] at present
    rcases present with ⟨retained, _⟩ | rfl
    · exact valid.2.2 o retained token
    · have prior := List.mem_of_find?_eq_some found
      have zone := List.find?_some found
      simp only [Bool.and_eq_true, beq_iff_eq] at zone
      have wasCard := (valid.2.1.2.1 card prior).1 zone.2
      simp [wasCard] at token
      exact .inl token.2

private theorem exile_steps_inv (ids : List Nat) (c : CS) (valid : Inv c) :
    Inv { c with ps.s := ids.foldl (fun state id => leaveStack state id .exile) c.ps.s } := by
  induction ids generalizing c with
  | nil => exact valid
  | cons id rest ih => exact ih { c with ps.s := leaveStack c.ps.s id .exile } (exile_step_inv c id valid)

theorem exile_stack_inv (c : CS) (valid : Inv c) : Inv { c with ps.s := exileStack c.ps.s } := by
  have moved := exile_steps_inv (stackObjects c.ps.s) c valid
  exact ⟨moved.1, ⟨by simp [Valid₄, exileStack], moved.2.1.2.1, by simp [exileStack]⟩, moved.2.2⟩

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

theorem prepare_inv (R : Rules) (s : CC) (valid : Inv s.c) :
    Inv (prepare R s).c ∧ Valid₆ (prepare R s).c.ps.s := by
  let cleared := { s with c.ps.s := exileStack s.c.ps.s }
  let queued := trigC R.abil R.tmore R.tonce s.c.ps.s.g cleared
  have queuedOK := trigC_ok R.abil R.tmore R.tonce s.c.ps.s.g cleared
    (exile_stack_inv s.c valid) (fun o present stack => False.elim (no_stack_objects_after_exile _ o present stack))
  let system := (wsys R.abil).toSBASys
  let stabilized := sbaFix system queued.c.ps.s
  change (Valid12 stabilized.g ∧ WinOK stabilized ∧ TokensOnBf stabilized.g) ∧ Valid₆ stabilized
  have shape := sbaFix_pres system (fun state => Valid12 state.g)
    (fun state => wstepL_pres R.abil (fun state => Valid12 state.g)
      (fun state => setPT_valid state.pt state.g)
      (fun state => setTY_valid state.tyOf state.ty state.g) (wstep_valid R.abil) state)
    _ queuedOK.1.1
  have waits := sbaFix_pres system WinOK
    (fun state => wstepL_pres R.abil WinOK (fun state => setPT_ok state.pt state)
      (fun state => setTY_ok state.tyOf state.ty state) (wstep_ok R.abil) state)
    _ queuedOK.1.2.1
  have objects := sbaFix_pres system Valid₆
    (fun state => wstepL_pres R.abil Valid₆ (fun state => setPT_v6 state.pt state)
      (fun state => setTY_v6 state.tyOf state.ty state) (wstep_v6 R.abil) state)
    _ queuedOK.2
  have tokens := window_tokens R.abil R.table.n s.c.ps.active queued.c.ps.s
  change TokensOnBf (lay stabilized.tyOf stabilized.ty stabilized.pt stabilized.g) at tokens
  have sameTokens : stabilized.g.objs.map zt =
      (lay stabilized.tyOf stabilized.ty stabilized.pt stabilized.g).objs.map zt := by
    simp only [lay, setPT, setTY, List.map_map]
    apply List.map_congr_left
    intro o _
    rfl
  exact ⟨⟨shape, waits, tokens_zt _ _ sameTokens tokens⟩, objects⟩

/-- Advance directly to the requested step, without entering the steps
that were skipped. In cleanup, excess cards must be discarded before
the ordinary cleanup priority check. -/
private def jump (R : Rules) (X : RCtx) (s : FC) (step : Step) : FC :=
  let p := { s.pos with step }
  let ready := prepare (rulesC s R) s.cc
  let old := { s with cc := ready }
  let previous := if PhaseOrder.isCombat s.pos.step then { s.pos with step := .endCombat } else s.pos
  let state := withXqT (if step = .cleanup then [] else ready.c.ps.s.g.xq)
    R.table.n p { fsOf old with pos := previous }
  let entered := entW R (skipX R s X) p state
  let again := step == .cleanup && cleanupActs entered
  let ps : PS := {
    s := entered, active := p.active, holder := p.active, passes := 0,
    stepDone := step == .cleanup && (!again || turnOverMax R entered.g p.active) }
  let c := settleC R { ready.c with ps, pools := emptyPoolsK (fun _ => 0) ready.c.pools, fireK := fun _ => 0 }
  { s with pos := p, again, cc := { c, prot := ready.prot, joined := c.ps.s.g.joinAtk.length } }

def endTurn (R : Rules) (X : RCtx) (s : FC) : FC :=
  jump R X s .cleanup

def endCombat (R : Rules) (X : RCtx) (s : FC) : FC :=
  if PhaseOrder.isCombat s.pos.step then jump R X s .main2 else s

private theorem jump_ok (R : Rules) (X : RCtx) (s : FC) (step : Step) (valid : Inv s.cc.c) :
    FCOK (jump R X s step) := by
  let p := { s.pos with step }
  let ready := prepare (rulesC s R) s.cc
  let previous := if PhaseOrder.isCombat s.pos.step then { s.pos with step := .endCombat } else s.pos
  let state := withXqT (if step = .cleanup then [] else ready.c.ps.s.g.xq)
    R.table.n p { fsOf { s with cc := ready } with pos := previous }
  let before : CS := { ready.c with ps.s := state }
  have stable := prepare_inv (rulesC s R) s.cc valid
  have entered := entW_ok R (skipX R s X) p before stable.1 stable.2
  let w := entW R (skipX R s X) p state
  let again := step == .cleanup && cleanupActs w
  let c : CS := { ready.c with
    ps := {
      s := w, active := p.active, holder := p.active, passes := 0,
      stepDone := step == .cleanup && (!again || turnOverMax R w.g p.active) }
    pools := emptyPoolsK (fun _ => 0) ready.c.pools
    fireK := fun _ => 0 }
  have good := settleC_ok R c entered.1 entered.2
  exact ⟨good.1, good.2, by simp [jump, CombatOK]⟩

theorem end_turn_valid (R : Rules) (X : RCtx) (s : FC) (valid : Inv s.cc.c) :
    FCOK (endTurn R X s) := jump_ok R X s .cleanup valid

theorem end_combat_valid (R : Rules) (X : RCtx) (s : FC) (valid : FCOK s) :
    FCOK (endCombat R X s) := by
  unfold endCombat
  split
  · exact jump_ok R X s .main2 valid.1
  · exact valid

private theorem jump_settled (R : Rules) (X : RCtx) (s : FC) (step : Step) :
    Settled (jump R X s step) := by
  have closed (c : CS) : (settleC R c).ps.stepDone = false →
      applies (settleC R c).ps.s.g = false ∧ (settleC R c).ps.s.pend = [] := by
    intro priority
    by_cases done : c.ps.stepDone = true
    · simp [settleC, done] at priority
    · exact settleC_settled R c (by simpa using done)
  exact closed _

theorem end_turn_priority_settled (R : Rules) (X : RCtx) (s : FC) :
    Settled (endTurn R X s) := jump_settled R X s .cleanup

theorem end_combat_priority_settled (R : Rules) (X : RCtx) (s : FC) (valid : Settled s) :
    Settled (endCombat R X s) := by
  unfold endCombat
  split
  · exact jump_settled R X s .main2
  · exact valid

theorem end_turn_enters_cleanup (R : Rules) (X : RCtx) (s : FC) :
    (endTurn R X s).pos.step = .cleanup := rfl

theorem combat_ends_in_main (R : Rules) (X : RCtx) (s : FC)
    (combat : PhaseOrder.isCombat s.pos.step = true) :
    (endCombat R X s).pos.step = .main2 := by
  simp [endCombat, combat, jump]

theorem cannot_end_combat_outside_combat (R : Rules) (X : RCtx) (s : FC)
    (outside : PhaseOrder.isCombat s.pos.step = false) : endCombat R X s = s := by
  simp [endCombat, outside]

end CR.EndPhase
