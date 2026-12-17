import CR.AfterPhaseStep
import CR.GameMain
import CR.EndPhase
import CR.GameLeaveAll

/-! # 725: resolving an effect whose final instruction ends a turn or combat -/

namespace CR.EndPhaseResolution
open CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK

inductive Ending where
  | turn
  | combat
deriving DecidableEq

def requestTag : Nat := 171

/-- An applicable phase-ending instruction ends the current resolution. -/
def request (kind : Ending) : EffI :=
  .book (fun g => CR.Ext.emit g requestTag [if kind = .turn then 0 else 1])
    (fun _ => ⟨rfl, Nat.le_refl _, rfl, rfl, rfl⟩)

private def requestOf (combat : Bool) (events : List Event) : Option Ending :=
  events.findSome? fun
    | .ext tag [0] => if tag == requestTag then some .turn else none
    | .ext tag [1] => if tag == requestTag && combat then some .combat else none
    | _ => none

/-- Later instructions are skipped only when this resolution has made an
applicable phase-ending request. Previous resolutions' requests are ignored. -/
private def continueUnlessEnding (combat : Bool) (start : Nat) (later : EffI) : EffI :=
  .look (fun g => if (requestOf combat (g.evs.drop start)).isSome then 1 else 0) fun ended =>
    if ended = 1 then .prims 0 [] else later

theorem instructions_after_request_skipped (combat : Bool) (start : Nat) (later : EffI) (g : Game)
    (ending : (requestOf combat (g.evs.drop start)).isSome = true) :
    (continueUnlessEnding combat start later).run g = g := by
  simp [continueUnlessEnding, EffI.run, ending, runPrims]

private def stopOnEnding (combat : Bool) : EffI → EffI
  | .seq first later =>
    .look (·.evs.length) fun start =>
      .seq (stopOnEnding combat first) (continueUnlessEnding combat start (stopOnEnding combat later))
  | .bind first later =>
    .look (·.evs.length) fun start =>
      .bind (stopOnEnding combat first) fun id => continueUnlessEnding combat start (stopOnEnding combat (later id))
  | .under effect owner => .under (stopOnEnding combat effect) owner
  | .choose player key may fallback count feasible options =>
    .choose player key may fallback count feasible fun choice => stopOnEnding combat (options choice)
  | .look read next => .look read fun value => stopOnEnding combat (next value)
  | .lookToken read next => .lookToken read fun value => stopOnEnding combat (next value)
  | effect => effect

private theorem continueUnlessEnding_seatOK {n : Nat} (combat : Bool) (start : Nat) (later : EffI)
    (safe : later.seatOK n) : (continueUnlessEnding combat start later).seatOK n := by
  intro ended
  change (if ended = 1 then EffI.prims 0 [] else later).seatOK n
  split
  · trivial
  · exact safe

private theorem stopOnEnding_seatOK {n : Nat} (combat : Bool) :
    ∀ effect, effect.seatOK n → (stopOnEnding combat effect).seatOK n
  | .seq a b, safe => fun start =>
    ⟨stopOnEnding_seatOK combat a safe.1, continueUnlessEnding_seatOK combat start _
      (stopOnEnding_seatOK combat b safe.2)⟩
  | .bind a k, safe => fun start =>
    ⟨stopOnEnding_seatOK combat a safe.1, fun id => continueUnlessEnding_seatOK combat start _
      (stopOnEnding_seatOK combat (k id) (safe.2 id))⟩
  | .under effect owner, safe => ⟨stopOnEnding_seatOK combat effect safe.1, safe.2⟩
  | .choose _ _ _ _ _ _ opts, safe => fun choice => stopOnEnding_seatOK combat (opts choice) (safe choice)
  | .look _ next, safe => fun value => stopOnEnding_seatOK combat (next value) (safe value)
  | .lookToken read next, safe => fun g => stopOnEnding_seatOK combat (next (read g)) (safe g)
  | .prims .., safe | .primsK .., safe | .leave .., safe | .token .., safe
  | .tokenOf .., safe | .first .., safe | .move .., safe | .tap .., safe
  | .control .., safe | .animate .., safe | .typeC .., safe | .fromOut .., safe
  | .joinAtk .., safe | .desig .., safe | .book .., safe | .gen .., safe
  | .lose .., safe | .delay .., safe | .attach .., safe | .attachP .., safe
  | .putOnto .., safe | .putOntoC .., safe | .destroy .., safe | .sacrifice .., safe
  | .bottom .., safe | .arrange .., safe | .emblem .., safe | .prepareCopy .., safe | .offerCopy .., safe | .draw .., safe => safe

/-- Update the resolving ability's target and controller data just as at
normal resolution. Leave its spell object on the stack for the exile. -/
private def beforeExile (R : Rules)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (s : FC)
    (entry : Nat × Nat) (rest : List (Nat × Nat)) : Option CC :=
  let popped := { s.cc.c.ps.s with stack := rest }
  let targets := tgtE popped (tgtC s tgt)
  if !isWard entry && ((targets entry).isEmpty || (targets entry).any (legalG legal popped.g entry.1)) then
    let prepared := if isSpell entry then popped else curSet entry (targets entry) legal popped
    let table := fun x => (stopOnEnding (PhaseOrder.isCombat s.pos.step) (effLoop s R x), (none : Option Nat), (none : Option Nat))
    let effect := maskTbl (refTbl popped.g table) targets (legalG legal popped.g entry.1)
    let resolved := sxoRun (effOf (fun key => (effect key).1) entry prepared)
    some { s.cc with c.ps.s := resolved }
  else none

/-- A phase-ending request can take effect only on the pass that actually
resolves the top stack entry. An inapplicable combat-ending request leaves
the caller to resolve the spell or ability normally. -/
def endOnPass (R : Rules)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx)
    (s : FC) : Option FC := do
  let ps := s.cc.c.ps
  if ps.stepDone || decide (passesAfterInput R.table.n ps < passLimit R.table.n ps.s.g) then none else
    let entry :: rest := ps.s.stack | none
    let result ← beforeExile R tgt legal s entry rest
    let kind ← requestOf (PhaseOrder.isCombat s.pos.step) (result.c.ps.s.g.evs.drop ps.s.g.evs.length)
    let queued := trigC R.abil R.tmore R.tonce ps.s.g result
    let ending := { s with cc := queued }
    match kind with
    | .turn => some (EndPhase.endTurn R X ending)
    | .combat => if PhaseOrder.isCombat s.pos.step then some (EndPhase.endCombat R X ending) else none

private theorem beforeExile_typed (R tgt legal) (s : FC) (entry : Nat × Nat)
    (rest : List (Nat × Nat)) (cc : CC) (stack : s.cc.c.ps.s.stack = entry :: rest)
    (valid : T2 s.cc.c.ps.s) (done : beforeExile R tgt legal s entry rest = some cc) :
    T2 cc.c.ps.s := by
  let popped := { s.cc.c.ps.s with stack := rest }
  have typed : T2 popped := ⟨valid.1, ⟨fun key present spell =>
    valid.2.1 key (stack ▸ List.mem_cons_of_mem entry present) spell, valid.2.2⟩⟩
  unfold beforeExile at done
  dsimp only at done
  split at done
  · cases done
    apply sxoRun_T2
    apply effOf_T2
    split <;> exact typed
  · contradiction

theorem end_on_pass_ok (R tgt legal X) (s ended : FC)
    (valid : T2 s.cc.c.ps.s) (active : s.pos.active < R.table.n)
    (done : endOnPass R tgt legal X s = some ended) :
    FCOK ended ∧ FCPrio R.table.n ended ∧ Settled ended := by
  unfold endOnPass at done
  dsimp only at done
  split at done
  · contradiction
  · split at done
    · rename_i entry rest stack
      obtain ⟨result, effect, done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨kind, _, done⟩ := Option.bind_eq_some_iff.mp done
      let queued := trigC R.abil R.tmore R.tonce s.cc.c.ps.s.g result
      let ending := { s with cc := queued }
      have typed : T2 ending.cc.c.ps.s :=
        trigC_T2 R.abil R.tmore R.tonce s.cc.c.ps.s.g result (beforeExile_typed R tgt legal s entry rest result stack valid effect)
      cases kind with
      | turn =>
        change some (EndPhase.endTurn R X ending) = some ended at done
        cases done
        exact ⟨EndPhase.end_turn_valid R X ending typed, EndPhase.end_turn_prio R X ending active,
          EndPhase.end_turn_priority_settled R X ending⟩
      | combat =>
        change (if PhaseOrder.isCombat s.pos.step then some (EndPhase.endCombat R X ending) else none) =
          some ended at done
        split at done
        · rename_i combat
          cases done
          refine ⟨EndPhase.end_combat_valid_in_combat R X ending typed combat,
            EndPhase.end_combat_prio R X ending active combat, ?_⟩
          exact EndPhase.end_combat_settled_in_combat R X ending combat
        · contradiction
    · contradiction

private theorem beforeExile_seats {n : Nat} (R tgt legal) (s : FC) (entry : Nat × Nat)
    (rest : List (Nat × Nat)) (cc : CC) (hR : RulesOK n R)
    (seated : Seats n s.cc.c.ps.s.g) (done : beforeExile R tgt legal s entry rest = some cc) :
    Seats n cc.c.ps.s.g := by
  unfold beforeExile at done
  dsimp only at done
  split at done
  · cases done
    apply sxoRun_seats
    apply EffI.run_seats
    ·
      apply EffI.mask_seatOK
      unfold refTbl
      split
      · trivial
      · exact EffI.mask_seatOK _ _ _ (stopOnEnding_seatOK _ _ ((rulesC_ok s R hR).1 entry))
    · split <;> exact seated
  · contradiction

private theorem end_on_pass_seats {n : Nat} (R tgt legal X) (s ended : FC)
    (hR : RulesOK n R) (hX : RCtxOK n X) (seated : Seats n s.cc.c.ps.s.g)
    (done : endOnPass R tgt legal X s = some ended) :
    Seats n ended.cc.c.ps.s.g := by
  unfold endOnPass at done
  dsimp only at done
  split at done
  · contradiction
  · split at done
    · rename_i entry rest stack
      obtain ⟨result, effect, done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨kind, _, done⟩ := Option.bind_eq_some_iff.mp done
      let ending := { s with cc := trigC R.abil R.tmore R.tonce s.cc.c.ps.s.g result }
      have ready : Seats n ending.cc.c.ps.s.g := seats_objs
        (trigC_objs R.abil R.tmore R.tonce s.cc.c.ps.s.g result)
        (beforeExile_seats R tgt legal s entry rest result hR seated effect)
      cases kind with
      | turn =>
        change some (EndPhase.endTurn R X ending) = some ended at done
        cases done
        exact EndPhase.end_turn_seats R X hX ending ready
      | combat =>
        change (if PhaseOrder.isCombat s.pos.step then some (EndPhase.endCombat R X ending) else none) =
          some ended at done
        split at done
        · cases done
          exact EndPhase.end_combat_seats R X hX ending ready
        · contradiction
    · contradiction

private theorem beforeExile_pt (R tgt legal) (s : FC) (entry : Nat × Nat)
    (rest : List (Nat × Nat)) (cc : CC) (done : beforeExile R tgt legal s entry rest = some cc) :
    cc.c.ps.s.pt = s.cc.c.ps.s.pt := by
  unfold beforeExile at done
  dsimp only at done
  split at done
  · cases done
    rw [PTFixed.sxoRun_pt, PTFixed.effOf_pt]
    split <;> rfl
  · contradiction

private theorem end_on_pass_pt (R tgt legal X) (s ended : FC)
    (done : endOnPass R tgt legal X s = some ended) :
    ended.cc.c.ps.s.pt = s.cc.c.ps.s.pt := by
  unfold endOnPass at done
  dsimp only at done
  split at done
  · contradiction
  · split at done
    · rename_i entry rest stack
      obtain ⟨result, effect, done⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨kind, _, done⟩ := Option.bind_eq_some_iff.mp done
      let ending := { s with cc := trigC R.abil R.tmore R.tonce s.cc.c.ps.s.g result }
      have ready : ending.cc.c.ps.s.pt = s.cc.c.ps.s.pt :=
        beforeExile_pt R tgt legal s entry rest result effect
      cases kind with
      | turn =>
        change some (EndPhase.endTurn R X ending) = some ended at done
        cases done
        exact (EndPhase.end_turn_pt R X ending).trans ready
      | combat =>
        change (if PhaseOrder.isCombat s.pos.step then some (EndPhase.endCombat R X ending) else none) =
          some ended at done
        split at done
        · cases done
          exact (EndPhase.end_combat_pt R X ending).trans ready
        · contradiction
    · contradiction

private def isPass : FIn → Bool
  | .m .pass _ => true
  | _ => false

/-- 508.8: leaving combat later does not undo an earlier attack or
a creature's entry onto the battlefield attacking. -/
def combatHadAttacker (combat : CC) : Bool :=
  !combat.atk.isEmpty || !combat.retiredDef.isEmpty

theorem combatHadAttacker_of_removed (before after : CC) (attacker : Nat)
    (attacking : attacker ∈ before.atk) (removed : attacker ∉ after.atk) :
    combatHadAttacker { after with retiredDef := rememberDefenders before after } = true := by
  have current := rememberDefenders_removed before after attacker attacking removed
  cases entries : rememberDefenders before after with
  | nil => simp [entries] at current
  | cons first rest => simp [combatHadAttacker]

private def attackForAdvance (fallback : Bool) (s : FC) : Bool :=
  if s.pos.step = .attackers then combatHadAttacker s.cc else fallback

/-- The resolution-aware loop uses the usual input processing for every
input without a phase-ending outcome. -/
private def phaseStep (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx)
    (attacked : Bool) (s : FC) (input : FIn) : FC :=
  let actual := attackForAdvance attacked s
  if !gameOver R.table.n s && !needProt s && !waitF s && (out s || isPass input) then
    match endOnPass R tgt legal X s with
    | some ended => annFC R ctr cpy dest tgt legal X (purgeFC R (dnFC X ended))
    | none => lstep R ctr cpy dest tgt legal X actual (AfterPhaseStep.prepare R actual s) input
  else lstep R ctr cpy dest tgt legal X actual (AfterPhaseStep.prepare R actual s) input

private theorem phaseStep_ok (R ctr cpy dest tgt legal X attacked) (s : FC) (input : FIn)
    (valid : FCOK s) (priority : FCPrio R.table.n s) (settled : Settled s) :
    let next := phaseStep R ctr cpy dest tgt legal X attacked s input
    FCOK next ∧ FCPrio R.table.n next ∧ Settled next := by
  let actual := attackForAdvance attacked s
  have ready := AfterPhaseStep.prepare_ok R actual s valid priority settled
  unfold phaseStep
  dsimp only
  split
  · split
    · rename_i ended done
      have endOK := end_on_pass_ok R tgt legal X s ended
        ⟨valid.1.1, valid.1.2.1⟩ priority.2 done
      have transformed := dnFC_all _ X ended endOK.1 endOK.2.1
      have purged := purgeFC_all R _ transformed.1 transformed.2
      exact annFC_all R ctr cpy dest tgt legal X _ purged.1 purged.2.1 purged.2.2
    · exact lstep_all R ctr cpy dest tgt legal X (attackForAdvance attacked s) _ input ready.1 ready.2.1 ready.2.2
  · exact lstep_all R ctr cpy dest tgt legal X (attackForAdvance attacked s) _ input ready.1 ready.2.1 ready.2.2

private theorem phaseStep_seats {n : Nat} (R ctr cpy dest tgt legal X attacked) (s : FC) (input : FIn)
    (hR : RulesOK n R) (hX : RCtxOK n X) (seated : Seats n s.cc.c.ps.s.g) :
    Seats n (phaseStep R ctr cpy dest tgt legal X attacked s input).cc.c.ps.s.g := by
  unfold phaseStep
  dsimp only
  split
  · split
    · rename_i ended done
      exact annFC_seats R hR X hX ctr cpy dest tgt legal _ (purgeFC_seats R _ (dnFC_seats X ended
        (end_on_pass_seats R tgt legal X s ended hR hX seated done)))
    · exact lstep_seats R hR X hX ctr cpy dest tgt legal (attackForAdvance attacked s) _ input (AfterPhaseStep.prepare_seats R (attackForAdvance attacked s) s seated)
  · exact lstep_seats R hR X hX ctr cpy dest tgt legal (attackForAdvance attacked s) _ input (AfterPhaseStep.prepare_seats R (attackForAdvance attacked s) s seated)

private theorem phaseStep_pt (R ctr cpy dest tgt legal X attacked) (s : FC) (input : FIn) :
    (phaseStep R ctr cpy dest tgt legal X attacked s input).cc.c.ps.s.pt = s.cc.c.ps.s.pt := by
  unfold phaseStep
  dsimp only
  split
  · split
    · rename_i ended done
      rw [PTFixed.annFC_pt, PTFixed.purgeFC_pt, PTFixed.dnFC_pt]
      exact end_on_pass_pt R tgt legal X s ended done
    · exact (PTFixed.lstep_pt R X ctr cpy dest tgt legal (attackForAdvance attacked s) _ input).trans (AfterPhaseStep.prepare_pt R (attackForAdvance attacked s) s)
  · exact (PTFixed.lstep_pt R X ctr cpy dest tgt legal (attackForAdvance attacked s) _ input).trans (AfterPhaseStep.prepare_pt R (attackForAdvance attacked s) s)

/-- After first-strike priority closes, the next mandatory action is
the regular combat damage assignment. -/
def regularDamageWindow (s : FC) : Bool :=
  s.pos.step == .damage && s.cc.stage == 1

def skipsRegularDamage (R : Rules) (s : FC) : Bool :=
  let game := s.cc.c.ps.s.g
  R.skips s.pos || (skipTeammates game s.pos.active).any (fun seat => R.skips { s.pos with active := seat }) ||
    (skipReplacement game s.pos).isSome

private def skipRegularDamage (s : FC) : FC :=
  let c := s.cc.c
  let retained := keepK true c
  let game := ReplGame.skipWb c.ps.s.g (skipWriteSeat c.ps.s.g s.pos) s.pos.step
  { s with
    cc.stage := 2
    cc.c.ps.s.g := game
    cc.c.pools := emptyPoolsK retained c.pools
    cc.c.fireK := retained }

private def regularDamageStart (R : Rules) (s : FC) : FC :=
  let opened := { s.cc.c with
    ps.stepDone := false, ps.active := s.pos.active, ps.holder := s.pos.active, ps.passes := 0 }
  { s with cc := prune { s.cc with c := settleC R opened } }

private theorem regularDamageStart_ok (R : Rules) (s : FC) (h : FCOK s)
    (prio : FCPrio R.table.n s) :
    FCOK (regularDamageStart R s) ∧ FCPrio R.table.n (regularDamageStart R s) ∧
      Settled (regularDamageStart R s) := by
  let opened : CS := { s.cc.c with
    ps.stepDone := false, ps.active := s.pos.active, ps.holder := s.pos.active, ps.passes := 0 }
  have typed := settleC_ok R opened h.1 h.2.1
  have active := prio.2
  have passes : 0 < R.table.n := Nat.zero_lt_of_lt active
  have priority : PrioOK R.table.n opened := ⟨active, active, passes⟩
  exact ⟨⟨typed.1, typed.2, prune_ok _⟩, ⟨settleC_prio R opened priority, active⟩,
    fun _ => settleC_settled R opened rfl⟩

/-- Begin a new damage step and collect its beginning triggers.
Those triggers wait until after the turn-based damage action. -/
private def regularDamageEntry (R : Rules) (X : RCtx) (s : FC) : FC :=
  let c := s.cc.c
  let retained := keepK true c
  let ready := { c with
    ps := { c.ps with
      s := entW R X s.pos c.ps.s
      stepDone := false
      active := s.pos.active
      holder := s.pos.active
      passes := 0 }
    pools := emptyPoolsK retained c.pools
    fireK := retained }
  { s with cc := prune { s.cc with c := ready } }

theorem regular_damage_records_begin (R : Rules) (X : RCtx) (s : FC)
    (damageStep : s.pos.step = .damage) :
    Event.begin (stepCode .damage) s.pos.active ∈ (regularDamageEntry R X s).cc.c.ps.s.g.evs := by
  simp [regularDamageEntry, prune, entW, queueStateTriggers, begT, damageStep]

private theorem regularDamageEntry_ok (R : Rules) (X : RCtx) (s : FC)
    (valid : FCOK s) (priority : FCPrio R.table.n s) :
    FCOK (regularDamageEntry R X s) ∧ FCPrio R.table.n (regularDamageEntry R X s) := by
  have entered := entW_ok R X s.pos s.cc.c valid.1 valid.2.1
  exact ⟨⟨entered.1, entered.2, prune_ok _⟩,
    ⟨⟨priority.2, priority.2, Nat.zero_lt_of_lt priority.2⟩, priority.2⟩⟩

private def dealRegularDamage (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx)
    (s : FC) (assignments : List (Nat × Tgt × Nat)) : FC :=
  let move := CMove.fight ((s.pos.active + 1) % R.table.n) assignments
  let dealt := { s with cc := fcAct (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active move s.cc }
  annFC R ctr cpy dest tgt legal X (purgeFC R (dnFC X dealt))

private theorem dealRegularDamage_ok (R ctr cpy dest tgt legal X) (s : FC) (assignments)
    (valid : FCOK s) (priority : FCPrio R.table.n s) :
    let next := dealRegularDamage R ctr cpy dest tgt legal X s assignments
    FCOK next ∧ FCPrio R.table.n next ∧ Settled next := by
  unfold dealRegularDamage
  dsimp only
  have dealt := fcAct_fcok ctr cpy dest legal X s.pos.active s valid (rulesC s R) (tgtC s tgt)
    (.fight ((s.pos.active + 1) % R.table.n) assignments)
  have prio := fcAct_prio (rulesC s R) ctr cpy dest (tgtC s tgt) legal X s.pos.active
    (.fight ((s.pos.active + 1) % R.table.n) assignments) s.cc priority.1
  have synced := dnFC_all _ X _ dealt ⟨prio, priority.2⟩
  have purged := purgeFC_all R _ synced.1 synced.2
  exact annFC_all R ctr cpy dest tgt legal X _ purged.1 purged.2.1 purged.2.2

private theorem dealRegularDamage_seats {n : Nat} (R ctr cpy dest tgt legal X) (s : FC)
    (assignments) (hR : RulesOK n R) (hX : RCtxOK n X) (seated : Seats n s.cc.c.ps.s.g) :
    Seats n (dealRegularDamage R ctr cpy dest tgt legal X s assignments).cc.c.ps.s.g := by
  exact annFC_seats R hR X hX ctr cpy dest tgt legal _ (purgeFC_seats R _ (dnFC_seats X _
    (fcAct_seats (rulesC s R) (rulesC_ok s R hR) X hX ctr cpy dest _ legal _ _ s.cc seated)))

private theorem dealRegularDamage_pt (R ctr cpy dest tgt legal X) (s : FC) (assignments) :
    (dealRegularDamage R ctr cpy dest tgt legal X s assignments).cc.c.ps.s.pt = s.cc.c.ps.s.pt := by
  unfold dealRegularDamage
  dsimp only
  rw [PTFixed.annFC_pt, PTFixed.purgeFC_pt, PTFixed.dnFC_pt]
  exact fcAct_rel (fun before after => after.pt = before.pt) (fun h₂ h₁ => h₂.trans h₁)
    _ _ _ _ _ _ _ _ _ s.cc (PTFixed.cmove_pt _ X ctr cpy dest _ legal)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl)

private def ordinaryChoice : FIn → Bool
  | .concede _ | .protect _ _ _ => true
  | _ => false

/-- Keep the two damage steps separated by a full priority window. -/
def step (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx)
    (attacked : Bool) (s : FC) (input : FIn) : FC :=
  let run := phaseStep R ctr cpy dest tgt legal X attacked
  if regularDamageWindow s && !gameOver R.table.n s && !out s then
    if s.cc.c.ps.stepDone && !needProt s && !waitF s && skipsRegularDamage R s then
      skipRegularDamage s
    else match input with
    | .fight assignments =>
      if s.cc.c.ps.stepDone && !needProt s && !waitF s &&
          damageProposalOK s.cc assignments && damageAnnouncementsOK s.cc assignments then
        let ready := regularDamageEntry R X s
        if damageProposalOK ready.cc assignments && damageAnnouncementsOK ready.cc assignments then
          dealRegularDamage R ctr cpy dest tgt legal X ready assignments
        else s
      else s
    | other =>
      if s.cc.c.ps.stepDone then
        if ordinaryChoice other then
          let result := run (regularDamageStart R s) other
          { result with cc.c.ps.stepDone := true }
        else s
      else run s other
  else run s input

theorem regular_damage_waits_for_assignment (R ctr cpy dest tgt legal X attacked) (s : FC)
    (regular : regularDamageWindow s = true) (closed : s.cc.c.ps.stepDone = true)
    (ongoing : gameOver R.table.n s = false) (present : out s = false)
    (taken : skipsRegularDamage R s = false) :
    step R ctr cpy dest tgt legal X attacked s (.m .pass) = s := by
  simp [step, regular, closed, ongoing, present, taken, ordinaryChoice]

theorem regular_damage_waits_for_priority (R ctr cpy dest tgt legal X attacked) (s : FC) (assignments)
    (regular : regularDamageWindow s = true) (openPriority : s.cc.c.ps.stepDone = false)
    (ongoing : gameOver R.table.n s = false) (present : out s = false) :
    step R ctr cpy dest tgt legal X attacked s (.fight assignments) = s := by
  simp [step, regular, openPriority, ongoing, present]

theorem skipped_regular_damage_has_no_begin_event (R ctr cpy dest tgt legal X attacked)
    (s : FC) (input : FIn) (regular : regularDamageWindow s = true)
    (closed : s.cc.c.ps.stepDone = true) (ongoing : gameOver R.table.n s = false)
    (present : out s = false) (protectorReady : needProt s = false) (castReady : waitF s = false)
    (skip : skipsRegularDamage R s = true) :
    let result := step R ctr cpy dest tgt legal X attacked s input
    result.cc.stage = 2 ∧ result.cc.c.ps.s.g.evs = s.cc.c.ps.s.g.evs := by
  simp [step, regular, closed, ongoing, present, protectorReady, castReady, skip, skipRegularDamage,
    ReplGame.skipWb]

theorem step_ok (R ctr cpy dest tgt legal X attacked) (s : FC) (input : FIn)
    (valid : FCOK s) (priority : FCPrio R.table.n s) (settled : Settled s) :
    let next := step R ctr cpy dest tgt legal X attacked s input
    FCOK next ∧ FCPrio R.table.n next ∧ Settled next := by
  have entered := regularDamageEntry_ok R X s valid priority
  have ready := regularDamageStart_ok R s valid priority
  have regular (i) := phaseStep_ok R ctr cpy dest tgt legal X attacked _ i ready.1 ready.2.1 ready.2.2
  have previous (i) := phaseStep_ok R ctr cpy dest tgt legal X attacked s i valid priority settled
  unfold step
  dsimp only
  split
  · split
    · rename_i skipped
      have closed : s.cc.c.ps.stepDone = true := by
        simp only [Bool.and_eq_true] at skipped
        exact skipped.1.1.1
      exact ⟨valid, priority, fun impossible => by
        change s.cc.c.ps.stepDone = false at impossible
        simp [closed] at impossible⟩
    · split
      · split
        · split
          · exact dealRegularDamage_ok R ctr cpy dest tgt legal X _ _ entered.1 entered.2
          · exact ⟨valid, priority, settled⟩
        · exact ⟨valid, priority, settled⟩
      · split
        · split
          · exact ⟨(regular _).1, (regular _).2.1, fun impossible => by cases impossible⟩
          · exact ⟨valid, priority, settled⟩
        · exact previous _
  · exact previous _

theorem step_seats {n : Nat} (R ctr cpy dest tgt legal X attacked) (s : FC) (input : FIn)
    (hR : RulesOK n R) (hX : RCtxOK n X) (seated : Seats n s.cc.c.ps.s.g) :
    Seats n (step R ctr cpy dest tgt legal X attacked s input).cc.c.ps.s.g := by
  have entered : Seats n (regularDamageEntry R X s).cc.c.ps.s.g := entW_seats R X hX _ _ seated
  have ready : Seats n (regularDamageStart R s).cc.c.ps.s.g := settleC_seats R _ seated
  have regular (i) := phaseStep_seats R ctr cpy dest tgt legal X attacked _ i hR hX ready
  have previous (i) := phaseStep_seats R ctr cpy dest tgt legal X attacked s i hR hX seated
  unfold step
  dsimp only
  split
  · split
    · exact seated
    · split
      · split
        · split
          · exact dealRegularDamage_seats R ctr cpy dest tgt legal X _ _ hR hX entered
          · exact seated
        · exact seated
      · split
        · split
          · exact regular _
          · exact seated
        · exact previous _
  · exact previous _

theorem step_pt (R ctr cpy dest tgt legal X attacked) (s : FC) (input : FIn) :
    (step R ctr cpy dest tgt legal X attacked s input).cc.c.ps.s.pt = s.cc.c.ps.s.pt := by
  have entered : (regularDamageEntry R X s).cc.c.ps.s.pt = s.cc.c.ps.s.pt := PTFixed.entW_pt R X _ _
  have ready : (regularDamageStart R s).cc.c.ps.s.pt = s.cc.c.ps.s.pt := PTFixed.settleC_pt R _
  have regular (i) := (phaseStep_pt R ctr cpy dest tgt legal X attacked _ i).trans ready
  have previous (i) := phaseStep_pt R ctr cpy dest tgt legal X attacked s i
  unfold step
  dsimp only
  split
  · split
    · rfl
    · split
      · split
        · split
          · exact (dealRegularDamage_pt R ctr cpy dest tgt legal X _ _).trans entered
          · rfl
        · rfl
      · split
        · split
          · exact regular _
          · rfl
        · exact previous _
  · exact previous _

private theorem fold_steps_ok (R ctr cpy dest tgt legal X attacked) (inputs : List FIn)
    (s : FC) (valid : FCOK s) (priority : FCPrio R.table.n s) (settled : Settled s) :
    let next := inputs.foldl (step R ctr cpy dest tgt legal X attacked) s
    FCOK next ∧ FCPrio R.table.n next ∧ Settled next := by
  induction inputs generalizing s with
  | nil => exact ⟨valid, priority, settled⟩
  | cons input remaining ih =>
    have next := step_ok R ctr cpy dest tgt legal X attacked s input valid priority settled
    exact ih _ next.1 next.2.1 next.2.2

def run (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx)
    (attacked : Bool) (inputs : List FIn) (s : FC) : FC :=
  inputs.foldl (step R ctr cpy dest tgt legal X attacked) s

theorem run_pt (R ctr cpy dest tgt legal X attacked) (inputs : List FIn) (s : FC) :
    (run R ctr cpy dest tgt legal X attacked inputs s).cc.c.ps.s.pt = s.cc.c.ps.s.pt := by
  induction inputs generalizing s with
  | nil => rfl
  | cons input remaining ih => exact (ih _).trans (step_pt R ctr cpy dest tgt legal X attacked s input)

private theorem fold_steps_seats {n : Nat} (R ctr cpy dest tgt legal X attacked) (inputs : List FIn)
    (s : FC) (hR : RulesOK n R) (hX : RCtxOK n X) (seated : Seats n s.cc.c.ps.s.g) :
    Seats n (inputs.foldl (step R ctr cpy dest tgt legal X attacked) s).cc.c.ps.s.g := by
  induction inputs generalizing s with
  | nil => exact seated
  | cons input remaining ih =>
    exact ih _ (step_seats R ctr cpy dest tgt legal X attacked s input hR hX seated)

theorem run_ok (R ctr cpy dest tgt legal X attacked) (inputs : List FIn)
    (s : FC) (hR : RulesOK R.table.n R) (hX : RCtxOK R.table.n X)
    (started : GameMain.GameOK R.table.n s) :
    GameMain.GameOK R.table.n (run R ctr cpy dest tgt legal X attacked inputs s) := by
  have flow := fold_steps_ok R ctr cpy dest tgt legal X attacked inputs _ started.1 started.2.1 started.2.2.1
  exact ⟨flow.1, flow.2.1, flow.2.2, fold_steps_seats R ctr cpy dest tgt legal X attacked inputs _ hR hX started.2.2.2⟩

theorem earlier_pass_cannot_end_phase (R tgt legal X) (s : FC)
    (more : passesAfterInput R.table.n s.cc.c.ps < passLimit R.table.n s.cc.c.ps.s.g) :
    endOnPass R tgt legal X s = none := by
  simp [endOnPass, more]

theorem no_priority_cannot_end_phase (R tgt legal X) (s : FC) (closed : s.cc.c.ps.stepDone = true) :
    endOnPass R tgt legal X s = none := by
  simp [endOnPass, closed]

end CR.EndPhaseResolution
