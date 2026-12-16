import CR.KwR109a
import CR.CostGate
import CR.Canon
import CR.CovW3_K02
import CR.MultiR102
import CR.EnterAttacking
import CR.DeclGate
import CR.NoBackInTime
import CR.CovW3_K05
import CR.CovR91
/-!
# W3 K02/K05: declaration triggers on the loop (508.1m, 508.2, 508.2b, 509.1i, 509.2a, 603.3)

The attack and block declaration moves log their declaration events (CMove.apply: logC of declEvs,
509.3/508.3); the input's first trigger round (fcAct = fcAgain (fcRound .. cc (annW (tchPrune (withEvs
(m.apply cc) ..))))) reads the log beyond the state before the move, so every declaration event is
seen by the trigger step, and what it triggers is on the stack when the round ends (CovW3_K05), before
the active player gets priority.
-/
namespace CR.CovW3_K02b
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.CovW3_K05

/-- Advancing into a step that resets combat retires all earlier
attack-target requests before the next combat can read them. -/
theorem phase_advance_retires_reselections (R ctr cpy dest tgt legal X a) (s : FC)
    (i : FIn) (done : s.cc.c.ps.stepDone = true) (unheld : holdC R s = false)
    (reset : let p := (advStepX R (skipX R s X) a (fsOf s)).pos
      (p.step = .attackers || p.step = .blockers || p.step = .damage || p.step = .endCombat) = false) :
    (fcstep R ctr cpy dest tgt legal X a s i).cc.joinedR = s.cc.c.ps.s.g.reatk.length := by
  simp only [fcstep, done, unheld, reset, Bool.false_eq_true, ite_false, ite_true]
  rfl

/-- A normal combat exit consumes earlier requests to enter blocking. -/
theorem phase_advance_retires_block_requests (R ctr cpy dest tgt legal X a) (s : FC)
    (i : FIn) (done : s.cc.c.ps.stepDone = true) (unheld : holdC R s = false)
    (reset : let p := (advStepX R (skipX R s X) a (fsOf s)).pos
      (p.step = .attackers || p.step = .blockers || p.step = .damage || p.step = .endCombat) = false) :
    (fcstep R ctr cpy dest tgt legal X a s i).cc.joinedB = s.cc.c.ps.s.g.joinBlk.length := by
  simp only [fcstep, done, unheld, reset, Bool.false_eq_true, ite_false, ite_true]
  rfl

/-- Advancing within the same combat preserves the boundary between
consumed and pending attack-target requests. -/
theorem phase_advance_within_combat_preserves_reselection_cursor (R ctr cpy dest tgt legal X a)
    (s : FC) (i : FIn) (done : s.cc.c.ps.stepDone = true) (unheld : holdC R s = false)
    (continues : let p := (advStepX R (skipX R s X) a (fsOf s)).pos
      (p.step = .attackers || p.step = .blockers || p.step = .damage || p.step = .endCombat) = true) :
    (fcstep R ctr cpy dest tgt legal X a s i).cc.joinedR = s.cc.joinedR := by
  simp only [fcstep, done, unheld, continues, Bool.false_eq_true, ite_false, ite_true]
  rfl

/-- The ordinary loop records the defending-player choice on entry to
beginning of combat, before later inputs can use it. -/
theorem phase_advance_records_new_combat_defender (R ctr cpy dest tgt legal X a)
    (s : FC) (i : FIn) (done : s.cc.c.ps.stepDone = true) (unheld : holdC R s = false)
    (enters : (advStepX R (skipX R s X) a (fsOf s)).pos.step = .beginCombat) :
    let next := advStepX R (skipX R s X) a (fsOf s)
    (fcstep R ctr cpy dest tgt legal X a s i).cc.chosenCombatDefender =
      beginningCombatDefender next.ps.s.g next.pos.active .beginCombat next.ps.stepDone := by
  simp [fcstep, done, unheld, enters, prune]

/-- The seating snapshot survives every step advance in the same turn,
independently of the live-player fallback. -/
theorem same_turn_keeps_combat_range_ring (l : List TurnPos) (n : Nat) (p : TurnPos) (fs : FS)
    (same : p.turn = fs.pos.turn) (seats : List Int) (settings : List (List Int))
    (snapshot : fs.ps.s.g.ext combatRangeTag = ((-1) :: seats) :: settings) :
    combatRangeRing n (withXqT l n p fs).g = seats.map Int.toNat := by
  have rows := withXqT_combat_range_rows l n p fs
  simp only [same, ite_true, combatRangeTag] at rows
  simp only [combatRangeTag] at snapshot
  simp [combatRangeRing, rows, snapshot]

theorem revealAll_pre (g : Game) : ∃ l, (RevealLoop.revealAll g).evs = g.evs ++ l := by
  unfold RevealLoop.revealAll
  generalize RevealLoop.leftDown g = ids
  induction ids generalizing g with
  | nil => exact ⟨[], by simp⟩
  | cons i t ih =>
    simp only [List.foldl_cons]
    have h1 : ∃ l, (RevealLoop.revealOne g i).evs = g.evs ++ l := by
      unfold RevealLoop.revealOne; split
      · exact ⟨[], by simp⟩
      · exact ⟨_, rfl⟩
    obtain ⟨l1, e1⟩ := h1
    obtain ⟨l2, e2⟩ := ih (RevealLoop.revealOne g i)
    exact ⟨l1 ++ l2, by rw [e2, e1, List.append_assoc]⟩

/-- the trigger step's game keeps the log of the move and only adds to it -/
theorem postMove_pre (g : Game) (n0 : Nat) : ∃ l, (EnterTF.postMove g n0).evs = g.evs ++ l :=
  revealAll_pre g

/-- the attack declaration move logs exactly its declaration events after the log it started from
(tapping attackers logs nothing) -/
theorem attack_logs (R : Rules) (ctr cpy dest tgt legal X) (ap : Nat) (as : List (Nat × ATgt)) (cc : CC) :
    ∃ l, ((CMove.attackAt ap as).apply R ctr cpy dest tgt legal X cc).c.ps.s.g.evs = cc.c.ps.s.g.evs ++ l ∧
      ∀ e ∈ declEvs (.attackAt ap as) cc ((CMove.attackAt ap as).apply0 R ctr cpy dest tgt legal X cc), e ∈ l := by
  refine ⟨declEvs (.attackAt ap as) cc ((CMove.attackAt ap as).apply0 R ctr cpy dest tgt legal X cc), ?_, fun e he => he⟩
  show (if (declEvs (.attackAt ap as) cc _).isEmpty then _ else _) = _
  split
  · rename_i h; simp only [List.isEmpty_iff] at h; rw [h, List.append_nil]; rfl
  · rfl

/-- the block declaration move logs exactly its declaration events after the log it started from -/
theorem block_logs (R : Rules) (ctr cpy dest tgt legal X) (dp : Nat) (B : List (Nat × Nat)) (cc : CC) :
    ∃ l, ((CMove.block dp B).apply R ctr cpy dest tgt legal X cc).c.ps.s.g.evs = cc.c.ps.s.g.evs ++ l ∧
      ∀ e ∈ declEvs (.block dp B) cc ((CMove.block dp B).apply0 R ctr cpy dest tgt legal X cc), e ∈ l := by
  refine ⟨declEvs (.block dp B) cc ((CMove.block dp B).apply0 R ctr cpy dest tgt legal X cc), ?_, fun e he => he⟩
  show (if (declEvs (.block dp B) cc _).isEmpty then _ else _) = _
  split
  · rename_i h; simp only [List.isEmpty_iff] at h; rw [h, List.append_nil]; rfl
  · rfl

private theorem damageReplacement_prefix (sp : SB.Perm) (pick)
    (rows : List (Rep Prim)) (source : Nat) (g : Game) (primitive : Prim) :
    g.evs <+: (ReplDmg.primGR sp pick rows source g primitive).evs := by
  have writeBack (off : Nat) (trace : List (Nat × Nat × Nat)) :
      g.evs <+: (ReplDmg.wbB source primitive off trace g).evs := by
    have same : (ReplGame.wbG (ReplDmg.trG off trace) (Gm.wbG (ReplDmg.trC off trace) g)).evs = g.evs := by
      unfold ReplGame.wbG
      split <;> exact NoBackInTime.wbG_evs' _ _
    unfold ReplDmg.wbB ReplGame.prevLog
    split
    · rw [same]; exact List.prefix_refl _
    · refine ⟨ReplGame.prevEvs g (.prim source primitive) (ReplDmg.trG off trace), ?_⟩
      simp only [same]
  unfold ReplDmg.primGR
  split
  · exact NoBackInTime.primRD_prefix _ _ _ _ _ _
  · split
    · exact List.prefix_refl _
    · split
      · exact writeBack _ _
      · exact (writeBack _ _).trans (NoBackInTime.primD_prefix _ _ _ _)

private theorem damageStepR_prefix (X : RCtx) (base : Game) (dealers : List Nat)
    (assignments : List (Nat × Tgt × Nat)) :
    base.evs <+: (damageStepR X base dealers assignments).evs := by
  have foldPrefix {α : Type} (step : Game → α → Game)
      (each : ∀ g a, g.evs <+: (step g a).evs)
      (entries : List α) (g : Game) : g.evs <+: (entries.foldl step g).evs := by
    induction entries generalizing g with
    | nil => exact List.prefix_refl _
    | cons a rest ih => exact (each g a).trans (ih (step g a))
  let events := combatDamageEvents base dealers assignments
  let batched := batchedLifelinkSources base events
  let dealt := events.foldl (applyCombatDamage X base batched) base
  change base.evs <+: (batched.foldl (applyBatchedLifelink base (dealt.evs.drop base.evs.length)) dealt).evs
  have damage := foldPrefix (applyCombatDamage X base batched)
    (fun g a => damageReplacement_prefix _ _ _ _ _ _) events base
  exact damage.trans
    (foldPrefix (applyBatchedLifelink base (dealt.evs.drop base.evs.length))
      (fun g source => NoBackInTime.gainFromDamage_prefix source g _ _) batched dealt)

/-- 510.3a: the fight move preserves the old log and appends the damage
and replacement events that the priority window reads. -/
theorem fight_logs (R ctr cpy dest tgt legal X) (defender : Nat)
    (assignments : List (Nat × Tgt × Nat)) (cc : CC) :
    ∃ events, ((CMove.fight defender assignments).apply R ctr cpy dest tgt legal X cc).c.ps.s.g.evs =
      cc.c.ps.s.g.evs ++ events := by
  have log : ((CMove.fight defender assignments).apply R ctr cpy dest tgt legal X cc).c.ps.s.g.evs =
      ((CMove.fight defender assignments).apply0 R ctr cpy dest tgt legal X cc).c.ps.s.g.evs := by
    rfl
  rw [log]
  simp only [CMove.apply0]
  split
  · obtain ⟨events, eq⟩ := damageStepR_prefix X cc.c.ps.s.g (stepDealersC cc)
      (fightAsgC cc (stepDealersC cc) assignments)
    exact ⟨events, eq.symm⟩
  · exact ⟨[], by simp⟩

/-- the input's own announcement steps only add to the log -/
theorem prep_pre (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (gr : (Nat × Nat) → List Nat) (cc : CC) (es : List Event) :
    ∃ l, (annW tgt legal (tchPrune gr (withEvs cc es))).c.ps.s.g.evs = cc.c.ps.s.g.evs ++ l := by
  refine ⟨es ++ (annEvs tgt legal (tchPrune gr (withEvs cc es)).c.ps.s ++ triggerDilemmaEvents (tchPrune gr (withEvs cc es)).c.ps.s), ?_⟩
  show (tchPrune gr (withEvs cc es)).c.ps.s.g.evs ++ (annEvs tgt legal _ ++ triggerDilemmaEvents _) = _
  simp [tchPrune, withEvs, setGame]

/-- THEOREM (508.1m, 509.1i, 603.2, 603.3, 508.2, 508.2b, 509.2a): every event a declaration move logs
is read by the input's first trigger step: a triggered keyword / inherent trigger it matches (not
"only once each turn", intervening-if true, still puttable) is on the stack when that round ends,
i.e. before the active player gets priority -/
theorem decl_triggers (R : Rules) (ctr cpy dest tgt legal X) (ap : Nat) (m : CMove) (cc : CC)
    (l : List Event) (hl : (m.apply R ctr cpy dest tgt legal X cc).c.ps.s.g.evs = cc.c.ps.s.g.evs ++ l)
    (e : Event) (he : e ∈ l) (w : Waiting (Nat × Nat))
    (hk : let cc1 := annW tgt legal (tchPrune R.trinst (withEvs (m.apply R ctr cpy dest tgt legal X cc) (moveEvents tgt m cc (m.apply R ctr cpy dest tgt legal X cc))))
      w ∈ tabFires (lookIn cc.c.ps.s.g (GameValidAll.phEnd (EnterTF.postMove cc1.c.ps.s.g cc.c.ps.s.g.evs.length)) e) e)
    (ho : R.tonce w.ab = false)
    (hi : let cc1 := annW tgt legal (tchPrune R.trinst (withEvs (m.apply R ctr cpy dest tgt legal X cc) (moveEvents tgt m cc (m.apply R ctr cpy dest tgt legal X cc))))
      cc1.c.ps.s.wif w.ab (GameValidAll.phEnd (EnterTF.postMove cc1.c.ps.s.g cc.c.ps.s.g.evs.length)) = true)
    (hw : let cc1 := annW tgt legal (tchPrune R.trinst (withEvs (m.apply R ctr cpy dest tgt legal X cc) (moveEvents tgt m cc (m.apply R ctr cpy dest tgt legal X cc))))
      let s := (trigC R.abil R.tmore R.tonce cc.c.ps.s.g cc1).c.ps.s
      s.wlegal (lay (sbaFix (wsys R.abil).toSBASys s).tyOf (sbaFix (wsys R.abil).toSBASys s).ty
        (sbaFix (wsys R.abil).toSBASys s).pt (sbaFix (wsys R.abil).toSBASys s).g) w.ab = true) :
    let cc1 := annW tgt legal (tchPrune R.trinst (withEvs (m.apply R ctr cpy dest tgt legal X cc) (moveEvents tgt m cc (m.apply R ctr cpy dest tgt legal X cc))))
    ∃ top, w.ab ∈ top ∧ (fcRound R ctr cpy dest tgt legal X ap cc cc1).c.ps.s.stack =
      top ++ (sbaFix (wsys R.abil).toSBASys (trigC R.abil R.tmore R.tonce cc.c.ps.s.g cc1).c.ps.s).stack := by
  intro cc1
  obtain ⟨l1, e1⟩ := prep_pre tgt legal R.trinst (m.apply R ctr cpy dest tgt legal X cc) (moveEvents tgt m cc (m.apply R ctr cpy dest tgt legal X cc))
  obtain ⟨l2, e2⟩ := postMove_pre cc1.c.ps.s.g cc.c.ps.s.g.evs.length
  have hin : e ∈ (EnterTF.postMove cc1.c.ps.s.g cc.c.ps.s.g.evs.length).evs.drop cc.c.ps.s.g.evs.length := by
    rw [e2]
    show e ∈ List.drop _ ((annW tgt legal (tchPrune R.trinst (withEvs (m.apply R ctr cpy dest tgt legal X cc) _))).c.ps.s.g.evs ++ l2)
    rw [e1, hl]
    simp only [List.append_assoc, List.drop_left]
    exact List.mem_append_left _ he
  exact kt_round_stacks R ctr cpy dest tgt legal X ap cc cc1 e w hin hk ho hi hw

/-- Losing creature type removes the block. The attacked planeswalker
can still receive the attacker's assignment when it retains that type. -/
theorem walker_block_loses_creature (s : CC) (attacker walker amount : Nat)
    (creatureGone : onBfId s.c.ps.s.g walker = false)
    (walkerRemains : planeswalkerDestination s walker = true)
    (stillAttacked : (attacker, walker) ∉ s.retiredWalkerTargets)
    (target : s.dfd attacker = .pw walker) :
    (walker, attacker) ∉ (prune s).blk ∧
      planeswalkerAssignmentOK (prune s) (attacker, .obj walker, amount) = true := by
  constructor
  · simp [prune, creatureGone]
  · have sameTarget : (prune s).dfd attacker = .pw walker := target
    have survives : planeswalkerDestination (prune s) walker = true := walkerRemains
    have attached : (attacker, walker) ∉ (prune s).retiredWalkerTargets := by
      intro retired
      rcases (prune_remembers_walker_attack s attacker walker).mp retired |>.2.2 with old | gone
      · exact stillAttacked old
      · simp [walkerRemains] at gone
    simp [planeswalkerAssignmentOK, sameTarget, planeswalkerAttackLive, attached, survives]

/-- Losing planeswalker type does not undo a surviving creature's block.
The assignment is allowed by that block independently of the attack target. -/
theorem walker_block_keeps_creature (s : CC) (attacker walker amount : Nat)
    (block : (walker, attacker) ∈ s.blk)
    (creatureRemains : onBfId s.c.ps.s.g walker = true)
    (attackerPresent : attacker ∈ s.atk)
    (attackerRemains : onBfId s.c.ps.s.g attacker = true)
    (target : s.dfd attacker = .pw walker) :
    (walker, attacker) ∈ (prune s).blk ∧
      planeswalkerAssignmentOK (prune s) (attacker, .obj walker, amount) = true := by
  have kept : (walker, attacker) ∈ (prune s).blk := by
    simp [prune, block, creatureRemains, attackerPresent, attackerRemains]
  refine ⟨kept, ?_⟩
  have sameTarget : (prune s).dfd attacker = .pw walker := target
  simp [planeswalkerAssignmentOK, sameTarget, kept]

/-- Losing both types removes the block and rules out an assignment
to the former planeswalker. -/
theorem walker_block_loses_both (s : CC) (attacker walker amount : Nat)
    (creatureGone : onBfId s.c.ps.s.g walker = false)
    (walkerGone : planeswalkerDestination s walker = false)
    (attackerPresent : attacker ∈ s.atk)
    (attackerRemains : onBfId s.c.ps.s.g attacker = true)
    (target : s.dfd attacker = .pw walker) :
    (walker, attacker) ∉ (prune s).blk ∧
      planeswalkerAssignmentOK (prune s) (attacker, .obj walker, amount) = false := by
  have removed : (walker, attacker) ∉ (prune s).blk := by simp [prune, creatureGone]
  have attackerKept : attacker ∈ (prune s).atk := by simp [prune, attackerPresent, attackerRemains]
  have sameTarget : (prune s).dfd attacker = .pw walker := target
  have noWalker : planeswalkerDestination (prune s) walker = false := walkerGone
  exact ⟨removed, by simp [planeswalkerAssignmentOK, sameTarget, planeswalkerAttackLive, attackerKept, removed, noWalker]⟩

private def player : SB.Pl :=
  { life := 20, poison := 0, drewEmpty := false, lost := false }

private def attacker : GO :=
  { owner := 0, zone := .battlefield,
    p := { id := 5, ctrl := 0, name := 5, power := 3, tough := 3, damage := 0
           dt := false, legend := false, creatureOrBattle := true, ctype := 2 ^ SB.CT.creature } }

private def pending : FC :=
  let g : Game := { objs := [attacker], pls := [player, player, player], fresh := 6,
                    tbase := fun _ => ⟨2 ^ SB.CT.creature, true, []⟩ }
  { pos := ⟨1, 0, .damage⟩,
    cc := { atk := [5], dfd := fun _ => .pl 1
            c := { ps := { s := { g, stack := [(5, 1)] }, active := 0, holder := 0, passes := 0 }
                   pools := [{}, {}, {}] } } }

private def retiredWalkerAttack : CC :=
  let walker := { attacker with owner := 1, p := { attacker.p with id := 13, ctrl := 1 } }
  let combat := { pending.cc with
    dfd := fun _ => .pw 13
    c.ps.s.g.objs := [attacker, walker]
    c.ps.s.g.fresh := 14 }
  prune combat

private def restoredWalkerAttack : CC :=
  let combat := retiredWalkerAttack
  { combat with c.ps.s.g.objs := combat.c.ps.s.g.objs.map fun o =>
    if o.p.id == 13 then { o with p.pw := true, p.loyalty := 3 } else o }

#guard restoredWalkerAttack.retiredWalkerTargets == [(5, 13)]
#guard planeswalkerDestination restoredWalkerAttack 13
#guard !(planeswalkerAttackLive restoredWalkerAttack 5 13)
#guard !(stepDealersC restoredWalkerAttack).contains 5
#guard
  let selected := absorbR true { restoredWalkerAttack with c.ps.s.g.reatk := [(5, .pw 13)] }
  planeswalkerAttackLive selected 5 13 && (stepDealersC selected).contains 5

private def formerBattle (protector : Nat) : CC :=
  { restoredWalkerAttack with
    dfd := fun _ => .battle 13
    ddef := fun _ => some protector }

#guard (stepDealersC (formerBattle 1)).contains 5
#guard !(stepDealersC (formerBattle 2)).contains 5
#guard combatDamageTargetOK (formerBattle 1) (5, .obj 13, 3)
#guard !combatDamageTargetOK (formerBattle 2) (5, .obj 13, 3)
#guard combatDamageTargetOK { formerBattle 2 with blk := [(13, 5)] } (5, .obj 13, 3)

private def attacksDepartedPlayer : CC :=
  let trampler := { attacker with p.kw := 2 ^ SB.Flag.trample }
  let blocker := { attacker with owner := 2, p := { attacker.p with id := 9, ctrl := 2 } }
  { pending.cc with
    blk := [(9, 5)]
    c.ps.s.g.objs := [trampler, blocker]
    c.ps.s.g.pls := [player, { player with lost := true }, player]
    c.ps.s.g.fresh := 10 }

#guard !combatDamageTargetOK attacksDepartedPlayer (5, .pl 1, 2)
#guard combatDamageTargetOK attacksDepartedPlayer (5, .obj 9, 1)

private def reselectionRules (target : ATgt) : Rules :=
  { table := ⟨3, by decide⟩, abil := fun _ => [], eff := fun _ => CovW3_K02.requestReselection 5 target
    cost := fun _ => zeroCost, sorc := fun _ => false, ab := fun _ => [], mab := fun _ => [], main := false }

private def walkerControlStart : CC :=
  let card := { attacker with owner := 2, zone := .hand, p := { attacker.p with id := 14, ctrl := 2 } }
  { restoredWalkerAttack with
    retiredWalkerTargets := []
    c.ps.s.g.objs := restoredWalkerAttack.c.ps.s.g.objs ++ [card]
    c.ps.s.g.fresh := 15 }

private def walkerControlChange : FC :=
  let combat := { walkerControlStart with c.ps.s.g.ctleffs := [(13, 2, .game)], c.ps.stepDone := true }
  GameLeaveAll.purgeFC (reselectionRules (.pl 1)) { pending with cc := combat }

private def combatControlResolution (object : Nat) : CC :=
  let rules := { reselectionRules (.pl 1) with eff := fun _ => .control object 2 }
  let before := { walkerControlStart with blk := [(13, 5)], c.ps.passes := 2 }
  CMove.apply rules (fun _ => none) (fun _ => none) (fun _ => .graveyard)
    (fun _ => []) (fun _ _ => true) {} (.t (.base .pass)) before

#guard (permOf (combatControlResolution 13).c.ps.s.g 13).any (fun walker => walker.ctrl == 2)
#guard (combatControlResolution 13).atk == [5] && (combatControlResolution 13).blk.isEmpty &&
  !(planeswalkerAttackLive (combatControlResolution 13) 5 13)
#guard (permOf (combatControlResolution 5).c.ps.s.g 5).any (fun creature => creature.ctrl == 2)
#guard (combatControlResolution 5).atk.isEmpty

#guard (permOf walkerControlChange.cc.c.ps.s.g 13).any (fun walker => walker.ctrl == 2)
#guard walkerControlChange.cc.atk == [5] && !(planeswalkerAttackLive walkerControlChange.cc 5 13)
#guard
  let returned := GameLeaveAll.purgeFC (reselectionRules (.pl 1))
    { walkerControlChange with cc.c.ps.s.g.ctleffs := [] }
  (permOf returned.cc.c.ps.s.g 13).any (fun walker => walker.ctrl == 1) &&
    !(planeswalkerAttackLive returned.cc 5 13)

private def creatureControlReconciliation (object : Nat) : FC :=
  let combat := { walkerControlStart with
    blk := [(13, 5)]
    c.ps.s.g.ctleffs := [(object, 2, .game)]
    c.ps.stepDone := true }
  GameLeaveAll.purgeFC (reselectionRules (.pl 1)) { pending with cc := combat }

#guard (creatureControlReconciliation 5).cc.atk.isEmpty &&
  (creatureControlReconciliation 5).cc.retiredDef.lookup 5 == some (some 1)
#guard (creatureControlReconciliation 13).cc.atk == [5] &&
  (creatureControlReconciliation 13).cc.blk.isEmpty

private def passes : List FIn := [.m .pass, .m .pass, .m .pass]

private def resolvedFrom (start : FC) (target : ATgt) (options : MultiR102.MP) : FC :=
  Canon.crun (reselectionRules target) (fun _ => none) (fun _ => none) (fun _ => .graveyard)
    (fun _ => []) (fun _ _ => true) {} false passes (fun _ => (3, 3)) (fun _ => []) (fun _ => none)
    (MultiR102.withMultiplayerCombatRanges options start)

private def resolved (target : ATgt) (options : MultiR102.MP := {})
    (chosen : Option Nat := none) : FC :=
  resolvedFrom { pending with cc.chosenCombatDefender := chosen } target options

private def multiplayerResolved (options : MultiR102.MP) : FC :=
  MultiR102.mrunWithRanges options (reselectionRules (.pl 2))
    (fun _ => none) (fun _ => none) (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
    {} false passes pending

/- Resolve through the canonical loop and check both acceptance and rejection. -/
#guard (resolved (.pl 2)).cc.dfd 5 == .pl 2
#guard (resolved (.pl 0)).cc.dfd 5 == .pl 1
#guard (resolved (.pl 2)).cc.atk == [5]
#guard !(resolved (.pl 2)).cc.c.ps.s.g.evs.contains (.attacks 5)
#guard (resolved (.pl 2)).cc.joinedR == 1
#guard (resolved (.pl 2) { rng := fun _ => some 0 }).cc.dfd 5 == .pl 1
#guard (resolved (.pl 2) {} (some 1)).cc.dfd 5 == .pl 1
#guard (multiplayerResolved {}).cc.dfd 5 == .pl 2
#guard (multiplayerResolved { rng := fun _ => some 0 }).cc.dfd 5 == .pl 1

private def withReselectionPlaneswalker (controller : Nat) : FC :=
  let walker := { attacker with owner := controller, p := { attacker.p with
    id := 6, name := 6, ctrl := controller, pw := true, loyalty := 4,
    ctype := 2 ^ SB.CT.planeswalker, creatureOrBattle := false } }
  let g := pending.cc.c.ps.s.g
  let board := { g with
    objs := g.objs ++ [walker], fresh := 7
    tbase := fun name => if name == 6 then ⟨2 ^ SB.CT.planeswalker, false, []⟩ else g.tbase name }
  { pending with cc.chosenCombatDefender := some 1, cc.c.ps.s.g := board }

#guard (resolvedFrom (withReselectionPlaneswalker 1) (.pw 6) {}).cc.dfd 5 == .pw 6
#guard (resolvedFrom (withReselectionPlaneswalker 2) (.pw 6) {}).cc.dfd 5 == .pl 1

private def resolveJoiningRequestsFrom (start : FC) (effect : EffI) : FC :=
  let rules := { reselectionRules (.pl 2) with eff := fun _ => effect }
  Canon.crun rules (fun _ => none) (fun _ => none) (fun _ => .graveyard)
    (fun _ => []) (fun _ _ => true) {} false passes (fun _ => (3, 3)) (fun _ => []) (fun _ => none)
    { start with cc.atk := [] }

private def resolveJoiningRequests (effect : EffI) : FC :=
  resolveJoiningRequestsFrom pending effect

private def specifiedAttack : EffI := .joinAtk 5 0 1
private def chosenAttack : EffI := EnterAttacking.joinByChoice 5 (.pl 2)

#guard (resolveJoiningRequests (.seq specifiedAttack chosenAttack)).cc.atk == [5]
#guard !(resolveJoiningRequests (.seq specifiedAttack chosenAttack)).cc.c.ps.s.g.evs.contains (.attacks 5)
#guard (resolveJoiningRequests (.seq specifiedAttack chosenAttack)).cc.dfd 5 == .pl 1
#guard (resolveJoiningRequests (.seq chosenAttack specifiedAttack)).cc.dfd 5 == .pl 1
#guard (resolveJoiningRequests (.seq specifiedAttack (.joinAtk 5 0 2))).cc.atk.isEmpty

private def resolveEntry (conflicting : Bool) : FC :=
  let incoming := { attacker with zone := .hand, p := { attacker.p with id := 7 } }
  let g := pending.cc.c.ps.s.g
  let start := { pending with cc.c.ps.s.g := { g with objs := g.objs ++ [incoming], fresh := 20 } }
  let effect := EffI.bind (.move 7 .battlefield) fun entrant =>
    let specified := EffI.joinAtk entrant 0 1
    let other := if conflicting then EffI.joinAtk entrant 0 2 else EnterAttacking.joinByChoice entrant (.pl 2)
    EffI.seq other specified
  resolveJoiningRequestsFrom start effect

#guard (resolveEntry false).cc.atk == [20]
#guard (resolveEntry false).cc.dfd 20 == .pl 1
#guard !(resolveEntry false).cc.c.ps.s.g.evs.contains (.attacks 20)
#guard (resolveEntry true).cc.atk.isEmpty
#guard (resolveEntry true).cc.c.ps.s.g.objs.any (fun o => o.p.id == 20 && o.zone == .battlefield)

private def singleDefenderGame (pick : Nat) : Game :=
  { withSingleDefenderCombat pending.cc.c.ps.s.g true with picks := fun _ => pick }

#guard beginningCombatDefender (singleDefenderGame 2) 0 .beginCombat false == some 2
#guard beginningCombatDefender (singleDefenderGame 0) 0 .beginCombat false == some 1
#guard beginningCombatDefender (singleDefenderGame 2) 0 .beginCombat true == none

#guard
  let game := { singleDefenderGame 2 with pls := List.replicate 4 player }
  let limited := withCombatRanges game (fun _ => some 1)
  beginningCombatDefender limited 0 .beginCombat false == some 1
#guard
  let limited := withCombatRanges (singleDefenderGame 2) (fun _ => some 0)
  (beginningCombatDefender limited 0 .beginCombat false).isNone

private def singleDefenderDeclaration : FC :=
  { pending with
    pos.step := .attackers
    cc.atk := []
    cc.chosenCombatDefender := some 1
    cc.c.ps.s.stack := [] }

private def declareAgainst (defender : Nat) : FC :=
  Canon.crun (reselectionRules (.pl 2)) (fun _ => none) (fun _ => none) (fun _ => .graveyard)
    (fun _ => []) (fun _ _ => true) {} false [.attack [(5, .pl defender)]]
    (fun _ => (3, 3)) (fun _ => []) (fun _ => none) singleDefenderDeclaration

#guard (declareAgainst 1).cc.atk == [5]
#guard (declareAgainst 2).cc.atk.isEmpty
#guard !(declareAgainst 2).cc.attacksDeclared

private def advanceFromAttackers (fallback : Bool) (start : FC) : FC :=
  EndPhaseResolution.step (reselectionRules (.pl 2)) (fun _ => none) (fun _ => none)
    (fun _ => .graveyard) (fun _ => []) (fun _ _ => true) {} fallback
    { start with cc.attacksDeclared := true, cc.c.ps.stepDone := true } (.m .pass)

#guard (advanceFromAttackers true singleDefenderDeclaration).pos.step == .endCombat
#guard (advanceFromAttackers false (declareAgainst 1)).pos.step == .blockers
#guard
  let attacked := declareAgainst 1
  let moved := (EffI.move 5 .graveyard).run attacked.cc.c.ps.s.g
  let pruned := GameLeaveAll.purgeFC (reselectionRules (.pl 2)) { attacked with cc.c.ps.s.g := moved }
  pruned.cc.atk.isEmpty && (advanceFromAttackers false pruned).pos.step == .blockers

private def attackWithKeyword (flag : Nat) (start : FC) : FC :=
  let game := (KwR109a.gainKwE 5 1 flag .game).run start.cc.c.ps.s.g
  let start := { start with cc.c.ps.s.g := game }
  Canon.crun (reselectionRules (.pl 2)) (fun _ => none) (fun _ => none) (fun _ => .graveyard)
    (fun _ => []) (fun _ _ => true) {} false [.attack [(5, .pl 1)]]
    (fun _ => (3, 3)) (fun _ => []) (fun _ => none) start

private def sickAttacker : FC :=
  { singleDefenderDeclaration with cc.c.ps.s.g.objs :=
      [ { attacker with p.kw := 2 ^ SB.Flag.sick } ] }

#guard (attackWithKeyword SB.Flag.haste sickAttacker).cc.atk == [5]
#guard !(attackWithKeyword SB.Flag.defender singleDefenderDeclaration).cc.attacksDeclared
#guard
  let result := attackWithKeyword SB.Flag.vigil singleDefenderDeclaration
  result.cc.atk == [5] && (permOf result.cc.c.ps.s.g 5).any (fun creature => !creature.tapped)

private def snowAttack (start : FC) : FC :=
  let costs : CostGate.CRules := { D := { aTgts := fun _ => [.pl 1] }, aCost := fun _ _ => { colored := {}, generic := 0, snowS := 1 } }
  CostGate.cstep costs (reselectionRules (.pl 2))
    (fun _ => none) (fun _ => none) (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
    {} false start (.attack [(5, .pl 1)])

private def attackWithMana : FC :=
  { singleDefenderDeclaration with cc.c.pools := [{ c := 1 }, {}, {}] }

private def attackWithSnowMana : FC :=
  { attackWithMana with cc.c.snow := fun player => if player == 0 then 1 else 0 }

#guard !(snowAttack attackWithMana).cc.attacksDeclared
#guard (CostGate.poolOf (snowAttack attackWithMana) 0).c == 1
#guard (snowAttack attackWithSnowMana).cc.attacksDeclared
#guard (snowAttack attackWithSnowMana).cc.c.snow 0 == 0
#guard (CostGate.poolOf (snowAttack attackWithSnowMana) 0).c == 0
#guard (CostGate.poolOf (snowAttack { attackWithSnowMana with pos.step := .beginCombat }) 0).c == 1

private def manaSource : GO :=
  { attacker with p := { attacker.p with id := 13, name := 13 } }

private def attackPaymentRules : Rules :=
  { reselectionRules (.pl 2) with
    mab := fun name => if name == 13 then [{ out := { c := 1 } }] else [] }

private def attackPaymentCosts : CostGate.CRules :=
  { D := { aTgts := fun _ => [.pl 1] }
    aCost := fun game _ =>
      { colored := {}, generic := if (findBf game.cc.c.ps.s.g 13).any (·.p.tapped) then 2 else 1 } }

private def unfundedAttack : Option CostGate.DeclarationPayment :=
  let start := singleDefenderDeclaration
  let start := { start with
    cc.c.ps.s.g.objs := start.cc.c.ps.s.g.objs ++ [manaSource]
    cc.c.ps.s.g.fresh := 14 }
  CostGate.quote attackPaymentCosts attackPaymentRules start (.attack [(5, .pl 1)])

private def commitAttack (payment : CostGate.DeclarationPayment) : Option FC :=
  CostGate.finish attackPaymentCosts attackPaymentRules
    (fun _ => none) (fun _ => none) (fun _ => .graveyard) (fun _ => []) (fun _ _ => true) {} false payment

#guard (unfundedAttack.bind commitAttack).isNone
#guard ((unfundedAttack.map fun payment => CostGate.fund attackPaymentRules payment 13 0).bind
    commitAttack).any fun game =>
  game.cc.attacksDeclared && game.cc.atk == [5] && game.cc.c.ps.s.stack.isEmpty &&
    (CostGate.poolOf game 0).c == 0 && (findBf game.cc.c.ps.s.g 13).any (·.p.tapped)

private def quotedAttackWithOffers (selected : List Nat) : Option CostGate.DeclarationPayment :=
  CostGate.quoteAttack attackPaymentCosts attackPaymentRules attackWithMana [(5, .pl 1)]
    [{ colored := {}, generic := 1 }] selected

#guard ((quotedAttackWithOffers []).bind commitAttack).any (·.cc.attacksDeclared)
#guard ((quotedAttackWithOffers [0]).bind commitAttack).isNone
#guard (quotedAttackWithOffers [0, 0]).isNone
#guard (quotedAttackWithOffers [1]).isNone

private def competingAttackRequirements : DeclGate.DRules :=
  { aTgts := fun _ => [.pl 1, .pl 2]
    aReqs := fun _ => [fun attacks => attacks.contains (5, .pl 2)] }

#guard DeclGate.gate competingAttackRequirements singleDefenderDeclaration (.attack [(5, .pl 1)])
#guard !DeclGate.gate competingAttackRequirements singleDefenderDeclaration (.attack [(5, .pl 2)])

private def twoDefenderDeclaration : FC :=
  let secondAttacker := { attacker with p := { attacker.p with id := 7 } }
  let g := singleDefenderDeclaration.cc.c.ps.s.g
  { singleDefenderDeclaration with
    cc.chosenCombatDefender := none
    cc.c.ps.s.g := { g with objs := g.objs ++ [secondAttacker], fresh := 8 } }

private def withRequiredAttack (start : FC) : FC :=
  { start with cc.c.ps.s.g := (mustAttackThisTurn 5).run start.cc.c.ps.s.g }

private def recordedRequirementRules : DeclGate.DRules :=
  { aTgts := fun _ => [.pl 1] }

private def declareWithRequiredAttack (proposed : DeclGate.ADecl) : FC :=
  DeclGate.dstep recordedRequirementRules (reselectionRules (.pl 2))
    (fun _ => none) (fun _ => none) (fun _ => .graveyard)
    (fun _ => []) (fun _ _ => true) {} false
    (withRequiredAttack twoDefenderDeclaration) (.attack proposed)

#guard !(declareWithRequiredAttack [(7, .pl 1)]).cc.attacksDeclared
#guard (declareWithRequiredAttack [(5, .pl 1), (7, .pl 1)]).cc.atk == [5, 7]
#guard (declareWithRequiredAttack [(5, .pl 1), (7, .pl 1)]).cc.c.ps.s.g.evs.contains
  (.ext hadToAttackTag [5])
#guard !(declareWithRequiredAttack [(5, .pl 1), (7, .pl 1)]).cc.c.ps.s.g.evs.contains
  (.ext hadToAttackTag [7])
#guard
  let start := withRequiredAttack twoDefenderDeclaration
  let g := start.cc.c.ps.s.g
  let next := { start with cc.c.ps.s.g := { g with cleanups := g.cleanups + 1 } }
  DeclGate.gate recordedRequirementRules next (.attack [])

private def goadedDeclaration : FC :=
  { twoDefenderDeclaration with
    cc.c.ps.s.g := (CR.CovR91.goadE 5 1).run twoDefenderDeclaration.cc.c.ps.s.g }

private def goadedDeclarationRules : DeclGate.DRules :=
  { aTgts := fun _ => [.pl 1, .pl 2] }

#guard !DeclGate.gate goadedDeclarationRules goadedDeclaration (.attack [])
#guard !DeclGate.gate goadedDeclarationRules goadedDeclaration (.attack [(5, .pl 1)])
#guard DeclGate.gate goadedDeclarationRules goadedDeclaration (.attack [(5, .pl 2)])
#guard DeclGate.gate recordedRequirementRules goadedDeclaration (.attack [(5, .pl 1)])

private def twoDefenderRules (bothMayAttack : Bool) : DeclGate.DRules :=
  let groupRules : DeclGate.DRules := {
    aTgts := fun _ => [.pl 1, .pl 2]
    aRestr := fun _ attacks => bothMayAttack || decide (attacks.length ≤ 1)
    aReqs := fun _ => [fun attacks => attacks.length == 2] }
  let first := DeclGate.withDefenderAttackRules groupRules 1 (fun _ _ => true)
    (fun _ => [fun attacks => attacks.any (fun entry => entry.1 == 5)])
  DeclGate.withDefenderAttackRules first 2 (fun _ _ => true)
    (fun _ => [fun attacks => attacks.any (fun entry => entry.1 == 7)])

#guard DeclGate.gate (twoDefenderRules true) twoDefenderDeclaration (.attack [(5, .pl 1), (7, .pl 2)])
#guard !DeclGate.gate (twoDefenderRules true) twoDefenderDeclaration (.attack [(5, .pl 2), (7, .pl 1)])
#guard !DeclGate.gate (twoDefenderRules false) twoDefenderDeclaration (.attack [(5, .pl 1), (7, .pl 2)])
#guard DeclGate.gate (twoDefenderRules false) twoDefenderDeclaration (.attack [(5, .pl 1)])

private def twoDefenderBlockDeclaration : FC :=
  let firstBlocker := { attacker with owner := 1, p := { attacker.p with id := 9, ctrl := 1 } }
  let secondBlocker := { attacker with owner := 2, p := { attacker.p with id := 11, ctrl := 2 } }
  let g := twoDefenderDeclaration.cc.c.ps.s.g
  { twoDefenderDeclaration with
    pos.step := .blockers
    cc.atk := [5, 7]
    cc.dfd := fun id => if id == 5 then .pl 1 else .pl 2
    cc.c.ps.s.g := { g with objs := g.objs ++ [firstBlocker, secondBlocker], fresh := 12 } }

private def wideBlockDeclaration (grants : List Int) : FC :=
  let start := twoDefenderBlockDeclaration
  let thirdAttacker := { attacker with p.id := 15 }
  let game := start.cc.c.ps.s.g
  let game := { game with objs := game.objs ++ [thirdAttacker], fresh := 16 }
  let game := grants.foldl (fun state amount => Ext.put state blockCapacityTag [9, amount]) game
  { start with cc.atk := [5, 7, 15], cc.dfd := fun _ => .pl 1, cc.c.ps.s.g := game }

private def declareWideBlock (grants : List Int) (blocks : DeclGate.BDecl) : FC :=
  Canon.crun (reselectionRules (.pl 2)) (fun _ => none) (fun _ => none) (fun _ => .graveyard)
    (fun _ => []) (fun _ _ => true) {} false [.block blocks]
    (fun _ => (3, 3)) (fun _ => []) (fun _ => none) (wideBlockDeclaration grants)

#guard !(declareWideBlock [] [(9, 5), (9, 7)]).cc.blocksDeclared
#guard (declareWideBlock [1] [(9, 5), (9, 7)]).cc.blk == [(9, 5), (9, 7)]
#guard !(declareWideBlock [1] [(9, 5), (9, 7), (9, 15)]).cc.blocksDeclared
#guard (declareWideBlock [1, 1] [(9, 5), (9, 7), (9, 15)]).cc.blk.length == 3
#guard (declareWideBlock [-1] [(9, 5), (9, 7), (9, 15)]).cc.blk.length == 3

private def blockPaymentCosts : CostGate.CRules :=
  CostGate.withCostComponents
    { bPayer := fun _ => 1, bCost := fun _ _ => { colored := {}, generic := 1 } }
    (fun _ _ => [])
    (fun _ blocks => if blocks.contains (9, 5) then [{ colored := {}, generic := 1 }] else [])

private def blockPaymentRules : Rules :=
  { attackPaymentRules with
    mab := fun name => if name == 13 then [{ out := {} }] else []
    mtrig := fun _ source _ => if source.p.id == 13 then { c := 2 } else {} }

private def unfundedBlock : Option CostGate.DeclarationPayment :=
  let start := twoDefenderBlockDeclaration
  let source := { manaSource with owner := 1, p.ctrl := 1 }
  let start := { start with
    cc.c.ps.s.g.objs := start.cc.c.ps.s.g.objs ++ [source]
    cc.c.ps.s.g.fresh := 14 }
  CostGate.quote blockPaymentCosts blockPaymentRules start (.block [(9, 5)])

#guard (unfundedBlock.map fun payment => CostGate.fund blockPaymentRules payment 13 0).any fun funded =>
  funded.game.cc.c.ps.holder == 0 && (CostGate.poolOf funded.game 1).c == 2 &&
    (CostGate.finish blockPaymentCosts blockPaymentRules
      (fun _ => none) (fun _ => none) (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
      {} false funded).any fun game => game.cc.blk == [(9, 5)] && (CostGate.poolOf game 1).c == 0

private def blockCountRun (inputs : List FIn) : FC :=
  let start := twoDefenderBlockDeclaration
  let start := { start with cc.c.ps.s.g.objs := start.cc.c.ps.s.g.objs.map fun o =>
    if o.p.id == 11 then { o with owner := 1, p.ctrl := 1 } else o }
  let rules := { reselectionRules (.pl 2) with
    abil := fun o => if o.p.id == 5 then
      [blockCountOnSelf false 2 true, blockCountOnSelf false 1 false] else []
    eff := fun _ => .move 11 .graveyard }
  Canon.crun rules (fun _ => none) (fun _ => none) (fun _ => .graveyard)
    (fun _ => []) (fun _ _ => true) {} false inputs (fun _ => (3, 3)) (fun _ => []) (fun _ => none) start

private def countedDeclaration : FIn := .block [(9, 5), (11, 5)]

#guard (blockCountRun [countedDeclaration]).cc.c.ps.s.stack == [(5, 2)]
#guard (blockCountRun (countedDeclaration :: passes)).cc.c.ps.s.stack == [(5, 4)]
#guard (blockCountRun (countedDeclaration :: passes)).cc.blk == [(9, 5)]

private def entersBlockingResolution : FC :=
  let start := twoDefenderBlockDeclaration
  let start := { start with
    cc.blk := [(9, 5)]
    cc.blocksDeclared := true
    cc.c.ps.s.stack := [(5, 1)]
    cc.c.ps.s.g.objs := start.cc.c.ps.s.g.objs.map fun object =>
      if object.p.id == 11 then { object with owner := 1, zone := .exile, p.ctrl := 1 } else object }
  let rules := { reselectionRules (.pl 2) with
    abil := fun object => if object.p.id == 5 then [blockCountOnSelf false 2 true] else []
    eff := fun _ => CovW3_K02.putBlocking 11 5 }
  Canon.crun rules (fun _ => none) (fun _ => none) (fun _ => .graveyard)
    (fun _ => []) (fun _ _ => true) {} false passes (fun _ => (3, 3)) (fun _ => []) (fun _ => none) start

#guard entersBlockingResolution.cc.blk == [(9, 5), (12, 5)]
#guard entersBlockingResolution.cc.c.ps.s.stack == [(5, 2)]
#guard !(entersBlockingResolution.cc.c.ps.s.g.evs.contains (.blocks 12 5))

#guard
  let combat := entersBlockingResolution.cc
  let requests := combat.c.ps.s.g.joinBlk ++ [(12, 5), (12, 5)]
  let replay := { combat with c.ps.s.g.joinBlk := requests }
  (absorb replay).blk == [(9, 5), (12, 5)] &&
    (absorb { replay with blk := [(9, 5)] }).blk == [(9, 5), (12, 5)]

private def twoDefenderBlockRules : DeclGate.DRules :=
  let first := DeclGate.withDefenderBlockRules {} 1
    (fun _ blocks => blocks.all fun entry => entry == (9, 5))
    (fun _ => [fun blocks => blocks.contains (9, 5)])
  DeclGate.withDefenderBlockRules first 2
    (fun _ blocks => blocks.all fun entry => entry == (11, 7))
    (fun _ => [fun blocks => blocks.contains (11, 7)])

#guard DeclGate.gate twoDefenderBlockRules twoDefenderBlockDeclaration (.block [(9, 5), (11, 7)])
#guard !DeclGate.gate twoDefenderBlockRules twoDefenderBlockDeclaration (.block [(9, 5)])
#guard !DeclGate.gate twoDefenderBlockRules twoDefenderBlockDeclaration (.block [(11, 5), (9, 7)])

private def orderedDefenderBlocks : List (Nat × DeclGate.BDecl) := [(1, [(9, 5)]), (2, [(11, 7)])]

#guard DeclGate.blockerDeclarationOrder 3 twoDefenderBlockDeclaration == [1, 2]
#guard DeclGate.orderedBlocks 3 twoDefenderBlockDeclaration orderedDefenderBlocks == some [(9, 5), (11, 7)]
#guard DeclGate.orderedBlocks 3 twoDefenderBlockDeclaration orderedDefenderBlocks.reverse == none
#guard DeclGate.orderedBlocks 3 twoDefenderBlockDeclaration [(1, [(9, 5)])] == none
#guard DeclGate.orderedBlocks 3 twoDefenderBlockDeclaration [(1, [(9, 5)]), (2, [])] == some [(9, 5)]
#guard DeclGate.orderedBlocks 3 twoDefenderBlockDeclaration [(1, [(11, 7)]), (2, [(9, 5)])] == none

private def applyDefenderBlocks (groups : List (Nat × DeclGate.BDecl)) : FC :=
  DeclGate.dstepOrderedBlocks twoDefenderBlockRules (reselectionRules (.pl 2))
    (fun _ => none) (fun _ => none) (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
    {} false twoDefenderBlockDeclaration groups

#guard (applyDefenderBlocks orderedDefenderBlocks).cc.blk == [(9, 5), (11, 7)]
#guard (applyDefenderBlocks orderedDefenderBlocks.reverse).cc.blk.isEmpty

private def submitDefenderBlocks (start : FC) (groups : List (Nat × DeclGate.BDecl))
    (defender : Nat) (blocks : DeclGate.BDecl) :=
  DeclGate.submitBlockGroup twoDefenderBlockRules (reselectionRules (.pl 2))
    (fun _ => none) (fun _ => none) (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
    {} false start groups defender blocks

#guard (submitDefenderBlocks twoDefenderBlockDeclaration [] 2 [(11, 7)]).isNone
#guard (submitDefenderBlocks twoDefenderBlockDeclaration [] 1 [(11, 7)]).isNone
#guard (submitDefenderBlocks twoDefenderBlockDeclaration [] 1 []).isNone
#guard match submitDefenderBlocks twoDefenderBlockDeclaration [] 1 [(9, 5)] with
  | some (.inl groups) => groups == [(1, [(9, 5)])]
  | _ => false
#guard match submitDefenderBlocks twoDefenderBlockDeclaration [(1, [(9, 5)])] 2 [(11, 7)] with
  | some (.inr result) => result.cc.blk == [(9, 5), (11, 7)] &&
      (submitDefenderBlocks result [] 1 [(9, 5)]).isNone
  | _ => false
#guard (submitDefenderBlocks twoDefenderBlockDeclaration [(1, [(9, 5)])] 2 []).isNone

private def menaceBlockDeclaration : FC :=
  let s := twoDefenderBlockDeclaration
  let objects := s.cc.c.ps.s.g.objs.map fun o =>
    if o.p.id == 5 then { o with p.kw := 2 ^ SB.Flag.menace } else o
  { s with cc.c.ps.s.g.objs := objects }

#guard !DeclGate.gate twoDefenderBlockRules menaceBlockDeclaration (.block [(9, 5), (11, 7)])
#guard DeclGate.gate twoDefenderBlockRules menaceBlockDeclaration (.block [(11, 7)])
#guard (submitDefenderBlocks menaceBlockDeclaration [] 1 []).isSome
#guard (submitDefenderBlocks menaceBlockDeclaration [] 1 [(9, 5)]).isNone

private def threePlayerDamage : FC :=
  { twoDefenderBlockDeclaration with
    pos.step := .damage
    cc.blk := [(9, 5), (11, 7)]
    cc.blocksDeclared := true }

private def orderedDamageAssignments : List (Nat × DeclGate.DamageDecl) :=
  [(0, [(5, .obj 9, 3), (7, .obj 11, 3)]), (1, [(9, .obj 5, 3)]), (2, [(11, .obj 7, 3)])]

#guard DeclGate.damageDeclarationOrder 3 threePlayerDamage == [0, 1, 2]
#guard (DeclGate.orderedDamage 3 threePlayerDamage orderedDamageAssignments).isSome
#guard (DeclGate.orderedDamage 3 threePlayerDamage orderedDamageAssignments.reverse).isNone
#guard (DeclGate.orderedDamage 3 threePlayerDamage
  [(0, [(9, .obj 5, 3)]), (1, [(5, .obj 9, 3)]), (2, [(11, .obj 7, 3)])]).isNone

private def applyOrderedDamageFrom (s : FC) (groups : List (Nat × DeclGate.DamageDecl)) : FC :=
  DeclGate.dstepOrderedDamage (reselectionRules (.pl 2))
    (fun _ => none) (fun _ => none) (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
    {} false s groups

private def applyOrderedDamage := applyOrderedDamageFrom threePlayerDamage

#guard (applyOrderedDamage orderedDamageAssignments).cc.c.ps.s.g.objs.all (·.zone == .graveyard)
#guard (applyOrderedDamage orderedDamageAssignments.reverse).cc.stage == 0

private def directDamage (s : FC) (assignments : DeclGate.DamageDecl) : FC :=
  Canon.crun (reselectionRules (.pl 2))
    (fun _ => none) (fun _ => none) (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
    {} false [.fight assignments] (fun _ => (3, 3)) (fun _ => []) (fun _ => none) s

#guard (directDamage threePlayerDamage []).cc.stage == 0
#guard (directDamage threePlayerDamage [(5, .obj 9, 2)]).cc.stage == 0
#guard (directDamage threePlayerDamage (orderedDamageAssignments.flatMap (·.2))).cc.stage == 2
#guard (directDamage { threePlayerDamage with cc.atk := [], cc.blk := [] } []).cc.stage == 2

private def firstStrikeDamage : FC :=
  let objects := threePlayerDamage.cc.c.ps.s.g.objs.map fun o =>
    if o.p.id == 5 then { o with p.kw := 2 ^ SB.Flag.firstStrike } else o
  { threePlayerDamage with cc.c.ps.s.g.objs := objects }

private def afterFirstStrikeDamage : FC :=
  applyOrderedDamageFrom firstStrikeDamage [(0, [(5, .obj 9, 3)])]

#guard DeclGate.damageDeclarationOrder 3 firstStrikeDamage == [0]
#guard (DeclGate.orderedDamage 3 firstStrikeDamage orderedDamageAssignments).isNone
#guard afterFirstStrikeDamage.cc.stage == 1
#guard DeclGate.damageDeclarationOrder 3 afterFirstStrikeDamage == [0, 2]
#guard (DeclGate.orderedDamage 3 afterFirstStrikeDamage [(0, [(7, .obj 11, 3)]), (2, [(11, .obj 7, 3)])]).isSome
#guard (DeclGate.orderedDamage 3 afterFirstStrikeDamage [(0, [(5, .pl 1, 3), (7, .obj 11, 3)]), (2, [(11, .obj 7, 3)])]).isNone

private def submitPlayerDamage (s : FC) (groups : List (Nat × DeclGate.DamageDecl)) (seat : Nat)
    (assignments : DeclGate.DamageDecl) :=
  DeclGate.submitDamageGroup (reselectionRules (.pl 2))
    (fun _ => none) (fun _ => none) (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
    {} false s groups seat assignments

#guard (submitPlayerDamage threePlayerDamage [] 1 [(9, .obj 5, 3)]).isNone
#guard (submitPlayerDamage threePlayerDamage [] 0 [(9, .obj 5, 3)]).isNone
#guard (submitPlayerDamage threePlayerDamage (orderedDamageAssignments.take 1) 1 [(9, .pl 0, 3)]).isNone
#guard (submitPlayerDamage threePlayerDamage [] 0 [(5, .obj 9, 3)]).isNone
#guard (submitPlayerDamage threePlayerDamage [] 0 [(5, .obj 9, 2), (7, .obj 11, 3)]).isNone
#guard (submitPlayerDamage threePlayerDamage [] 0 [(5, .obj 9, 4), (7, .obj 11, 3)]).isNone
#guard match submitPlayerDamage threePlayerDamage [] 0 [(5, .obj 9, 3), (7, .obj 11, 3)] with
  | some (.inl groups) => groups == orderedDamageAssignments.take 1
  | _ => false
#guard match submitPlayerDamage threePlayerDamage (orderedDamageAssignments.take 1) 1 [(9, .obj 5, 3)] with
  | some (.inl groups) => groups == orderedDamageAssignments.take 2
  | _ => false
#guard match submitPlayerDamage threePlayerDamage (orderedDamageAssignments.take 2) 2 [(11, .obj 7, 3)] with
  | some (.inr result) => result.cc.c.ps.s.g.objs.all (·.zone == .graveyard)
  | _ => false
#guard match submitPlayerDamage firstStrikeDamage [] 0 [(5, .obj 9, 3)] with
  | some (.inr result) => result.cc.stage == 1 && DeclGate.damageDeclarationOrder 3 result == [0, 2]
  | _ => false

private def canonicalCombatEnding : DeclGate.DeclarationState :=
  let rules := { reselectionRules (.pl 2) with
    eff := fun _ => .seq (.prims 5 [.life 0 2]) (EndPhaseResolution.request .combat) }
  DeclGate.canonicalDeclarationRun {} rules
    (fun _ => none) (fun _ => none) (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
    {} false (passes.map DeclGate.DeclarationInput.game)
    (fun _ => (3, 3)) (fun _ => []) (fun _ => none) ⟨pending, .none⟩

#guard canonicalCombatEnding.game.pos.step == .main2
#guard canonicalCombatEnding.game.cc.atk.isEmpty
#guard canonicalCombatEnding.game.cc.c.ps.s.g.pls.map (·.life) == [22, 20, 20]

private def alternatingTeamDamage : FC :=
  let g := threePlayerDamage.cc.c.ps.s.g
  let objects := g.objs.map fun o =>
    if o.p.id == 7 then { o with owner := 2, p.ctrl := 2 }
    else if o.p.id == 11 then { o with owner := 3, p.ctrl := 3 }
    else o
  let board := { g with
    objs := objects, pls := List.replicate 4 player
    team := some (· % 2), sharedTurnOption := true }
  { threePlayerDamage with
    cc.dfd := fun id => if id == 5 then .pl 1 else .pl 3
    cc.c.ps.s.g := board }

private def teammateAttackDeclaration : FC :=
  let start := { alternatingTeamDamage with
    pos.step := .attackers, cc.atk := [], cc.blk := [],
    cc.attacksDeclared := false, cc.blocksDeclared := false }
  let rules := { reselectionRules (.pl 2) with table := ⟨4, by decide⟩ }
  Canon.crun rules (fun _ => none) (fun _ => none) (fun _ => .graveyard)
    (fun _ => []) (fun _ _ => true) {} false [.attack [(7, .pl 3)]]
    (fun _ => (3, 3)) (fun _ => []) (fun _ => none) start

#guard teammateAttackDeclaration.cc.atk == [7]
#guard teammateAttackDeclaration.cc.c.ps.s.g.evs.contains (.playerAttacksPlayer 2 3)
#guard !teammateAttackDeclaration.cc.c.ps.s.g.evs.contains (.playerAttacksPlayer 0 3)
#guard teammateAttackDeclaration.cc.c.ps.s.g.evs.contains (.creatureAttacksTarget 7 2 (.pl 3))
#guard teammateAttackDeclaration.cc.c.ps.s.g.evs.contains (.playerAttacks 2)
#guard !teammateAttackDeclaration.cc.c.ps.s.g.evs.contains (.playerAttacks 0)
#guard teammateAttackDeclaration.cc.c.ps.s.g.evs.contains (.attacksAlone 7 2)

#guard
  let range (seat : Nat) := if seat == 0 then some 0 else some 1
  let rules : MultiR102.MP := { rng := range, team := (· % 2) }
  let s := MultiR102.withMultiplayerCombatRanges rules
    { alternatingTeamDamage with pos.step := .attackers, cc.atk := [] }
  !MultiR102.inR rules 4 (MultiR102.gOf s) 0 3 &&
    MultiR102.mgate rules 4 s (.attack [(7, .pl 3)]) &&
    attackProposalOK 4 s [(7, .pl 3)]

private def alternatingTeamBlocks : FC :=
  { alternatingTeamDamage with pos.step := .blockers, cc.blk := [], cc.blocksDeclared := false }

private def teamBlock (blocks : DeclGate.BDecl) : FC :=
  let rules := { reselectionRules (.pl 2) with table := ⟨4, by decide⟩ }
  (DeclGate.declarationRun {} rules
    (fun _ => none) (fun _ => none) (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
    {} false [.game (.block blocks)] ⟨alternatingTeamBlocks, .none⟩).game

#guard (teamBlock [(11, 5), (9, 7)]).cc.blk == [(11, 5), (9, 7)]
#guard !(teamBlock [(7, 5)]).cc.blocksDeclared
#guard (teamBlock []).cc.blocksDeclared

private def teamDamageAssignments : List (Nat × DeclGate.DamageDecl) :=
  [(0, [(5, .obj 9, 3)]), (2, [(7, .obj 11, 3)]), (1, [(9, .obj 5, 3)]), (3, [(11, .obj 7, 3)])]

#guard DeclGate.damageDeclarationOrder 4 alternatingTeamDamage == [0, 2, 1, 3]
#guard (DeclGate.orderedDamage 4 alternatingTeamDamage teamDamageAssignments).isSome
#guard (DeclGate.orderedDamage 4 alternatingTeamDamage
  [(0, [(5, .obj 9, 3)]), (1, [(9, .obj 5, 3)]), (2, [(7, .obj 11, 3)]), (3, [(11, .obj 7, 3)])]).isNone

private def resolvedTeamDamage : FC :=
  let rules := { reselectionRules (.pl 2) with table := ⟨4, by decide⟩ }
  DeclGate.dstepOrderedDamage rules
    (fun _ => none) (fun _ => none) (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
    {} false alternatingTeamDamage teamDamageAssignments

#guard resolvedTeamDamage.cc.c.ps.s.g.objs.all (·.zone == .graveyard)

private def runAnnouncements (rules : DeclGate.DRules) (start : FC)
    (inputs : List DeclGate.DeclarationInput) : DeclGate.DeclarationState :=
  DeclGate.declarationRun rules (reselectionRules (.pl 2))
    (fun _ => none) (fun _ => none) (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
    {} false inputs ⟨start, .none⟩

#guard (runAnnouncements {} singleDefenderDeclaration [.game (.m .pass)]).game.cc.c.ps.passes == 0
#guard (runAnnouncements {} singleDefenderDeclaration [.game (.attack []), .game (.m .pass)]).game.cc.c.ps.passes == 1
#guard (runAnnouncements competingAttackRequirements singleDefenderDeclaration
  [.game (.attack [(5, .pl 2)]), .game (.m .pass)]).game.cc.c.ps.passes == 0

#guard (runAnnouncements twoDefenderBlockRules twoDefenderBlockDeclaration [.game (.m .pass)]).game.cc.c.ps.passes == 0
#guard (runAnnouncements {} threePlayerDamage [.game (.m .pass)]).game.cc.c.ps.passes == 0
#guard (runAnnouncements {} afterFirstStrikeDamage [.game (.m .pass)]).game.cc.c.ps.passes == 1

private def pendingSiege : FC :=
  let siege := { attacker with
    p := { attacker.p with
      id := 13
      name := 13
      siege := true
      defense := 3
      ctype := 2 ^ SB.CT.battle } }
  let game := twoDefenderBlockDeclaration.cc.c.ps.s.g
  { twoDefenderBlockDeclaration with cc.c.ps.s.g :=
    { game with
      objs := game.objs ++ [siege]
      fresh := 14
      tbase := fun name => if name == 13 then ⟨2 ^ SB.CT.battle, true, []⟩ else game.tbase name } }

#guard GameLeaveAll.needProt pendingSiege
#guard match (runAnnouncements {} pendingSiege [.blockers 1 [(9, 5)]]).pending with
  | .none => true
  | _ => false
#guard (runAnnouncements {} pendingSiege
  [.game (.protect 0 13 1), .blockers 1 [(9, 5)], .blockers 2 [(11, 7)]]).game.cc.blocksDeclared

private def collectedBlocks := runAnnouncements twoDefenderBlockRules twoDefenderBlockDeclaration
  [.blockers 1 [(9, 5)], .game (.m .pass), .blockers 2 [(11, 7)]]

#guard collectedBlocks.game.cc.blk == [(9, 5), (11, 7)]
#guard match collectedBlocks.pending with | .none => true | _ => false

private def collectedDamage := runAnnouncements {} threePlayerDamage
  [.damage 0 [(5, .obj 9, 3), (7, .obj 11, 3)], .game (.m .pass),
   .damage 1 [(9, .obj 5, 3)], .damage 2 [(11, .obj 7, 3)]]

#guard collectedDamage.game.cc.c.ps.s.g.objs.all (·.zone == .graveyard)
#guard match collectedDamage.pending with | .none => true | _ => false

private def canonicalDamage (groups : List (Nat × DeclGate.DamageDecl)) : DeclGate.DeclarationState :=
  DeclGate.canonicalDeclarationRun {} (reselectionRules (.pl 2))
    (fun _ => none) (fun _ => none) (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
    {} false (groups.map fun (player, assignments) => .damage player assignments)
    (fun _ => (3, 3)) (fun _ => []) (fun id => some (if id == 5 || id == 7 then 0 else if id == 9 then 1 else 2))
    ⟨threePlayerDamage, .none⟩

#guard (canonicalDamage (orderedDamageAssignments.take 2)).game.cc.c.ps.s.g.objs.all (·.zone == .battlefield)
#guard (canonicalDamage orderedDamageAssignments).game.cc.c.ps.s.g.objs.all (·.zone == .graveyard)
#guard match (canonicalDamage orderedDamageAssignments).pending with | .none => true | _ => false

private def canonicalStrikeRun (start : FC) (inputs : List DeclGate.DeclarationInput)
    (rules : Rules := reselectionRules (.pl 2)) : DeclGate.DeclarationState :=
  DeclGate.canonicalDeclarationRun {} rules
    (fun _ => none) (fun _ => none) (fun _ => .graveyard) (fun _ => []) (fun _ _ => true)
    {} false inputs (fun _ => (3, 3)) (fun _ => [])
    (fun id => some (if id == 5 || id == 7 then 0 else if id == 9 then 1 else 2))
    ⟨start, .none⟩

private def firstStrikeSubmission : DeclGate.DeclarationInput := .damage 0 [(5, .obj 9, 3)]

private def secondStrikeSubmissions : List DeclGate.DeclarationInput :=
  [.damage 0 [(7, .obj 11, 3)], .damage 2 [(11, .obj 7, 3)]]

private def strikePasses := passes.map DeclGate.DeclarationInput.game

#guard (canonicalStrikeRun firstStrikeDamage (firstStrikeSubmission :: secondStrikeSubmissions)).game.cc.stage == 1
#guard (canonicalStrikeRun firstStrikeDamage (firstStrikeSubmission :: strikePasses ++ [.game (.m .pass)])).game.pos.step == .damage
#guard (canonicalStrikeRun firstStrikeDamage (firstStrikeSubmission :: strikePasses ++ secondStrikeSubmissions)).game.cc.stage == 2
#guard
  let result := canonicalStrikeRun firstStrikeDamage (firstStrikeSubmission :: strikePasses ++ secondStrikeSubmissions)
  (result.game.cc.c.ps.s.g.objs.filter (·.zone == .graveyard)).length == 3

#guard
  let result := canonicalStrikeRun firstStrikeDamage
    (firstStrikeSubmission :: strikePasses ++ secondStrikeSubmissions ++ strikePasses ++ [.game (.m .pass)])
  result.game.pos.step == .endCombat

#guard
  let first := (canonicalStrikeRun firstStrikeDamage (firstStrikeSubmission :: strikePasses)).game
  let remaining := (EffI.move 5 .graveyard).run first.cc.c.ps.s.g
  let start := { first with cc.atk := first.cc.atk.filter (· != 5), cc.c.ps.s.g := remaining }
  let result := (canonicalStrikeRun start secondStrikeSubmissions).game
  start.cc.stage == 1 && start.cc.snapFS == [5] &&
    stepDealersC start.cc == [7, 11] && result.cc.stage == 2 &&
    (result.cc.c.ps.s.g.objs.filter (·.zone == .graveyard)).length == 4

private def doubleStrikeDamage : FC :=
  { threePlayerDamage with
    cc.blk := [(11, 7)]
    cc.c.ps.s.g.objs := threePlayerDamage.cc.c.ps.s.g.objs.map fun object =>
      if object.p.id == 5 then { object with p.kw := 2 ^ SB.Flag.doubleStrike } else object }

private def doubleStrikeFirst : DeclGate.DeclarationInput := .damage 0 [(5, .pl 1, 3)]

#guard (canonicalStrikeRun doubleStrikeDamage [doubleStrikeFirst]).game.cc.c.ps.s.g.pls.map (·.life) == [20, 17, 20]
#guard
  let result := canonicalStrikeRun doubleStrikeDamage
    (doubleStrikeFirst :: strikePasses ++
      [.damage 0 [(5, .pl 1, 3), (7, .obj 11, 3)], .damage 2 [(11, .obj 7, 3)]])
  result.game.cc.stage == 2 && result.game.cc.c.ps.s.g.pls.map (·.life) == [20, 14, 20]

#guard
  let start := { firstStrikeDamage with
    cc.c.pools := [{ r := 2, c := 1 }, {}, {}]
    cc.c.fireK := fun seat => if seat == 0 then 1 else 0 }
  let rules := { reselectionRules (.pl 2) with
    abil := fun object => if object.p.id == 5 then
      [fun _ event => event == .begin (stepCode .damage) 0] else [] }
  let result := canonicalStrikeRun start
    (firstStrikeSubmission :: strikePasses ++ secondStrikeSubmissions) rules
  result.game.cc.stage == 2 && result.game.cc.c.ps.s.stack == [(5, 2)] &&
    (CostGate.poolOf result.game 0).r == 1 && (CostGate.poolOf result.game 0).c == 0

#guard
  let rules := { reselectionRules (.pl 2) with skips := fun pos => pos.step == .damage }
  let result := canonicalStrikeRun firstStrikeDamage
    (firstStrikeSubmission :: strikePasses ++ [.game (.m .pass)]) rules
  result.game.cc.stage == 2 && result.game.cc.c.ps.stepDone &&
    !(result.game.cc.c.ps.s.g.evs.contains (.begin (stepCode .damage) 0)) &&
    (findBf result.game.cc.c.ps.s.g 7).isSome && (findBf result.game.cc.c.ps.s.g 11).isSome

private def concessionDuringBlocks := runAnnouncements twoDefenderBlockRules twoDefenderBlockDeclaration
  [.blockers 1 [(9, 5)], .game (.concede 2)]

#guard !liveP concessionDuringBlocks.game.cc.c.ps.s.g 2
#guard match concessionDuringBlocks.pending with | .none => true | _ => false

private def advancedCombatStep (step : Step) (nominated : Nat) (previous : Option Nat) : FC :=
  let start := { pending with
    pos := ⟨1, 0, step⟩
    cc.chosenCombatDefender := previous
    cc.c.ps.s.g := { singleDefenderGame nominated with joinBlk := [(9, 5)] }
    cc.c.ps.s.stack := []
    cc.c.ps.stepDone := true }
  Canon.crun (reselectionRules (.pl 2)) (fun _ => none) (fun _ => none) (fun _ => .graveyard)
    (fun _ => []) (fun _ _ => true) {} false [.m .pass]
    (fun _ => (3, 3)) (fun _ => []) (fun _ => none) start

#guard (advancedCombatStep .main1 2 none).pos.step == .beginCombat
#guard (advancedCombatStep .main1 2 none).cc.chosenCombatDefender == some 2
#guard (advancedCombatStep .beginCombat 2 (some 1)).cc.chosenCombatDefender == some 1
#guard (advancedCombatStep .endCombat 2 (some 1)).pos.step == .main2
#guard (advancedCombatStep .endCombat 2 (some 1)).cc.chosenCombatDefender == none
#guard (advancedCombatStep .endCombat 2 (some 1)).cc.joinedB == 1

private def endedIntoNewCombat : FC :=
  let g := (AfterPhaseStep.requestAfter 0 1 .damage .beginCombat).run
    { singleDefenderGame 2 with joinBlk := [(9, 5)] }
  EndPhase.endCombat (reselectionRules (.pl 2)) {}
    { pending with cc.c.ps.s.g := g, cc.c.ps.s.stack := [], cc.chosenCombatDefender := some 1 }

#guard endedIntoNewCombat.pos.step == .beginCombat
#guard endedIntoNewCombat.cc.chosenCombatDefender == some 2
#guard endedIntoNewCombat.cc.joinedB == 1

private def rangedAttackDeclaration : FC :=
  let battle := { attacker with
    owner := 2, p.id := 9, p.ctrl := 2, p.ctype := 2 ^ SB.CT.battle, p.siege := true }
  let g := { singleDefenderDeclaration.cc.c.ps.s.g with
    objs := [attacker, battle], pls := List.replicate 4 player, fresh := 10 }
  { singleDefenderDeclaration with
    cc.c.ps.s.g := withCombatRanges g (fun _ => some 1)
    cc.chosenCombatDefender := none
    cc.prot := fun id => if id == 9 then some 1 else none }

private def rangedAttackRules : DeclGate.DRules :=
  { aTgts := fun _ => [.pl 1, .pl 2, .battle 9] }

#guard attackProposalOK 4 rangedAttackDeclaration [(5, .battle 9)]
#guard DeclGate.gate rangedAttackRules rangedAttackDeclaration (.attack [(5, .battle 9)])
#guard !attackProposalOK 4 rangedAttackDeclaration [(5, .pl 2)]
#guard !DeclGate.gate rangedAttackRules rangedAttackDeclaration (.attack [(5, .pl 2)])

private def rangeBeforeTurnBoundary : FC :=
  let fourPlayers := { pending.cc.c.ps.s.g with pls := List.replicate 4 player }
  let configured := withCombatRanges fourPlayers (fun _ => some 1)
  let afterDeparture := { configured with
    pls := [player, { player with lost := true }, player, player] }
  { pending with
    pos := ⟨1, 0, .cleanup⟩
    cc.atk := []
    cc.c.ps.s.g := afterDeparture
    cc.c.ps.s.stack := []
    cc.c.ps.stepDone := true }
private def skipsUntapRules : Rules :=
  { reselectionRules (.pl 2) with
    table := ⟨4, by decide⟩, skips := fun pos => pos.step == .untap }

private def advanceRangeBoundary (start : FC) : FC :=
  Canon.crun skipsUntapRules (fun _ => none) (fun _ => none) (fun _ => .graveyard)
    (fun _ => []) (fun _ _ => true) {} false [.m .pass]
    (fun _ => (3, 3)) (fun _ => []) (fun _ => none) start

private def afterSkippedUntap : FC := advanceRangeBoundary rangeBeforeTurnBoundary

#guard afterSkippedUntap.pos.turn == 2
#guard afterSkippedUntap.pos.step == .untap
#guard afterSkippedUntap.cc.c.ps.stepDone
#guard !afterSkippedUntap.cc.c.ps.s.g.evs.contains (.begin (stepCode .untap) afterSkippedUntap.pos.active)
#guard combatRangeRing 4 afterSkippedUntap.cc.c.ps.s.g == [0, 2, 3]

private def insertedCombatAfterCleanup : FC :=
  let g := (AfterPhaseStep.requestAfter 0 1 .cleanup .damage).run rangeBeforeTurnBoundary.cc.c.ps.s.g
  advanceRangeBoundary { rangeBeforeTurnBoundary with cc.c.ps.s.g := g }

private def afterEndingInsertedCombat : FC :=
  EndPhase.endCombat skipsUntapRules {} insertedCombatAfterCleanup

#guard insertedCombatAfterCleanup.pos.step == .damage
#guard combatRangeRing 4 insertedCombatAfterCleanup.cc.c.ps.s.g == [0, 1, 2, 3]
#guard afterEndingInsertedCombat.pos.turn == 2
#guard afterEndingInsertedCombat.pos.step == .untap
#guard afterEndingInsertedCombat.cc.c.ps.stepDone
#guard combatRangeRing 4 afterEndingInsertedCombat.cc.c.ps.s.g == [0, 2, 3]

end CR.CovW3_K02b
