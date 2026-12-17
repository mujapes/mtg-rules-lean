import CR.AttackTgt
import CR.Banding
import CR.GameStrike
import CR.TargetMask
import CR.GameReplace
import CR.Exalted
import CR.GameValidStackP1
import CR.GameValidStackP2
import CR.GameValidStackP3
import CR.GameValidStackP4
import CR.GameValidStackP6
import CR.GameValidStackP7
-- part 8 of CR.GameValidStack (lines 2305-2631 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.GameValidStack
open CR.Gm CR.GameValid

/-- 509.3g: inspect all current attackers, including creatures put onto the battlefield attacking. -/
def unblockedEvs (before after : CC) : List Event :=
  if before.blocksDeclared then [] else
    (after.atk.eraseDups.filter fun a => !after.blk.any (fun p => p.2 == a)).map Event.unblocked

def declEvs : CMove → CC → CC → List Event
  | .t (.attack ap _), s0, s1 => attackExertEvs s0 s1 ++ attackDeclarationEvs ap s0 s1
  | .attackAt ap _, s0, s1 => attackExertEvs s0 s1 ++ attackDeclarationEvs ap s0 s1
  | .block _ _, s0, s1 =>
    let events := blockEvs s0.blk s1.blk
    events ++ unblockedEvs s0 s1 ++ blocksAloneEvs events
  | _, _, _ => []

/-- Done by Codex (508.4). A creature already put onto the battlefield attacking
keeps its attack target across the first declaration. -/
@[simp] def priorAttackers (m : CMove) (before : CC) : List Nat :=
  match m with
  | .t (.attack _ _) | .attackAt _ _ => if before.attacksDeclared then [] else before.atk
  | _ => []

def keepPriorAttackers (m : CMove) (before after : CC) : CC :=
  let prior := priorAttackers m before
  { after with
    atk := if prior.isEmpty then after.atk else prior ++ after.atk.filter (!prior.contains ·)
    dfd := fun a => if prior.contains a then before.dfd a else after.dfd a
    retiredWalkerTargets := after.retiredWalkerTargets ++
      before.retiredWalkerTargets.filter (fun pair => prior.contains pair.1)
    ddef := fun target =>
      if prior.any (fun a => before.dfd a == target) then
        (after.ddef target).or (before.ddef target)
      else after.ddef target }

/-- At an accepted join or re-selection (508.4, 508.7), capture the new target.
A surviving link keeps its original controllers, and a retired link is never recreated
unless a move actually supplied a new assignment. -/
def battleChanges (m : CMove) (before prior result : CC) : List BattleAttack :=
  let g := result.c.ps.s.g
  let carried := before.c.ps.s.g.atkB.filter fun link => (priorAttackers m before).contains link.attacker
  let existing := carried ++ g.atkB
  let links := result.atk.filterMap fun attacker =>
    let target := result.dfd attacker
    if prior.atk.contains attacker && prior.dfd attacker == target then
      existing.find? fun link => link.attacker == attacker && target == .battle link.battle
    else battleAttack g attacker target
  retainBattleAttacks g links

/-- A snapshot captures exactly the attacker and battle supplied to it. -/
theorem battleAttack_target (g : Game) (a : Nat) (t : ATgt) (link : BattleAttack)
    (h : battleAttack g a t = some link) : link.attacker = a ∧ t = .battle link.battle := by
  cases t <;> simp only [battleAttack] at h ⊢
  case pl => contradiction
  case pw => contradiction
  case battle b =>
    cases ha : permOf g a <;> cases hb : permOf g b <;> simp [ha, hb] at h
    subst link
    exact ⟨rfl, rfl⟩

/-- Joining or redirecting a live attacker leaves only links to current targets.
A link never names a different attacker or overrides the destination used by combat. -/
theorem battleChanges_sound (m : CMove) (before prior result : CC) (link : BattleAttack)
    (h : link ∈ battleChanges m before prior result) :
    link.attacker ∈ result.atk ∧ result.dfd link.attacker = .battle link.battle ∧
      link.live result.c.ps.s.g = true := by
  simp only [battleChanges, retainBattleAttacks, List.mem_filter, List.mem_filterMap] at h
  obtain ⟨⟨attacker, ha, hl⟩, hLive⟩ := h
  split at hl
  · have hmatch := List.find?_some hl
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    exact ⟨hmatch.1 ▸ ha, by simpa [hmatch.1] using hmatch.2, hLive⟩
  · obtain ⟨hId, hBattle⟩ := battleAttack_target _ _ _ _ hl
    exact ⟨hId ▸ ha, by rwa [hId], hLive⟩

/-- An accepted new attack assignment creates its live link even if no earlier link existed. -/
theorem battleChanges_new (m : CMove) (before prior result : CC) (attacker : Nat) (link : BattleAttack)
    (ha : attacker ∈ result.atk)
    (hnew : (prior.atk.contains attacker && prior.dfd attacker == result.dfd attacker) = false)
    (hlink : battleAttack result.c.ps.s.g attacker (result.dfd attacker) = some link)
    (hLive : link.live result.c.ps.s.g = true) :
    link ∈ battleChanges m before prior result := by
  simp only [battleChanges, retainBattleAttacks, List.mem_filter, List.mem_filterMap]
  refine ⟨⟨attacker, ha, ?_⟩, hLive⟩
  simp only [hnew, Bool.false_eq_true, ite_false]
  exact hlink

/-- Record the defenders of creatures that just stopped attacking. Store the
seat snapshots so they do not retain prior game states. -/
def rememberDefenders (before after : CC) : List (Nat × Option Nat) :=
  let retired := before.atk.filter (fun a => !after.atk.contains a)
  retired.map (fun a => (a, blkDef before a)) ++
    after.retiredDef.filter (fun entry => !retired.contains entry.1)

theorem rememberDefenders_removed (before after : CC) (a : Nat)
    (hb : a ∈ before.atk) (ha : a ∉ after.atk) :
    (rememberDefenders before after).lookup a = some (blkDef before a) := by
  have lookup (seats : List Nat) (saved : List (Nat × Option Nat)) (hm : a ∈ seats) :
      (seats.map (fun b => (b, blkDef before b)) ++ saved).lookup a =
        some (blkDef before a) := by
    induction seats with
    | nil => cases hm
    | cons b rest ih =>
      by_cases he : b = a
      · subst b
        simp
      · have hrest : a ∈ rest := (List.mem_cons.mp hm).resolve_left (Ne.symm he)
        have hab : (a == b) = false := by simp [beq_iff_eq, Ne.symm he]
        simp [List.lookup, hab, ih hrest]
  unfold rememberDefenders
  apply lookup
  simp [hb, ha]

def combatControllerChanged (before after : CC) (id : Nat) : Bool :=
  let changed := (permOf before.c.ps.s.g id).any fun previous =>
    (permOf after.c.ps.s.g id).any (fun current => current.ctrl != previous.ctrl)
  let events := after.c.ps.s.g.evs.drop before.c.ps.s.g.evs.length
  changed || events.any fun
    | .ctlLost object _ => object == id
    | _ => false

/-- A change of controller removes the old planeswalker target even
when the permanent itself remains on the battlefield. -/
def retireWalkerControlTargets (before after : CC) : CC :=
  let removed := before.atk.filterMap fun attacker =>
    match before.dfd attacker with
    | .pw walker =>
      if combatControllerChanged before after walker then some (attacker, walker) else none
    | _ => none
  { after with retiredWalkerTargets := after.retiredWalkerTargets ++ removed }

theorem walker_control_loss_retires_target (before after : CC) (attacker walker controller : Nat)
    (attacking : attacker ∈ before.atk) (target : before.dfd attacker = .pw walker)
    (changed : .ctlLost walker controller ∈ after.c.ps.s.g.evs.drop before.c.ps.s.g.evs.length) :
    (attacker, walker) ∈ (retireWalkerControlTargets before after).retiredWalkerTargets := by
  unfold retireWalkerControlTargets
  apply List.mem_append_right
  refine List.mem_filterMap.mpr ⟨attacker, attacking, ?_⟩
  have changeLogged : (after.c.ps.s.g.evs.drop before.c.ps.s.g.evs.length).any (fun
      | .ctlLost id _ => id == walker
      | _ => false) = true :=
    List.any_eq_true.mpr ⟨.ctlLost walker controller, changed, by simp⟩
  simp [target, combatControllerChanged, changeLogged]

theorem changed_walker_controller_retires_target (before after : CC) (attacker walker : Nat)
    (attacking : attacker ∈ before.atk) (target : before.dfd attacker = .pw walker)
    (previous current : SB.Perm) (old : permOf before.c.ps.s.g walker = some previous)
    (new : permOf after.c.ps.s.g walker = some current) (changed : current.ctrl ≠ previous.ctrl) :
    (attacker, walker) ∈ (retireWalkerControlTargets before after).retiredWalkerTargets := by
  unfold retireWalkerControlTargets
  apply List.mem_append_right
  refine List.mem_filterMap.mpr ⟨attacker, attacking, ?_⟩
  simp [target, combatControllerChanged, old, new, changed]

/-- When a resolving move changes the controller of an attacking or
blocking creature, remove its old combat role before processing new entries. -/
def pruneChangedCreatureControllers (checkOnly : Bool) (before after : CC) : CC :=
  let kept := fun id => !combatControllerChanged before after id
  let attackers := after.atk.filter (fun id => !before.atk.contains id || kept id)
  { after with
    atk := if checkOnly then after.atk else attackers
    blk := if checkOnly then after.blk else after.blk.filter (fun pair =>
      (!(before.blk.any (·.1 == pair.1)) || kept pair.1) && attackers.contains pair.2)
    bands := if checkOnly then after.bands else after.bands.map (·.filter attackers.contains) }

theorem unchanged_attacker_retained (before after : CC) (id : Nat)
    (attacking : id ∈ after.atk) (same : combatControllerChanged before after id = false) :
    id ∈ (pruneChangedCreatureControllers false before after).atk := by
  simp [pruneChangedCreatureControllers, attacking, same]

theorem changed_attacker_controller_removed (before after : CC) (id : Nat)
    (attacking : id ∈ before.atk) (previous current : SB.Perm)
    (old : permOf before.c.ps.s.g id = some previous)
    (new : permOf after.c.ps.s.g id = some current) (changed : current.ctrl ≠ previous.ctrl) :
    id ∉ (pruneChangedCreatureControllers false before after).atk := by
  simp [pruneChangedCreatureControllers, attacking, combatControllerChanged, old, new, changed]

/-- Compare the logs at the boundaries of this move. A creature that
regenerated before the move can still join combat now. -/
def pruneRegenerated (before after : CC) : CC :=
  let kept := fun id => !(regeneratedSince before.c.ps.s.g after.c.ps.s.g id)
  let attackers := after.atk.filter kept
  { after with atk := attackers, blk := after.blk.filter (fun b => kept b.1 && attackers.contains b.2),
               bands := after.bands.map (·.filter attackers.contains) }

theorem pruneRegenerated_attacker (before after : CC) (id : Nat) :
    id ∈ (pruneRegenerated before after).atk ↔ id ∈ after.atk ∧
      regeneratedSince before.c.ps.s.g after.c.ps.s.g id = false := by
  simp [pruneRegenerated]

def CMove.apply (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (m : CMove) (s : CC) : CC :=
  let s1 := m.apply0 R ctr cpy dest tgt legal X s
  let prior := keepPriorAttackers m s (logC (declEvs m s s1) s1)
  let targets := retireWalkerControlTargets s prior
  let retained := pruneChangedCreatureControllers (isChk m) s targets
  let result := prune (pruneRegenerated s (absorbM m retained))
  let g := result.c.ps.s.g
  { result with
    c := setGame { g with atkB := if isChk m then g.atkB else battleChanges m s retained result } result.c
    retiredDef := rememberDefenders s result }

/-- everything in combat is a permanent on the battlefield, and every block names an attacker -/
def CombatOK (s : CC) : Prop :=
  (∀ a ∈ s.atk, onBfId s.c.ps.s.g a = true) ∧
  (∀ b ∈ s.blk, onBfId s.c.ps.s.g b.1 = true ∧ b.2 ∈ s.atk)

theorem prune_ok (s : CC) : CombatOK (prune s) := by
  refine ⟨fun a ha => (List.mem_filter.mp ha).2, fun b hb => ?_⟩
  simp only [prune, List.mem_filter, Bool.and_eq_true, List.contains_iff_mem] at hb
  exact ⟨hb.2.1, List.mem_filter.mpr hb.2.2⟩

/-- THEOREM: after every move, combat only contains permanents on the battlefield and blocks
always name a current attacker (506.4, 509.1a) -/
theorem cmove_combat (R ctr cpy dest tgt legal X) (m : CMove) (s : CC) :
    CombatOK (m.apply R ctr cpy dest tgt legal X s) := prune_ok _

/-- every block names a declared attacker and was made by an untapped defending creature -/
def BlocksOK (s : CC) : Prop := ∀ b ∈ s.blk, b.2 ∈ s.atk

theorem cmove_blocks (R ctr cpy dest tgt legal X) (m : CMove) (s : CC) (h : BlocksOK s) :
    BlocksOK (m.apply0 R ctr cpy dest tgt legal X s) := by
  cases m with
  | t m =>
    cases m with
    | attack ap as => intro b hb; cases hb
    | cleanup => intro b hb; cases hb
    | base _ => exact h
    | untap _ => exact h
    | damage _ _ => exact h
    | check _ _ => exact h
  | fight _ _ => simp only [CMove.apply0]; split <;> exact h
  | draw _ => exact h
  | protect _ _ _ => simp only [CMove.apply0]; split <;> exact h
  | block dp B =>
    intro b hb
    have h1 := (List.mem_filter.mp hb).2
    simp only [Option.any_eq_true] at h1
    obtain ⟨d, _, h2⟩ := h1
    simp only [eligibleB, List.contains_iff_mem, List.mem_flatMap, List.mem_map] at h2
    obtain ⟨_, _, a, ha, e⟩ := h2
    rw [← e]; exact ha
  | attackAt _ _ => intro b hb; cases hb
  | band _ _ => exact h

/-- declared attackers really were eligible when declared (508.1a) -/
theorem attackers_eligible (ap : Nat) (as : List Nat) (g : Game) :
    ∀ a ∈ attackersOK ap as g, a ∈ eligible g ap := by
  intro a ha; simp only [attackersOK, List.mem_filter, List.contains_iff_mem] at ha; exact ha.2

theorem cmove_ok0 (R ctr cpy dest tgt legal X) (m : CMove) (s : CC) (h : Inv s.c) (h6 : Valid₆ s.c.ps.s) :
    Inv (m.apply0 R ctr cpy dest tgt legal X s).c ∧ Valid₆ (m.apply0 R ctr cpy dest tgt legal X s).c.ps.s := by
  cases m with
  | t m =>
    have := tplayT_ok R ctr cpy dest tgt legal [m] s.c h h6
    cases m <;> exact this
  | block dp B => exact ⟨h, h6⟩
  | band _ _ => exact ⟨h, h6⟩
  | protect _ _ _ =>
    simp only [CMove.apply0]
    split
    · exact ⟨setGame_inv _ _ h rfl rfl rfl,
        v6_of_back _ _ (keeps_of_map _ _ rfl) (fun x hx _ => hx) h6⟩
    · exact ⟨h, h6⟩
  | attackAt ap as =>
    have r := tplayT_ok R ctr cpy dest tgt legal
      [.attack ap ((as.filter fun x => atkTgtOK s.c.ps.s.g s.prot R.table.n ap x.2).map (·.1))] s.c h h6
    simp only [CMove.apply0, atkSet]
    exact ⟨setGame_inv _ _ r.1 rfl rfl rfl, v6_of_back _ _ (keeps_of_map _ _ rfl) (fun x hx _ => hx) r.2⟩
  | draw ap =>
    have f := drawC_facts X ap s.c.ps.s.g h.1
    have hw : WinOK (setGame (drawC X ap s.c.ps.s.g) s.c).ps.s := by
      refine ⟨?_, f.2.2.2 h.2.1.2.1, h.2.1.2.2⟩
      intro x hx hsp
      obtain ⟨o, ho, hid, hz⟩ := h.2.1.1 x hx hsp
      obtain ⟨o', ho', hid', hz'⟩ := f.2.1 o ho hz
      exact ⟨o', ho', hid'.trans hid, hz'⟩
    have w := window_valid4 R.abil R.table.n ap _ hw
    refine ⟨⟨window_valid R.abil _ _ _ f.1, ⟨w.1, w.2, ?_⟩, window_tokens R.abil _ _ _⟩, ?_⟩
    · intro v hv
      have e : (window (wsys R.abil) R.table.n ap (setGame (drawC X ap s.c.ps.s.g) s.c).ps.s).pend = [] :=
        (game_window_ready R.abil R.table.n ap (setGame (drawC X ap s.c.ps.s.g) s.c).ps.s).2
      simp only [CMove.apply0] at hv; rw [e] at hv; cases hv
    · exact window_v6 R.abil _ _ _ (v6_of_back s.c.ps.s _ f.2.2.1 (fun x hx _ => hx) h6)
  | fight dp asg =>
    show Inv (CMove.apply0 R ctr cpy dest tgt legal X (.fight dp asg) s).c ∧ _
    simp only [CMove.apply0]; split
    · exact damageR_ok X _ _ s.c h h6
    · exact ⟨h, h6⟩


/-- 508.3a/509.3: logging declaration events changes no invariant (only the event log grows) -/
theorem logC_ok (es : List Event) (s : CC) (h : Inv s.c ∧ Valid₆ s.c.ps.s) :
    Inv (logC es s).c ∧ Valid₆ (logC es s).c.ps.s :=
  ⟨setGame_inv _ s.c h.1 rfl rfl rfl, v6_of_back s.c.ps.s _ (keeps_of_map _ _ rfl) (fun x hx _ => hx) h.2⟩

theorem cmove_ok (R ctr cpy dest tgt legal X) (m : CMove) (s : CC) (h : Inv s.c) (h6 : Valid₆ s.c.ps.s) :
    Inv (m.apply R ctr cpy dest tgt legal X s).c ∧ Valid₆ (m.apply R ctr cpy dest tgt legal X s).c.ps.s :=
  by
    have valid := logC_ok (declEvs m s (m.apply0 R ctr cpy dest tgt legal X s)) _ (cmove_ok0 R ctr cpy dest tgt legal X m s h h6)
    exact ⟨setGame_inv _ _ valid.1 rfl rfl rfl,
      v6_of_back _ _ (keeps_of_map _ _ rfl) (fun x hx _ => hx) valid.2⟩


/-- THEOREM (510.1): damage a fight deals is all-or-nothing: if anything is dealt, every
entry follows the declared blocks and every attacker's and blocker's amounts are legal -/
theorem fight_follows (g : Game) (ds atk : List Nat) (blk : List (Nat × Nat)) (dp : Nat → ATgt) (asg : List (Nat × Tgt × Nat))
    (hne : fightAsg g ds atk blk dp asg ≠ []) :
    fightAsg g ds atk blk dp asg = asg ∧ (∀ e ∈ asg, ds.contains e.1 = true ∧ combatLegal atk blk dp e = true) ∧
      amountsOKC g ds atk blk dp asg = true := by
  unfold fightAsg at *
  split at hne
  · rename_i h
    have h' := h
    simp only [Bool.and_eq_true, List.all_eq_true] at h'
    exact ⟨if_pos h, fun e he => by simpa using h'.1 e he, h'.2⟩
  · exact absurd rfl hne

/-- 510.4: never a third combat damage step -/
theorem no_third_fight (R ctr cpy dest tgt legal X) (dp asg) (s : CC) (h : 2 ≤ s.stage) :
    CMove.apply0 R ctr cpy dest tgt legal X (.fight dp asg) s = s := by
  simp only [CMove.apply0]; rw [if_neg (by omega)]

/-- a new attack declaration and the cleanup step both start combat afresh (stage 0) -/
theorem attack_resets (R ctr cpy dest tgt legal X) (ap as) (s : CC) :
    (CMove.apply0 R ctr cpy dest tgt legal X (.t (.attack ap as)) s).stage = 0 := rfl

theorem cleanup_resets (R ctr cpy dest tgt legal X) (s : CC) :
    (CMove.apply0 R ctr cpy dest tgt legal X (.t .cleanup) s).stage = 0 ∧
    (CMove.apply0 R ctr cpy dest tgt legal X (.t .cleanup) s).atk = [] := ⟨rfl, rfl⟩

/-! ## 614.6 zone-change replacement on effects ("exile it instead"): a rewrite of the effect
itself, so every invariant proven for effects holds for the replaced one too -/

def _root_.CR.GameValid.EffI.replZ (f : Nat → Zone → Zone) : EffI → EffI
  | .leave t z => .leave t (f t z)
  | .first q z => .first q (f 0 z)     -- mill/discard/search: card-independent replacement ("exile instead")
  | .move t z => .move t (f t z)
  | .fromOut pl q z => .fromOut pl q (f 0 z)   -- 614.6: "put ... instead" applies to cards coming in too
  | .seq a b => .seq (a.replZ f) (b.replZ f)
  | .under e pl => .under (e.replZ f) pl
  | .bind e k => .bind (e.replZ f) (fun n => (k n).replZ f)
  | .choose pl k imp d n fe o => .choose pl k imp d n fe (fun i => (o i).replZ f)
  | .look r k => .look r (fun i => (k i).replZ f)
  | .lookToken r k => .lookToken r (fun i => (k i).replZ f)
  | .destroy t rz => .destroy t (fun z => f t (rz z))   -- R13: 614.6 "exile it instead" also replaces where a destroyed permanent goes
  | .sacrifice t rz => .sacrifice t (fun z => f t (rz z))
  | e => e

/-- 614.6: a replaced move goes where the replacement says (unless that would be the stack) -/
theorem replZ_leave (f : Nat → Zone → Zone) (g : Game) (t : Nat) (z : Zone) (h : f t z ≠ .stack)
    (h' : f t z ≠ .outside) :
    ((EffI.leave t z).replZ f).run g = StickerClock.renewMoved g (moveBf g t (f t z)) := by
  simp [EffI.replZ, EffI.run, h, h']

/-- with no replacement, effects are untouched -/
theorem replZ_id : ∀ (e : EffI), e.replZ (fun _ z => z) = e
  | .leave _ _ => rfl
  | .first _ _ => rfl
  | .move _ _ => rfl
  | .seq a b => by simp [EffI.replZ, replZ_id a, replZ_id b]
  | .prims _ _ => rfl
  | .primsK _ _ => rfl
  | .token _ => rfl
  | .tokenOf _ => rfl
  | .offerCopy _ _ => rfl
  | .prepareCopy _ _ => rfl
  | .emblem _ => rfl
  | .tap _ _ => rfl
  | .control _ _ => rfl
  | .desig _ _ _ => rfl
  | .destroy _ _ => rfl
  | .sacrifice _ _ => rfl
  | .animate _ => rfl
  | .typeC _ _ _ _ _ _ _ _ => rfl
  | .joinAtk _ _ _ => rfl
  | .fromOut _ _ _ => rfl
  | .book _ _ => rfl
  | .gen _ _ _ _ => rfl
  | .lose _ => rfl
  | .delay _ _ _ _ _ => rfl
  | .attach _ _ => rfl
  | .attachP _ _ => rfl
  | .putOnto _ _ => rfl
  | .putOntoC _ => rfl
  | .bottom _ _ => rfl
  | .arrange _ _ _ _ _ => rfl
  | .draw _ => rfl
  | .under e _ => by simp [EffI.replZ, replZ_id e]
  | .bind e k => by
      simp only [EffI.replZ, replZ_id e]; congr 1; funext n; exact replZ_id (k n)
  | .choose pl k imp d n fe o => by
      simp only [EffI.replZ]; congr 1; funext i; exact replZ_id (o i)
  | .look r k => by
      simp only [EffI.replZ]; congr 1; funext i; exact replZ_id (k i)
  | .lookToken r k => by
      simp only [EffI.replZ]; congr 1; funext i; exact replZ_id (k i)

/-- a card table with replacements applied is still a card table: the main theorem covers it -/
theorem replaced_game_ok (R : Rules) (f : Nat → Zone → Zone) (ctr cpy dest tgt legal) (ms : List TMove) (c : CS)
    (h : Inv c) (h6 : Valid₆ c.ps.s) :
    let R' := { R with eff := fun x => (R.eff x).replZ f }
    Inv (tplayT R' ctr cpy dest tgt legal ms c) ∧ Valid₆ (tplayT R' ctr cpy dest tgt legal ms c).ps.s :=
  tplayT_ok _ ctr cpy dest tgt legal ms c h h6

/-- 614.6 on SBA deaths: a dying permanent goes where its replacement says (exile, hand,
library), otherwise to the graveyard; it never stays on the battlefield or reaches the stack -/
theorem death_replaced (V : SB.G) (o : GO) (hb : onBf o = true) (hd : SB.dies V o.p = true) (hrg : V.dout o.p.id = 0) :
    Gm.act V o = some { o with zone := dieZ o, cvo := none, rgn := [], partOf := none, p := (leaveP o { o.p with ctrl := o.owner }).reborn } := by
  simp [Gm.act, hb, hd, hrg]

theorem death_exiled (V : SB.G) (o : GO) (hb : onBf o = true) (hd : SB.dies V o.p = true) (hrg : V.dout o.p.id = 10 + ReplGame.zc .exile) :
    ∃ o', Gm.act V o = some o' ∧ o'.zone = .exile := by
  have h1 : (V.dout o.p.id == 1) = false := by rw [hrg]; rfl
  have h2 : (V.dout o.p.id == 2) = false := by rw [hrg]; rfl
  have h3 : (V.dout o.p.id == 3) = false := by rw [hrg]; rfl
  refine ⟨_, by simp only [Gm.act, hb, hd, if_true, h1, h2, h3, Bool.false_and, Bool.false_eq_true, if_false]; rfl, ?_⟩
  rw [hrg]; rfl

/-! ## THE HEADLINE: a whole game from a fresh start -/

def cplay (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (ms : List CMove) (s : CC) : CC :=
  ms.foldl (fun s m => m.apply R ctr cpy dest tgt legal X s) s

/-- the complete validity statement for one state -/
def AllValid (s : CC) : Prop := Inv s.c ∧ Valid₆ s.c.ps.s ∧ CombatOK s

theorem cplay_ok (R ctr cpy dest tgt legal X) : ∀ (ms : List CMove) (s : CC), ms ≠ [] →
    Inv s.c → Valid₆ s.c.ps.s → AllValid (cplay R ctr cpy dest tgt legal X ms s)
  | [], _, h, _, _ => absurd rfl h
  | [m], s, _, h, h6 =>
    have r := cmove_ok R ctr cpy dest tgt legal X m s h h6
    ⟨r.1, r.2, cmove_combat R ctr cpy dest tgt legal X m s⟩
  | m :: m' :: ms, s, _, h, h6 =>
    have r := cmove_ok R ctr cpy dest tgt legal X m s h h6
    cplay_ok R ctr cpy dest tgt legal X (m' :: ms) (m.apply R ctr cpy dest tgt legal X s)
      (List.cons_ne_nil _ _) r.1 r.2

/-- MAIN THEOREM. Start a game with objects numbered 0..n-1, nothing on the stack, no tokens.
Then for ANY card pool written in the effect language (with counters, copies, targets,
replacement and prevention effects, draw replacements) and ANY sequence of inputs — casting,
activating, mana, passing priority, untap, draw, attacks, blocks, first/double-strike combat
damage, SBA checks, cleanup — every reachable state is valid:
* object ids are unique and below the id counter (400.7),
* every spell entry on the stack has its card on the stack, and every card on the stack has its entry,
* no token exists outside the battlefield and none is ever on the stack (111.7, 704.5d),
* no ability waits to be put on the stack across a priority window,
* combat only holds permanents on the battlefield, and every block names a current attacker. -/
theorem no_invalid_game_state (R ctr cpy dest tgt legal X) (ms : List CMove) (s : CC) (hms : ms ≠ [])
    (hid : s.c.ps.s.g.objs.map (·.p.id) = List.range s.c.ps.s.g.objs.length)
    (hf : s.c.ps.s.g.fresh = s.c.ps.s.g.objs.length) (hst : s.c.ps.s.stack = []) (hp : s.c.ps.s.pend = [])
    (ht : ∀ o ∈ s.c.ps.s.g.objs, o.token = false) (hz : ∀ o ∈ s.c.ps.s.g.objs, o.zone ≠ .stack)
    (hn : ∀ o ∈ s.c.ps.s.g.objs, o.zone ≠ .outside) :
    AllValid (cplay R ctr cpy dest tgt legal X ms s) :=
  cplay_ok R ctr cpy dest tgt legal X ms s hms (start_inv s.c hid hf hst hp ht hn)
    (fun o ho hzs => absurd hzs (hz o ho))

/-! ## priority bookkeeping stays in range (117) -/

def PrioOK (n : Nat) (c : CS) : Prop := c.ps.holder < n ∧ c.ps.active < n ∧ c.ps.passes < n

theorem gpass_prio (t : CR.Table) (abil eff) (c : CS) (h : PrioOK t.n c) :
    PrioOK t.n { c with ps := gpassPrepared t abil eff c.ps } := by
  unfold PrioOK gpassPrepared; split
  · rename_i hlt
    exact ⟨passNext_lt t c.ps.s.g c.ps.holder, h.2.1, Nat.lt_of_lt_of_le hlt (passLimit_le _ _)⟩
  · split
    · exact ⟨h.1, h.2.1, t.hn⟩
    · exact ⟨resolutionPriority_lt t _ c.ps.active h.2.1, h.2.1, t.hn⟩

theorem cast_prio (cost sorc mp) (c : CS) (pl i n : Nat) (hn : 0 < n) (h : PrioOK n c) :
    PrioOK n (Gm.cast cost sorc mp c pl i) := by
  unfold Gm.cast
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  exact ⟨h.1, h.2.1, hn⟩

theorem activate_prio (abil m) (c : CS) (pl src k n : Nat) (cs : List Nat) (hn : 0 < n) (h : PrioOK n c) :
    PrioOK n (activate abil m c pl src k cs) := by
  refine activate_ind abil m c pl src k cs (fun r => PrioOK n r) h ?_ ?_
  · rcases handAct_cases abil m c pl src k with e | ⟨a, p', e⟩ <;> rw [e]
    · exact h
    · exact ⟨h.1, h.2.1, hn⟩
  · intro a g0 p' _; exact ⟨h.1, h.2.1, hn⟩

theorem activateMana_prio (mab paying) (c : CS) (pl src k n : Nat) (h : PrioOK n c) :
    PrioOK n (activateMana mab paying c pl src k) := by
  unfold activateMana
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  split; · exact h
  exact h

theorem cmove_prio0 (R ctr cpy dest tgt legal X) (m : CMove) (s : CC) (h : PrioOK R.table.n s.c) :
    PrioOK R.table.n (m.apply0 R ctr cpy dest tgt legal X s).c := by
  have hn := R.table.hn
  cases m with
  | t m =>
    cases m with
    | base m =>
      cases m with
      | cast pl i => exact (show PrioOK R.table.n ((Move.cast pl i).apply R s.c) from Move.cast_cases (PrioOK R.table.n) R s.c pl i h (xsCast_cases (PrioOK R.table.n) R pl s.c _ (cast_prio _ _ _ s.c pl i _ hn h) (fun _ _ _ => have h' := cast_prio _ _ _ s.c pl i _ hn h; ⟨h'.1, h'.2.1, h'.2.2⟩)))
      | act pl src k cs => exact activate_prio _ _ s.c pl src k _ cs hn h
      | mana pl src k paying => exact activateMana_prio _ _ s.c pl src k _ h
      | pass => exact gpass_prio _ _ _ _ (by
          rcases wardPay_cases R s.c with e | ⟨x, rest, P, S, _, _, _, _, _, e⟩ <;> rw [e] <;> exact h)
    | untap _ => exact h
    | cleanup => exact h
    | attack _ _ => exact h
    | damage _ _ => exact h
    | check _ _ => exact h
  | block _ _ => exact h
  | attackAt _ _ => exact h
  | fight _ _ => simp only [CMove.apply0]; split <;> exact h
  | draw _ => exact h
  | band _ _ => exact h
  | protect _ _ _ => simp only [CMove.apply0]; split <;> exact h


theorem cmove_prio (R ctr cpy dest tgt legal X) (m : CMove) (s : CC) (h : PrioOK R.table.n s.c) :
    PrioOK R.table.n (m.apply R ctr cpy dest tgt legal X s).c :=
  cmove_prio0 R ctr cpy dest tgt legal X m s h

end CR.GameValidStack
