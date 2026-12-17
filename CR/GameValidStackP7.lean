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
import CR.ShieldMerge
import CR.ExtStore
import CR.DmgLoop
import CR.ReplDmg
-- part 7 of CR.GameValidStack (lines 1976-2304 of the pre-split file; kernel/notes/module-splits.md)

namespace CR.GameValidStack
open CR.Gm CR.GameValid

/-- 616.1 with reword 86: the player who chooses among replacement effects for one combat damage
event (dealer, recipient, amount): the affected player (the damaged player, or the controller
of the damaged permanent); if no affected object exists, the controller of the source that
generates the event (reword 86), seat 0 if that is gone too -/
def chooser (g : Game) (a : Nat × Tgt × Nat) : Nat :=
  match a.2.1 with
  | .pl p => p
  | .obj t => match permOf g t with
    | some o => o.ctrl
    | none => ((permOf g a.1).map (·.ctrl)).getD 0

/-- Each absorb instance supplies a separate ordinary prevention row.
Rows are rebuilt for each source and each damage event, without spending
a shield for later events. -/
def absorbCombatRows (amounts : Game → GO → List Nat)
    (g : Game) (source firstTag : Nat) : List (Rep Prim) :=
  let instances := (g.objs.filter onBf).flatMap fun o => (amounts g o).map (o.p.id, ·)
  instances.zipIdx.map fun ((target, amount), index) =>
    ReplGame.unP 0 source (ReplGame.absorbRow g (firstTag + index) target amount)

def combatReplacements (X : RCtx) (g : Game) (source : SB.Perm) : List (Rep Prim) :=
  let previous := X.reps g source
  previous ++ absorbCombatRows ReplGame.absorbAmounts g source.id (ReplGame.offOf previous)

/-- A lifelink source with several recipients gains life once for
all its damage in the step. Other sources retain their per-event results. -/
def batchedLifelinkSources (g : Game) (events : List (Nat × Tgt × Nat)) : List Nat :=
  (events.map (·.1)).eraseDups.filter fun source =>
    (srcOf g source).has SB.Flag.lifelink &&
      1 < (events.filter (fun event => event.1 == source && event.2.2 != 0)).length

def applyCombatDamage (X : RCtx) (base : Game) (batched : List Nat)
    (current : Game) (assignment : Nat × Tgt × Nat) : Game :=
  let source := srcOf base assignment.1
  let results := if batched.contains assignment.1 then
    { source with kw := source.kw ^^^ (source.kw &&& (2 ^ SB.Flag.lifelink)) } else source
  ReplDmg.primGR results (X.pick (chooser base assignment))
    (combatReplacements X base source) assignment.1 current (toPrim assignment)

def dealtBy (source : Nat) (events : List Event) : Nat :=
  (events.map fun event => match event with
    | .dmgObj dealer _ amount | .dmgPl dealer _ amount _ =>
      if dealer == source then amount else 0
    | _ => 0).sum

theorem dealtBy_append (source : Nat) (before after : List Event) :
    dealtBy source (before ++ after) = dealtBy source before + dealtBy source after := by
  simp [dealtBy, List.sum_append]

def applyBatchedLifelink (base : Game) (dealt : List Event)
    (current : Game) (source : Nat) : Game :=
  gainFromDamage source current (srcOf base source).ctrl (dealtBy source dealt)

def combatDamageEvents (g : Game) (dealers : List Nat)
    (assignments : List (Nat × Tgt × Nat)) : List (Nat × Tgt × Nat) :=
  shMerge g (mergeDamageAssignments (assignments.filter (dealsNow g dealers))) []

/-- Resolve the simultaneous damage assignments and then apply one
lifelink result per source that dealt damage to several recipients. -/
def damageStepR (X : RCtx) (g : Game) (dealers : List Nat) (asg : List (Nat × Tgt × Nat)) : Game :=
  let events := combatDamageEvents g dealers asg
  let batched := batchedLifelinkSources g events
  let dealt := events.foldl (applyCombatDamage X g batched) g
  let newEvents := dealt.evs.drop g.evs.length
  batched.foldl (applyBatchedLifelink g newEvents) dealt

theorem damageStepR_dkeeps (X : RCtx) (g : Game) (ds asg) :
    DKeeps g (damageStepR X g ds asg) := by
  unfold damageStepR
  dsimp only
  exact (foldl_dkeeps _ (fun h a => ReplDmg.primGR_dkeeps _ _ _ _ h _) _ g).trans
    (foldl_dkeeps _ (fun h source => gainFromDamage_dkeeps source h _ _) _ _)

/-- 609.7b/614.2 (R26, GAPS 327): the replacement and prevention effects applied to one combat damage
event are the ones that apply to damage from THAT source (RCtx.reps reads the source as it deals the
damage); with none for this source the damage is dealt unmodified -/
theorem dmg_src_noreps (X : RCtx) (g h : Game) (a : Nat × Tgt × Nat) (hr : X.reps g (srcOf g a.1) = []) :
    primRD (srcOf g a.1) (X.pick (chooser g a)) (X.reps g (srcOf g a.1)) a.1 h (toPrim a) = primD (srcOf g a.1) a.1 h (toPrim a) := by
  rw [hr]; exact rd_none _ _ [] a.1 h (toPrim a) (fun r hr => by cases hr)

theorem primR_zt (pick) (rs : List (Rep Prim)) (src : Nat) (g : Game) (q : Prim) :
    (primR pick rs src g q).objs.map zt = g.objs.map zt := by
  unfold primR; split
  · rfl
  · exact prim_zt src g _

theorem runPrimsR_facts (pick) (rs : List (Rep Prim)) (src : Nat) : ∀ (ps : List Prim) (g : Game),
    (runPrimsR pick rs src g ps).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧
    g.fresh ≤ (runPrimsR pick rs src g ps).fresh ∧ (runPrimsR pick rs src g ps).objs.map zt = g.objs.map zt
  | [], g => ⟨rfl, Nat.le_refl _, rfl⟩
  | q :: qs, g => by
    have ih := runPrimsR_facts pick rs src qs (primR pick rs src g q)
    have hf : g.fresh ≤ (primR pick rs src g q).fresh := by
      unfold primR; split
      · exact Nat.le_refl _
      · exact (prim_keeps_ids src g _).2
    simp only [runPrimsR, List.foldl_cons] at ih ⊢
    exact ⟨ih.1.trans (primR_keeps_ids pick rs src g q), Nat.le_trans hf ih.2.1, ih.2.2.trans (primR_zt pick rs src g q)⟩

theorem dmgFold_facts (X : RCtx) (g0 : Game) : ∀ (l : List (Nat × Tgt × Nat)) (g : Game),
    (l.foldl (fun h a => primR (X.pick (chooser g0 a)) (X.reps g0 (srcOf g0 a.1)) a.1 h (toPrim a)) g).objs.map (fun o => (o.p.id, o.zone)) = g.objs.map (fun o => (o.p.id, o.zone)) ∧
    g.fresh ≤ (l.foldl (fun h a => primR (X.pick (chooser g0 a)) (X.reps g0 (srcOf g0 a.1)) a.1 h (toPrim a)) g).fresh ∧
    (l.foldl (fun h a => primR (X.pick (chooser g0 a)) (X.reps g0 (srcOf g0 a.1)) a.1 h (toPrim a)) g).objs.map zt = g.objs.map zt
  | [], g => ⟨rfl, Nat.le_refl _, rfl⟩
  | a :: l, g => by
    have ih := dmgFold_facts X g0 l (primR (X.pick (chooser g0 a)) (X.reps g0 (srcOf g0 a.1)) a.1 g (toPrim a))
    have e := runPrimsR_facts (X.pick (chooser g0 a)) (X.reps g0 (srcOf g0 a.1)) a.1 [toPrim a] g
    simp only [runPrimsR, List.foldl_cons, List.foldl_nil] at e
    simp only [List.foldl_cons]
    exact ⟨ih.1.trans e.1, Nat.le_trans e.2.1 ih.2.1, ih.2.2.trans e.2.2⟩

theorem damageR_ok (X : RCtx) (ds asg) (c : CS) (h : Inv c) (h6 : Valid₆ c.ps.s) :
    Inv (setGame (damageStepR X c.ps.s.g ds asg) c) ∧ Valid₆ (setGame (damageStepR X c.ps.s.g ds asg) c).ps.s := by
  have f := damageStepR_dkeeps X c.ps.s.g ds asg
  exact ⟨setGame_inv_of_fresh_le _ c h f.ids f.fresh f.zt, v6_of_back c.ps.s _ (keeps_of_map _ _ f.ids.symm) (fun x hx _ => hx) h6⟩

structure CC where
  c   : CS
  atk : List Nat := []
  blk : List (Nat × Nat) := []
  stage : Nat := 0                 -- 510.4: damage steps already dealt this combat
  snapFS : List Nat := []
  snapDS : List Nat := []
  dfd : Nat → ATgt := fun _ => .pl 0  -- 506.2/508.1b: the player, planeswalker or battle each attacker attacks
  prot : Nat → Option Nat := fun _ => none  -- 310.9: the protector of each battle (none = not a protected battle)
  bands : List (List Nat) := []    -- 702.22c: attacking bands (declared with the attack)
  ddef : ATgt → Option Nat := fun _ => none   -- 508.5: the defending player behind each attack target, as at declaration
  joined : Nat := 0   -- 508.4: how many Game.joinAtk entries combat has already absorbed
  joinedB : Nat := 0   -- W3b (509.4): how many Game.joinBlk entries combat has already absorbed
  joinedR : Nat := 0   -- W3b (508.7): how many Game.reatk entries combat has already absorbed
  attacksDeclared : Bool := false  -- 508.1: the attack declaration has been processed
  blocksDeclared : Bool := false   -- 509.3g: the explicit blocker declaration has been processed
  retiredDef : List (Nat × Option Nat) := [] -- 805.10e: last defender of a removed attacker
  retiredWalkerTargets : List (Nat × Nat) := [] -- 506.4c: removed planeswalker targets, by attacker
  chosenCombatDefender : Option Nat := none -- 508.7d: a chosen single defender for this combat

/-- 702.22c/d: a declared band is accepted if it has 2+ distinct attacking members, none already
in a band, at most one without banding, all attacking the same player/planeswalker/battle -/
def addBand (g : Game) (atk : List Nat) (dfd : Nat → ATgt) (acc : List (List Nat)) (b : List Nat) : List (List Nat) :=
  if decide (2 ≤ b.length) && b.eraseDups.length == b.length && b.all atk.contains &&
     b.all (fun a => !acc.any (·.contains a)) &&
     Band.bandOK (fun a => (permOf g a).any (·.has SB.Flag.banding)) b &&
     b.all (fun a => dfd a == dfd (b.headD 0))
  then acc ++ [b] else acc

inductive CMove where
  | t (m : TMove)
  | block (dp : Nat) (B : List (Nat × Nat))
  | attackAt (ap : Nat) (as : List (Nat × ATgt))   -- 508.1b: (attacker, what it attacks)
  | draw (ap : Nat)
  | fight (dp : Nat) (asg : List (Nat × Tgt × Nat))
  | protect (who b pl : Nat)   -- 310.12a: player who, the Siege battle b's controller, names its protector pl
  | band (ap : Nat) (bs : List (List Nat))   -- 702.22c: the attacking player forms bands

def attackersOK (ap : Nat) (as : List Nat) (g : Game) : List Nat := as.filter (eligible g ap).contains

/-- 506.4: an attacking or blocking creature remains a creature on the battlefield and is not a battle -/
def onBfId (g : Game) (i : Nat) : Bool :=
  g.objs.any fun o => o.p.id == i && onBf o && o.p.isCreature && !o.p.hasType SB.CT.battle

private def livePlaneswalker (g : Game) (walker : Nat) : Bool :=
  (permOf g walker).any (·.pw)

private def rememberRemovedWalkers (s : CC) (attackers : List Nat) : List (Nat × Nat) :=
  attackers.filterMap fun attacker =>
    match s.dfd attacker with
    | .pw walker =>
      if s.retiredWalkerTargets.contains (attacker, walker) ||
          !livePlaneswalker s.c.ps.s.g walker then some (attacker, walker) else none
    | _ => none

/-- 506.4: a permanent that left the battlefield (or became a new object) or stopped being a
creature is removed from combat -/
def prune (s : CC) : CC :=
  let a' := s.atk.filter (onBfId s.c.ps.s.g)
  { s with atk := a', blk := s.blk.filter fun b => onBfId s.c.ps.s.g b.1 && a'.contains b.2,
           bands := s.bands.map (·.filter a'.contains)
           retiredWalkerTargets := rememberRemovedWalkers s a' }   -- 702.22f: removed from combat, removed from its band

/-- 506.4: a creature that becomes a battle leaves the attack and block lists. -/
theorem prune_battle_removed (s : CC) (i : Nat)
    (h : ∀ o ∈ s.c.ps.s.g.objs, o.p.id = i → o.p.hasType SB.CT.battle = true) :
    i ∉ (prune s).atk ∧ ∀ a, (i, a) ∉ (prune s).blk := by
  have hgone : onBfId s.c.ps.s.g i = false := by
    unfold onBfId
    apply List.any_eq_false.mpr
    intro o ho
    by_cases hid : o.p.id = i
    · simp [h o ho hid]
    · simp [hid]
  constructor
  · simp [prune, hgone]
  · intro a
    simp [prune, hgone]

/-- 510.1: an attacker hits the defending player if unblocked, else one of its blockers;
a blocker hits the attacker it blocks -/
def combatLegal (atk : List Nat) (blk : List (Nat × Nat)) (dfd : Nat → ATgt) : Nat × Tgt × Nat → Bool
  | (src, .pl p, _) => atk.contains src && !(blk.any (·.2 == src)) && dfd src == .pl p
  | (src, .obj t, _) => (atk.contains src && blk.contains (t, src)) || blk.contains (src, t) ||
      -- 510.1a: an unblocked attacker hits the planeswalker or battle it attacks
      (atk.contains src && !(blk.any (·.2 == src)) && (dfd src == .pw t || dfd src == .battle t))

/-- the attacked planeswalker or battle, if any -/
def atkObj : ATgt → Option Nat
  | .pl _ => none | .pw i => some i | .battle i => some i

/-- 702.19c/510.1a: where an attacker's damage beyond its blockers goes — the attacked player,
planeswalker or battle -/
def toExcessC (dfd : Nat → ATgt) (e : Nat × Tgt × Nat) : Bool :=
  match e.2.1 with
  | .pl p => dfd e.1 == .pl p
  | .obj t => atkObj (dfd e.1) == some t

/-- 102.3: an opponent belongs to another team; in games without teams,
each player is their own team. -/
def opposingTeam (g : Game) (p q : Nat) : Bool := teamOf g p != teamOf g q

@[simp] theorem opposingTeam_self (g : Game) (p : Nat) : opposingTeam g p p = false := by
  simp [opposingTeam]

theorem opposingTeam_without_teams (g : Game) (p q : Nat) (h : g.team = none) :
    opposingTeam g p q = (p != q) := by simp [opposingTeam, teamOf, h]

/-- W1c (310.9, 310.12a, 704.5x/y): p can be battle b's protector now: p is in the game, and for a Siege
an opponent of its controller (310.12a), for a battle with no battle type its controller (704.5x); for
a permanent that is not (or no longer) a battle, or is gone, any player still in the game (310.9g:
the protector does not change when it stops being a battle) -/
abbrev protOK := battleProtectorLegal

theorem protOK_spec (g : Game) (battle player : Nat) :
    protOK g battle player =
      (liveP g player && (permOf g battle).all fun p =>
        if p.siege then opposingTeam g p.ctrl player else if p.battleNS then p.ctrl == player else true) := rfl

/-- The protector choice uses the battle controller's configured selection. -/
abbrev pKey := battleProtectorChoiceKey
abbrev protPick := chooseBattleProtector

/-- The designated protector remains in place whenever still appropriate. -/
def protNow (g : Game) (prot : Nat → Option Nat) (battle : Nat) : Option Nat :=
  currentBattleProtector g (prot battle) battle

/-- A previously designated protector can be replaced after the battle stops being attacked.
An unassigned Siege still waits for its entry choice. A battle without a subtype uses
its controller. Non-battle objects retain their stored designation under 310.9g. -/
def repairProtector (g : Game) (prot : Nat → Option Nat) (battle : Nat) : Option Nat :=
  match permOf g battle with
  | none => prot battle
  | some p =>
    if !p.hasType SB.CT.battle || (allAttackedBattleIds g).contains battle then prot battle
    else if (prot battle).isNone && p.siege then none
    else protNow g prot battle

private def repairedBattleRow (g : Game) (designated : Nat → Option Nat) (battle : Nat) :
    Option (List Int) :=
  (repairProtector g designated battle).map (fun player => [Int.ofNat battle, Int.ofNat player])

/-- Refresh the game view of the repaired protectors before the
state-based action window checks attachments. -/
def repairBattleRecords (g : Game) (designated : Nat → Option Nat) : Game :=
  let battles := (g.objs.filter fun o => onBf o && o.p.hasType SB.CT.battle).map (·.p.id)
  let records := battles.filterMap (repairedBattleRow g designated)
  { g with ext := fun tag => if tag = battleProtectorTag then records ++
      (g.ext tag).filter (fun row => !(row.head?.any fun id => battles.contains id.toNat))
    else g.ext tag }

private theorem find_repaired_battle_record (g : Game) (designated : Nat → Option Nat)
    (battle player : Nat) (repaired : repairProtector g designated battle = some player) :
    ∀ battles : List Nat, battle ∈ battles →
      (battles.filterMap (repairedBattleRow g designated)).findSome? (battleProtectorFromRow battle) = some player
  | [], present => False.elim (List.not_mem_nil present)
  | id :: battles, present => by
    by_cases own : id = battle
    · subst id
      simp [repairedBattleRow, repaired, battleProtectorFromRow]
    · have remaining : battle ∈ battles :=
        (List.mem_cons.mp present).resolve_left (Ne.symm own)
      have different : Int.ofNat id ≠ Int.ofNat battle := fun equal => own (Int.ofNat.inj equal)
      cases current : repairProtector g designated id <;>
        simp only [List.filterMap_cons, repairedBattleRow, current, Option.map_none, Option.map_some,
          List.findSome?_cons, battleProtectorFromRow, if_neg different] <;>
        exact find_repaired_battle_record g designated battle player repaired battles remaining

theorem repaired_battle_record (g : Game) (designated : Nat → Option Nat)
    (o : GO) (player : Nat) (present : o ∈ g.objs) (field : onBf o = true)
    (battle : o.p.hasType SB.CT.battle = true)
    (repaired : repairProtector g designated o.p.id = some player) :
    recordedBattleProtector (repairBattleRecords g designated) o.p.id = some player := by
  have listed : o.p.id ∈ (g.objs.filter fun x => onBf x && x.p.hasType SB.CT.battle).map (·.p.id) :=
    List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨present, by simp [field, battle]⟩, rfl⟩
  simp only [recordedBattleProtector, repairBattleRecords, ite_true, List.findSome?_append]
  rw [find_repaired_battle_record g designated o.p.id player repaired _ listed] <;> rfl

theorem repair_while_attacked (g : Game) (prot : Nat → Option Nat) (battle : Nat)
    (h : (allAttackedBattleIds g).contains battle = true) :
    repairProtector g prot battle = prot battle := by
  have hm : battle ∈ allAttackedBattleIds g := by simpa using h
  unfold repairProtector; split <;> simp [hm]

theorem repair_new_siege_waits (g : Game) (prot : Nat → Option Nat) (battle : Nat) (p : SB.Perm)
    (ho : permOf g battle = some p) (hs : p.siege = true) (hp : prot battle = none) :
    repairProtector g prot battle = none := by
  simp [repairProtector, ho, hs, hp]

theorem repair_invalid_unattacked (g : Game) (prot : Nat → Option Nat) (battle old : Nat) (p : SB.Perm)
    (ho : permOf g battle = some p) (hb : p.hasType SB.CT.battle = true)
    (ha : (allAttackedBattleIds g).contains battle = false)
    (hp : prot battle = some old) (hbad : protOK g battle old = false) :
    repairProtector g prot battle = protPick g battle := by
  have hm : battle ∉ allAttackedBattleIds g := by simpa using ha
  simp [repairProtector, ho, hb, hp, protNow, currentBattleProtector, hbad, hm]

/-- 506.2: the player behind an attack target: the player, the planeswalker's controller,
the battle's protector (310.9) -/
def defOf (g : Game) (prot : Nat → Option Nat) : ATgt → Option Nat
  | .pl p => some p
  | .pw i => (permOf g i).map (·.ctrl)
  | .battle i => protNow g prot i   -- W1c: the protector as of now (704.5x/y)

/-- 506.3/508.1b: an attacker may attack an opponent seated at the table, a planeswalker an
opponent controls, or a battle an opponent protects (310.8) -/
def atkTgtOK (g : Game) (prot : Nat → Option Nat) (n ap : Nat) (t : ATgt) : Bool :=
  (match t with
    | .pl _ => true
    | .pw i => (permOf g i).any (·.pw)
    | .battle i => (permOf g i).any (·.hasType SB.CT.battle)) &&
  (defOf g prot t).any fun d => opposingTeam g ap d && liveP g d && decide (d < n)

def blockersOfA (blk : List (Nat × Nat)) (a : Nat) : List Nat := (blk.filter (·.2 == a)).map (·.1)

/-- An object that is both the attack destination and a blocker receives
its assigned damage as a blocker, so that damage is only counted once. -/
def excessAssignment (blk : List (Nat × Nat)) (dfd : Nat → ATgt) (e : Nat × Tgt × Nat) : Bool :=
  toExcessC dfd e && (match e.2.1 with
    | .pl _ => true
    | .obj t => !blk.contains (t, e.1))

theorem excessAssignment_no_blocker (blk : List (Nat × Nat)) (dfd : Nat → ATgt) (e : Nat × Tgt × Nat)
    (hb : blockersOfA blk e.1 = []) : excessAssignment blk dfd e = toExcessC dfd e := by
  cases h : e.2.1 with
  | pl _ => simp [excessAssignment, h]
  | obj t =>
    have hn : (t, e.1) ∉ blk := by
      intro hm
      have ht : t ∈ blockersOfA blk e.1 :=
        List.mem_map.mpr ⟨(t, e.1), List.mem_filter.mpr ⟨hm, by simp⟩, rfl⟩
      simp [hb] at ht
    simp [excessAssignment, h, hn]

def blkListC (g : Game) (blk : List (Nat × Nat)) (a : Nat) : List CR.Blocker :=
  (blockersOfA blk a).filterMap fun b => (permOf g b).map fun p => ⟨b, (p.tough - (p.damage : Int)).toNat⟩

def assignOfC (g : Game) (blk : List (Nat × Nat)) (dfd : Nat → ATgt) (asg : List (Nat × Tgt × Nat)) (a : Nat) : CR.Assign :=
  ⟨(blkListC g blk a).map (fun b => ((asg.filter fun e => e.1 == a && e.2.1 == .obj b.id).map (·.2.2)).sum),
   ((asg.filter fun e => e.1 == a && excessAssignment blk dfd e).map (·.2.2)).sum⟩

def powerOf (g : Game) (i : Nat) : Nat := match permOf g i with | some p => p.power | none => 0

/-- 509.1h (R100, GAPS fix): attacker a was recorded blocked this combat (Game.blkd, written at the
block declaration by logC); it stays blocked even if every blocker is removed -/
def wasBlk (g : Game) (a : Nat) : Bool := g.blkd.contains (a, true)

/-- R100: the blocked flag the damage step uses: blockers remain, or a was blocked (509.1h) and has
no trample (702.19e: a blocked trampler whose blockers all left assigns all its damage as if unblocked) -/
def blkFlag (g : Game) (blk : List (Nat × Nat)) (a : Nat) : Bool :=
  !(blockersOfA blk a).isEmpty || (wasBlk g a && !(atkOf g a).trample)

/-- 510.1a/c/d, 702.19b: every attacker's split is legal (Combat.legal) and every blocker
assigns exactly its power, all to the attacker it blocks -/
def amountsOKC (g : Game) (ds atk : List Nat) (blk : List (Nat × Nat)) (dfd : Nat → ATgt) (asg : List (Nat × Tgt × Nat)) : Bool :=
  atk.all (fun a => !ds.contains a || CR.legal (atkOf g a) (blkListC g blk a) (blkFlag g blk a) (assignOfC g blk dfd asg a)) &&
  blk.all (fun b => !ds.contains b.1 || ((asg.filter (·.1 == b.1)).map (·.2.2)).sum == powerOf g b.1)

/-- the damage a fight really deals: nothing at all unless the whole assignment is legal -/
def fightAsg (g : Game) (ds atk : List Nat) (blk : List (Nat × Nat)) (dp : Nat → ATgt) (asg : List (Nat × Tgt × Nat)) :
    List (Nat × Tgt × Nat) :=
  if asg.all (fun e => ds.contains e.1 && combatLegal atk blk dp e) && amountsOKC g ds atk blk dp asg then asg else []

/-- A planeswalker can receive combat damage as an attack target only while
it is still a planeswalker on the battlefield. -/
def planeswalkerDestination (s : CC) (w : Nat) : Bool :=
  livePlaneswalker s.c.ps.s.g w

def planeswalkerAttackLive (s : CC) (attacker walker : Nat) : Bool :=
  !s.retiredWalkerTargets.contains (attacker, walker) && planeswalkerDestination s walker

theorem prune_remembers_walker_attack (s : CC) (attacker walker : Nat) :
    (attacker, walker) ∈ (prune s).retiredWalkerTargets ↔
      attacker ∈ (prune s).atk ∧ s.dfd attacker = .pw walker ∧
        ((attacker, walker) ∈ s.retiredWalkerTargets ∨ planeswalkerDestination s walker = false) := by
  change (attacker, walker) ∈ rememberRemovedWalkers s (prune s).atk ↔ _
  unfold rememberRemovedWalkers
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨id, kept, found⟩
    cases target : s.dfd id with
    | pl _ => simp [target] at found
    | battle _ => simp [target] at found
    | pw destination =>
      simp only [target] at found
      split at found
      · rename_i removed
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
        exact ⟨kept, target, by
          simpa [planeswalkerDestination, Bool.or_eq_true, List.contains_iff_mem] using removed⟩
      · contradiction
  · rintro ⟨kept, target, removed⟩
    refine ⟨attacker, kept, ?_⟩
    rcases removed with retired | gone
    · simp [target, retired]
    · simp [target, show livePlaneswalker s.c.ps.s.g walker = false from gone]

theorem retired_walker_attack_stays_removed (s : CC) (attacker walker : Nat)
    (removed : (attacker, walker) ∈ s.retiredWalkerTargets) :
    planeswalkerAttackLive s attacker walker = false := by
  simp [planeswalkerAttackLive, removed]

/-- A removed planeswalker cannot receive an attacker’s excess damage. An
object that is still blocking can receive damage as a blocker. -/
def planeswalkerAssignmentOK (s : CC) (e : Nat × Tgt × Nat) : Bool :=
  match s.dfd e.1, e.2.1 with
  | .pw w, .obj t =>
      w != t || !s.atk.contains e.1 || s.blk.contains (t, e.1) || planeswalkerAttackLive s e.1 w
  | _, _ => true

/-- 702.19e: a trampler can use the recorded defending seat when
the planeswalker it was attacking has left combat. -/
def trampleWalkerDefender (s : CC) (attacker walker : Nat) : Option Nat :=
  if planeswalkerAttackLive s attacker walker || !trampleOverPlaneswalkers s.c.ps.s.g attacker then none
  else (s.ddef (.pw walker)).filter (liveP s.c.ps.s.g)

def combatDamageDestination (s : CC) (attacker : Nat) : ATgt :=
  match s.dfd attacker with
  | .pw walker => ((trampleWalkerDefender s attacker walker).map ATgt.pl).getD (.pw walker)
  | destination => destination

/-- For damage assignment only, excess to a live planeswalker's
controller counts alongside damage assigned to the planeswalker.
The original recipients are preserved for dealing the damage. -/
def walkerSpill (s : CC) (entry : Nat × Tgt × Nat) : Option Nat :=
  let g := s.c.ps.s.g
  match s.dfd entry.1, entry.2.1 with
  | .pw walker, .pl player =>
    if s.atk.contains entry.1 && trampleOverPlaneswalkers g entry.1 && planeswalkerAttackLive s entry.1 walker &&
        liveP g player && (findBf g walker).any (fun o => ctlLive g o == player) then some walker
    else none
  | _, _ => none

def normalizeWalkerSpill (s : CC) (entry : Nat × Tgt × Nat) : Nat × Tgt × Nat :=
  match walkerSpill s entry with
  | some walker => (entry.1, .obj walker, entry.2.2)
  | none => entry

def walkerSpillOK (s : CC) (asg : List (Nat × Tgt × Nat)) (entry : Nat × Tgt × Nat) : Bool :=
  match walkerSpill s entry with
  | none => true
  | some walker =>
    let g := s.c.ps.s.g
    let assigned := ((asg.filter (fun e => e.2.1 == .obj walker)).map (·.2.2)).sum
    let a := entry.1
    let blockers := blkListC g s.blk a
    let split := assignOfC g s.blk s.dfd asg a
    entry.2.2 == 0 ||
      ((permOf g walker).any (fun p => decide (p.loyalty ≤ assigned)) &&
        (split.toBlockers.zip blockers).all (fun (amount, blocker) => decide (lethalFor (atkOf g a) blocker ≤ amount)))

theorem walkerSpill_requires_loyalty (s : CC) (asg : List (Nat × Tgt × Nat))
    (entry : Nat × Tgt × Nat) (walker : Nat) (p : SB.Perm)
    (spill : walkerSpill s entry = some walker) (positive : entry.2.2 ≠ 0)
    (found : permOf s.c.ps.s.g walker = some p) (allowed : walkerSpillOK s asg entry = true) :
    p.loyalty ≤ ((asg.filter (fun e => e.2.1 == .obj walker)).map (·.2.2)).sum := by
  simp [walkerSpillOK, spill, positive, found] at allowed
  exact allowed.1

/-- An attacked battle that becomes only a planeswalker stays an
attack target only if its controller is its recorded protector. -/
def battleRemainsAsWalker (s : CC) (battle : Nat) : Bool :=
  (permOf s.c.ps.s.g battle).any fun p =>
    p.pw && !p.hasType SB.CT.battle && s.ddef (.battle battle) == some p.ctrl

theorem battle_walker_requires_protector (s : CC) (battle : Nat) :
    battleRemainsAsWalker s battle = true ↔
      ∃ p, permOf s.c.ps.s.g battle = some p ∧ p.pw = true ∧
        p.hasType SB.CT.battle = false ∧ s.ddef (.battle battle) = some p.ctrl := by
  simp [battleRemainsAsWalker, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, and_assoc]

def battleAttackLive (s : CC) (attacker battle : Nat) : Bool :=
  battleRemainsAsWalker s battle ||
    s.c.ps.s.g.atkB.any (fun link =>
      link.attacker == attacker && link.battle == battle && link.live s.c.ps.s.g)

private def attackDestinationAssignmentOK (s : CC) (entry : Nat × Tgt × Nat) : Bool :=
  match s.dfd entry.1, entry.2.1 with
  | .battle battle, .obj object =>
    battle != object || !s.atk.contains entry.1 || s.blk.contains (object, entry.1) ||
      battleAttackLive s entry.1 battle
  | .pl defender, .pl recipient =>
    defender != recipient || !s.atk.contains entry.1 || liveP s.c.ps.s.g defender
  | _, _ => true

/-- A permitted recipient for an assignment whose planeswalker spill
destination has already been normalized. -/
def combatDamageTargetOK (s : CC) (entry : Nat × Tgt × Nat) : Bool :=
  let destination := combatDamageDestination s
  attackDestinationAssignmentOK s entry &&
    (combatLegal s.atk s.blk destination entry ||
      (s.atk.contains entry.1 && (atkOf s.c.ps.s.g entry.1).trample && toExcessC destination entry))

def fightAsgC (s : CC) (ds : List Nat) (asg : List (Nat × Tgt × Nat)) : List (Nat × Tgt × Nat) :=
  if asg.all (planeswalkerAssignmentOK s) then
    let g := s.c.ps.s.g
    let destination := combatDamageDestination s
    let assignments := asg.map (normalizeWalkerSpill s)
    let targetsOK := assignments.all fun e => ds.contains e.1 && combatDamageTargetOK s e
    if targetsOK && amountsOKC g ds s.atk s.blk destination assignments && asg.all (walkerSpillOK s asg)
    then asg else []
  else []

theorem fightAsgC_removed_planeswalker (s : CC) (ds : List Nat) (a w n : Nat)
    (asg : List (Nat × Tgt × Nat)) (he : (a, .obj w, n) ∈ asg)
    (ha : a ∈ s.atk) (hd : s.dfd a = .pw w) (hb : (w, a) ∉ s.blk)
    (hp : planeswalkerDestination s w = false) : fightAsgC s ds asg = [] := by
  have no : planeswalkerAssignmentOK s (a, .obj w, n) = false := by
    simp [planeswalkerAssignmentOK, planeswalkerAttackLive, ha, hd, hb, hp]
  unfold fightAsgC
  split
  · rename_i h
    have yes := List.all_eq_true.mp h _ he
    rw [no] at yes
    contradiction
  · rfl

/-- 506.4c: a surviving attacker can still damage its blockers after its
battle is removed from combat. With no blockers, it has no recipient. -/
def combatDamageAvailable (s : CC) (a : Nat) : Bool :=
  match s.dfd a with
  | .battle b =>
      !s.atk.contains a || (s.blk.any (·.2 == a)) || battleAttackLive s a b
  | .pw w => !s.atk.contains a || s.blk.any (·.2 == a) || planeswalkerAttackLive s a w ||
      (trampleWalkerDefender s a w).isSome
  | .pl player => !s.atk.contains a || s.blk.any (·.2 == a) || liveP s.c.ps.s.g player

/-- 510.4/702.7: who deals damage in this combat damage step -/
def stepDealersC (s : CC) : List Nat :=
  let g := s.c.ps.s.g
  let cs := s.atk ++ s.blk.map (·.1)
  let dealers := if s.stage = 0 then (strikeSteps cs (kwNow g) (kwNow g) (alive g)).headD []
    else regularStrikeDealers cs (fun c => ⟨s.snapFS.contains c, s.snapDS.contains c⟩) (kwNow g) (alive g)
  dealers.filter (combatDamageAvailable s)

theorem mem_regular_combat_dealers (s : CC) (creature : Nat) (regular : s.stage ≠ 0) :
    creature ∈ stepDealersC s ↔
      (creature ∈ s.atk ∨ ∃ pair ∈ s.blk, pair.1 = creature) ∧
        alive s.c.ps.s.g creature = true ∧
        ((creature ∉ s.snapFS ∧ creature ∉ s.snapDS) ∨
          (kwNow s.c.ps.s.g creature).ds = true) ∧ combatDamageAvailable s creature = true := by
  simp [stepDealersC, regular, regularStrikeDealers]
  constructor
  · rintro (⟨attacking, available, live, eligible⟩ | ⟨blocking, available, live, eligible⟩)
    · exact ⟨.inl attacking, live, eligible, available⟩
    · exact ⟨.inr blocking, live, eligible, available⟩
  · rintro ⟨attacking | blocking, live, eligible, available⟩
    · exact .inl ⟨attacking, available, live, eligible⟩
    · exact .inr ⟨blocking, available, live, eligible⟩

/-- 506.4c: a removed planeswalker gives an unblocked attacker no combat damage recipient. -/
theorem no_planeswalker_damage (s : CC) (a w : Nat) (ha : a ∈ s.atk) (hd : s.dfd a = .pw w)
    (hb : (s.blk.any (·.2 == a)) = false) (hp : planeswalkerDestination s w = false)
    (noTrample : trampleWalkerDefender s a w = none) : a ∉ stepDealersC s := by
  have h : combatDamageAvailable s a = false := by
    simp [combatDamageAvailable, planeswalkerAttackLive, hd, hb, hp, ha, noTrample]
  simp [stepDealersC, h]

theorem trampleWalker_destination (s : CC) (attacker walker player : Nat)
    (target : s.dfd attacker = .pw walker)
    (defender : trampleWalkerDefender s attacker walker = some player) :
    combatDamageDestination s attacker = .pl player := by
  simp [combatDamageDestination, target, defender]

theorem removed_battle_cannot_receive_excess (s : CC) (attacker battle amount : Nat)
    (attacking : attacker ∈ s.atk) (target : s.dfd attacker = .battle battle)
    (notBlocking : (battle, attacker) ∉ s.blk)
    (removed : battleAttackLive s attacker battle = false) :
    combatDamageTargetOK s (attacker, .obj battle, amount) = false := by
  simp [combatDamageTargetOK, attackDestinationAssignmentOK, target, attacking, notBlocking, removed]

/-- 506.4c: an attacker with no blockers and no surviving battle target
stays attacking and is omitted from the damage assignment. -/
theorem no_battle_damage (s : CC) (a b : Nat) (ha : a ∈ s.atk) (hd : s.dfd a = .battle b)
    (hb : (s.blk.any (·.2 == a)) = false)
    (hp : (permOf s.c.ps.s.g b).any (fun p => p.pw && !p.hasType SB.CT.battle) = false)
    (hl : ∀ link ∈ s.c.ps.s.g.atkB, link.attacker = a → link.battle = b →
      link.live s.c.ps.s.g = false) : a ∉ stepDealersC s := by
  have hlinks : (s.c.ps.s.g.atkB.any (fun link =>
      link.attacker == a && link.battle == b && link.live s.c.ps.s.g)) = false := by
    apply List.any_eq_false.mpr
    intro link hm
    by_cases hatk : link.attacker = a
    · by_cases hdef : link.battle = b
      · simp [hatk, hdef, hl link hm hatk hdef]
      · simp [hatk, hdef]
    · simp [hatk]
  have noWalker : battleRemainsAsWalker s b = false := by
    cases target : permOf s.c.ps.s.g b with
    | none => simp [battleRemainsAsWalker, target]
    | some p =>
      have lost : (p.pw && !p.hasType SB.CT.battle) = false := by simpa [target] using hp
      simp [battleRemainsAsWalker, target, lost]
  have h : combatDamageAvailable s a = false := by
    simp [combatDamageAvailable, battleAttackLive, hd, hb, ha, hlinks, noWalker]
  simp [stepDealersC, h]

theorem departed_player_cannot_receive_excess (s : CC) (attacker defender amount : Nat)
    (attacking : attacker ∈ s.atk) (target : s.dfd attacker = .pl defender)
    (departed : liveP s.c.ps.s.g defender = false) :
    combatDamageTargetOK s (attacker, .pl defender, amount) = false := by
  simp [combatDamageTargetOK, attackDestinationAssignmentOK, target, attacking, departed]

/-- 510.1b: once the attacked player has left, an unblocked attacker
cannot assign damage to that player. -/
theorem no_departed_player_damage (s : CC) (a player : Nat)
    (attacking : a ∈ s.atk) (target : s.dfd a = .pl player)
    (unblocked : (s.blk.any (·.2 == a)) = false)
    (departed : liveP s.c.ps.s.g player = false) : a ∉ stepDealersC s := by
  have h : combatDamageAvailable s a = false := by
    simp [combatDamageAvailable, attacking, target, unblocked, departed]
  simp [stepDealersC, h]

/-- After the first damage step, a second occurs if any creature had first or double strike. -/
def nextStage (s : CC) : Nat :=
  if s.stage = 0 && (s.atk ++ s.blk.map (·.1)).any (fun c => (kwNow s.c.ps.s.g c).fs || (kwNow s.c.ps.s.g c).ds)
  then 1 else 2

/-- 504.1 / 121.1 a draw, unless replaced (614.11) -/
def drawC (X : RCtx) (ap : Nat) (g : Game) : Game :=
  match X.drawR g ap with
  | some e => e.run g
  | none => drawG ap g

theorem drawL_eq (ap f : Nat) : ∀ l : List GO,
    drawL ap f l = firstTo (fun o => o.zone != .stack && isLib ap o) .hand f l
  | [] => rfl
  | o :: os => by
    have hq : (o.zone != .stack && isLib ap o) = isLib ap o := by
      unfold isLib; cases hz : o.zone <;> simp
    simp only [drawL, firstTo, hq]
    split
    · rename_i hl
      have hz : o.zone = .library := by unfold isLib at hl; simp at hl; exact hl.1
      rw [hz]
    · rw [drawL_eq ap f os]

theorem drawG_eff (ap : Nat) (g : Game) (h : (drawL ap g.fresh g.objs).isSome) :
    drawG ap g = drawEvG ap ((EffI.first (isLib ap) .hand).run g) := by   -- R36: plus the draw event (GAPS 345)
  simp only [EffI.run, if_neg (by decide : ¬ (Zone.hand = Zone.stack ∨ Zone.hand = Zone.outside))]
  rw [StickerClock.renewSelected_hidden_dest _ _ _ _ (by decide)]
  rw [show (fun o : GO => o.zone != Zone.stack && (nbfx Zone.hand o && isLib ap o)) =
      (fun o => o.zone != .stack && isLib ap o) from by
        funext o; unfold isLib nbfx fixd nbf
        generalize (holderOf o == ap) = b; generalize o.token = c; generalize o.p.nontrad = d; generalize o.p.nonperm = e
        cases o.zone <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl]
  simp only [drawG, moveFirst, ← drawL_eq]
  cases hd : drawL ap g.fresh g.objs with
  | none => simp [hd] at h
  | some r =>
    obtain ⟨old, event⟩ := drawL_event ap g.fresh g.objs r hd
    rcases r with ⟨objects, logged⟩
    dsimp only at event
    subst logged
    change drawEvG ap { g with
      objs := objects
      fresh := g.fresh + 1
      evs := g.evs ++ [.zone old g.fresh .library .hand] } =
        drawEvG ap { g with
          objs := objects
          fresh := g.fresh + 1
          evs := g.evs ++ [.zone old g.fresh .library .hand]
          lki := g.lki ++ [] }
    simp

theorem drawC_facts (X : RCtx) (ap : Nat) (g : Game) (h : Valid12 g) :
    Valid12 (drawC X ap g) ∧ Keeps g (drawC X ap g) ∧ Keeps (drawC X ap g) g ∧
    (Valid₅ g → Valid₅ (drawC X ap g)) := by
  unfold drawC; split
  · rename_i e _
    exact ⟨e.valid g h, EffI.keeps e g h, EffI.back e g, EffI.valid5 e g⟩
  · by_cases hs : (drawL ap g.fresh g.objs).isSome
    · rw [drawG_eff ap g hs]
      exact ⟨EffI.valid _ g h, EffI.keeps _ g h, EffI.back _ g, EffI.valid5 _ g⟩
    · have hn : drawL ap g.fresh g.objs = none := by simpa using hs
      simp only [drawG, hn]
      exact ⟨h, fun o ho hz => ⟨o, ho, rfl, hz⟩, fun o ho hz => ⟨o, ho, rfl, hz⟩, id⟩

/-- 509.1a perfected with 506.4c/508.5 (HOLES #57): the player who may block attacker a is the
player it attacks now (509.1a); if its planeswalker/battle is gone (506.4c) it is still the
defending player declared for it (508.5) -/
def blkDef (s : CC) (a : Nat) : Option Nat := (defOf s.c.ps.s.g s.prot (s.dfd a)).or (s.ddef (s.dfd a))

/-- 508.5 and 805.10e: an ability of a removed attacker can still refer to the
specific player that creature was attacking. -/
def defendingRef (s : CC) (a : Nat) : Option Nat :=
  if !s.atk.contains a then ((s.retiredDef.lookup a).join).or (blkDef s a)
  else blkDef s a

/-! ## R99 hub: evasion keywords as ONE record kind (509.1b restrictions read from the game)

A blocking-restriction keyword is one table entry `EvKw`: the flag bit (read live from layer 6,
`kw6`, like cantBlock and first strike), whether it is the attacker's or the blocker's keyword,
and which blockers it allows. The loop's `.block` move keeps a declared pair only if every entry
allows it (`evPass`), then drops the pairs of a menace attacker left with fewer than two
distinct blockers (`menaceKeep`). -/
structure EvKw where
  flag : Nat
  onBlocker : Bool             -- the restriction is the blocking creature's keyword (shadow, 2nd half)
  ok : Game → GO → GO → Bool   -- ok g attacker blocker: this blocker is allowed

/-- a keyword bit on an object, live (layer 6) -/
def kwOn (g : Game) (o : GO) (f : Nat) : Bool := (kw6 g o).testBit f

def evFlying : EvKw := ⟨SB.Flag.flying, false, fun g _ b => kwOn g b SB.Flag.flying || kwOn g b SB.Flag.reach⟩   -- 702.9b, 702.17b
def evShadowA : EvKw := ⟨SB.Flag.shadow, false, fun g _ b => kwOn g b SB.Flag.shadow⟩                          -- 702.28b
def evShadowB : EvKw := ⟨SB.Flag.shadow, true, fun g a _ => kwOn g a SB.Flag.shadow⟩                           -- 702.28b
def evHorse : EvKw := ⟨SB.Flag.horse, false, fun g _ b => kwOn g b SB.Flag.horse⟩                              -- 702.31b
def evFear : EvKw := ⟨SB.Flag.fear, false, fun g _ b => b.p.hasType SB.CT.artifact || (colNow g b.p).testBit SB.Col.black⟩    -- 702.36b
def evIntim : EvKw := ⟨SB.Flag.intim, false, fun g a b => b.p.hasType SB.CT.artifact || (colNow g b.p &&& colNow g a.p) != 0⟩ -- 702.13b
def evSkulk : EvKw := ⟨SB.Flag.skulk, false, fun _ a b => decide (b.p.power ≤ a.p.power)⟩                     -- 702.118b
def evUnbl : EvKw := ⟨SB.Flag.unbl, false, fun _ _ _ => false⟩                                               -- "can't be blocked"

def evTable : List EvKw := [evFlying, evShadowA, evShadowB, evHorse, evFear, evIntim, evSkulk, evUnbl]

/-- one entry allows blocker bo on attacker ao -/
def EvKw.allows (r : EvKw) (g : Game) (ao bo : GO) : Bool :=
  !kwOn g (if r.onBlocker then bo else ao) r.flag || r.ok g ao bo

/-- 113.12: a blocking quality is stored separately from ability effects.
A row [attacker] persists, and [attacker, cleanup] lasts through that turn. -/
def unblockableQualityTag : Nat := 102

def unblockedByQuality (g : Game) (attacker : Nat) : Bool :=
  (g.ext unblockableQualityTag).any fun
    | [id] => id == (attacker : Int)
    | [id, expiry] => id == (attacker : Int) && decide ((g.cleanups : Int) ≤ expiry)
    | _ => false

/-- The configured printed name of The Ring emblem. -/
def ringEmblemNameTag : Nat := 118

/-- 701.54c: The Ring's blocking restriction compares the recomputed
powers independently of the attacker's own abilities. -/
def ringPowerBlocked (g : Game) (attacker blocker : GO) : Bool :=
  attacker.p.des.contains .ringBearer && attacker.p.power < blocker.p.power &&
    g.objs.any (fun o => o.emblem && o.zone == .command && o.owner == attacker.p.ctrl &&
      (g.ext ringEmblemNameTag).contains [(o.p.name : Int)])

/-- every evasion entry allows blocker b on attacker a (gone objects: no restriction here) -/
def evPass (g : Game) (b a : Nat) : Bool :=
  match objById g a, objById g b with
  | some ao, some bo => !unblockedByQuality g a && !ringPowerBlocked g ao bo &&
      evTable.all (fun r => r.allows g ao bo)
  | _, _ => true

theorem evPass_ring (g : Game) (a b : Nat) (attacker blocker : GO)
    (attackerFound : objById g a = some attacker) (blockerFound : objById g b = some blocker)
    (large : ringPowerBlocked g attacker blocker = true) : evPass g b a = false := by
  simp [evPass, attackerFound, blockerFound, large]

/-- 702.111b: a menace attacker keeps its blocks only if two or more distinct creatures block it -/
def menaceKeep (g : Game) (P : List (Nat × Nat)) : List (Nat × Nat) :=
  P.filter fun p => !((objById g p.2).any fun ao => kwOn g ao SB.Flag.menace) ||
    decide (2 ≤ ((P.filter (·.2 == p.2)).map (·.1)).eraseDups.length)

/-- 805.10e: in shared combat, landwalk checks the attacked player,
planeswalker controller, or battle protector instead of the blocker's controller. -/
def declaredBlockEvasion (g : Game) (d b a : Nat) : Bool :=
  evOK g b a (if teamTurns g then some d else none)

/-- 509.1a/509.1b: the declared pairs the loop accepts, before the band extension (702.22h) -/
def blkDecl (s : CC) (B : List (Nat × Nat)) : List (Nat × Nat) :=
  menaceKeep s.c.ps.s.g (B.filter fun b =>
    ((blkDef s b.2).any fun d => (eligibleB s.c.ps.s.g d s.atk).contains b &&
      declaredBlockEvasion s.c.ps.s.g d b.1 b.2) &&
      evPass s.c.ps.s.g b.1 b.2)
/-- Capture both controllers for the removal tests in 506.4. A missing endpoint has no link. -/
def battleAttack (g : Game) (attacker : Nat) (dest : ATgt) : Option BattleAttack := do
  let .battle battle := dest | none
  let a ← permOf g attacker
  let b ← permOf g battle
  pure ⟨attacker, a.ctrl, battle, b.ctrl⟩

/-- 310.11: record the accepted attackers and use their combat destination lookup. -/
def atkSet (g : Game) (attackers : List Nat) (destination : Nat → ATgt) (c : CS) : CS :=
  setGame { c.ps.s.g with atkB := attackers.filterMap fun a => battleAttack g a (destination a) } c

def CMove.apply0 (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
    (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) : CMove → CC → CC
  | .t (.attack ap as), s =>
    { s with
      c := (TMove.attack ap as).applyT R ctr cpy dest tgt legal s.c,
      atk := attackersOK ap as s.c.ps.s.g, blk := [], attacksDeclared := true, blocksDeclared := false,
      retiredWalkerTargets := []
      dfd := fun _ => .pl ((ap + 1) % R.table.n), stage := 0, snapFS := [], snapDS := [], bands := [], ddef := fun _ => some ((ap + 1) % R.table.n) }
  | .attackAt ap as, s =>
    -- 506.3/508.1b: each attacker attacks an opponent, an opponent's planeswalker or an opponent-protected battle
    let ok := as.filter fun x => atkTgtOK s.c.ps.s.g s.prot R.table.n ap x.2
    let attackers := attackersOK ap (ok.map (·.1)) s.c.ps.s.g
    let destination := fun a => ((ok.find? (·.1 == a)).map (·.2)).getD (.pl ((ap + 1) % R.table.n))
    { s with
      c := atkSet s.c.ps.s.g attackers destination ((TMove.attack ap (ok.map (·.1))).applyT R ctr cpy dest tgt legal s.c),
      atk := attackers, blk := [], attacksDeclared := true, blocksDeclared := false,
      dfd := destination,
      retiredWalkerTargets := []
      stage := 0, snapFS := [], snapDS := [], bands := [],
      ddef := defOf s.c.ps.s.g s.prot }
  | .t .cleanup, s =>
    { s with
      c := TMove.cleanup.applyT R ctr cpy dest tgt legal s.c, atk := [], blk := [], chosenCombatDefender := none,
      attacksDeclared := false, blocksDeclared := false,
      stage := 0, snapFS := [], snapDS := [], bands := [], retiredWalkerTargets := [] }
  | .t m, s => { s with c := m.applyT R ctr cpy dest tgt legal s.c }
  -- 509.1a/802.4: untapped creatures of the player defending against that attacker (the attacked
  -- player, planeswalker controller or battle protector), each blocking a declared attacker
  -- 702.22h: a creature blocking one member of a band blocks every member of it
  -- 702.14c/702.16e: a declared block must also pass evOK (landwalk, protection; live kwP6);
  -- the band extension (702.22h) is not a declaration, so the outer filter is 509.1a only
  | .block _ B, s => { s with blocksDeclared := true, blk := (Band.extend s.bands (blkDecl s B)).filter fun b =>
      ((blkDef s b.2).any fun d => (eligibleB s.c.ps.s.g d s.atk).contains b) }
  -- 702.22c/d: bands among the declared attackers, declared with them
  | .band _ bs, s => { s with bands := bs.foldl (addBand s.c.ps.s.g s.atk s.dfd) [] }
  -- 310.12a: as a Siege enters, its controller chooses an opponent to protect it (once)
  | .protect who b pl, s =>
    if (permOf s.c.ps.s.g b).any (fun p => p.siege && p.ctrl == who && opposingTeam s.c.ps.s.g p.ctrl pl) && decide (pl < R.table.n) && s.prot b == none && liveP s.c.ps.s.g pl
    then { s with
      c := setGame (setBattleProtector s.c.ps.s.g b pl) s.c
      prot := fun x => if x = b then some pl else s.prot x }
    else s
  | .draw ap, s =>   -- then SBAs and triggers before anyone gets priority (117.5)
    let c1 := setGame (drawC X ap s.c.ps.s.g) s.c
    { s with c := { c1 with ps := { c1.ps with s := window (wsys R.abil) R.table.n ap c1.ps.s } } }
  | .fight dp asg, s =>
    if s.stage < 2 then
      let ds := stepDealersC s
      let g := s.c.ps.s.g
      let cs := s.atk ++ s.blk.map (·.1)
      { s with c := setGame (damageStepR X g ds (fightAsgC s ds asg)) s.c, stage := nextStage s,
               snapFS := if s.stage = 0 then cs.filter (fun c => (kwNow g c).fs) else s.snapFS,
               snapDS := if s.stage = 0 then cs.filter (fun c => (kwNow g c).ds) else s.snapDS }
    else s

/-- An accepted protection choice is also readable by game-level
effects and state-based actions. -/
theorem protect_records_choice (R ctr cpy dest tgt legal X who battle player) (s : CC)
    (unassigned : s.prot battle = none)
    (accepted : ((CMove.protect who battle player).apply0 R ctr cpy dest tgt legal X s).prot battle = some player) :
    recordedBattleProtector
      ((CMove.protect who battle player).apply0 R ctr cpy dest tgt legal X s).c.ps.s.g battle = some player := by
  simp only [CMove.apply0] at accepted ⊢
  split
  · simp [setGame]
  · rename_i denied
    rw [if_neg denied, unassigned] at accepted
    cases accepted

/-- 508.4: what a joinAtk entry attacks -/
def joinTgt : Nat × Nat → ATgt
  | (0, n) => .pl n | (1, n) => .pw n | (_, n) => .battle n

/-- 506.3c (R21, R22 GAPS 317: either permanent kind counts, read now): what a joinAtk entry would attack is still there: a player still in the game, a
planeswalker or a battle on the battlefield -/
def joinTgtOK (g : Game) : ATgt → Bool
  | .pl n => (g.pls[n]?).any (fun p => !p.lost)
  | .pw n => (permOf g n).any (fun p => p.pw || p.hasType SB.CT.battle)
  | .battle n => (permOf g n).any (fun p => p.pw || p.hasType SB.CT.battle)

/-- An attack declaration can only produce battle links for its accepted attackers. -/
theorem declared_battle_targets (R ctr cpy dest tgt legal X ap as) (s : CC) (link : BattleAttack) :
    let result := (CMove.attackAt ap as).apply0 R ctr cpy dest tgt legal X s
    link ∈ result.c.ps.s.g.atkB ↔
      ∃ attacker ∈ result.atk, battleAttack s.c.ps.s.g attacker (result.dfd attacker) = some link := by
  simp only [CMove.apply0, atkSet, setGame, List.mem_filterMap]

/-- 310.12a: a proposed Siege protector who has left the game cannot be designated. -/
theorem protect_rejects_departed (R ctr cpy dest tgt legal X who b pl) (s : CC)
    (h : liveP s.c.ps.s.g pl = false) :
    (CMove.protect who b pl).apply0 R ctr cpy dest tgt legal X s = s := by
  simp [CMove.apply0, h]

/-- 310.12a: a player on the Siege controller's team cannot be designated. -/
theorem protect_rejects_teammate (R ctr cpy dest tgt legal X who b pl) (s : CC)
    (h : teamOf s.c.ps.s.g who = teamOf s.c.ps.s.g pl) :
    (CMove.protect who b pl).apply0 R ctr cpy dest tgt legal X s = s := by
  unfold CMove.apply0
  have hb : (permOf s.c.ps.s.g b).any
      (fun p => p.siege && p.ctrl == who && opposingTeam s.c.ps.s.g p.ctrl pl) = false := by
    cases hp : permOf s.c.ps.s.g b with
    | none => rfl
    | some p =>
      by_cases hc : p.ctrl = who <;> simp [hp, hc, opposingTeam, h]
  simp [hb]

/-- A row with kind 3, 4 or 5 carries a controller's choice of player,
planeswalker or battle. Kinds 0, 1 and 2 specify those targets. -/
def chosenJoinTarget (kind : Nat) : Bool := decide (3 ≤ kind ∧ kind ≤ 5)

def joinDestination (encoded : Nat × Nat) : ATgt :=
  joinTgt (if chosenJoinTarget encoded.1 then encoded.1 - 3 else encoded.1, encoded.2)

def joinSpecifications (g : Game) (since id : Nat) : List (Nat × Nat × Nat) :=
  (g.joinAtk.drop since).filter (fun row => row.1 == id && !chosenJoinTarget row.2.1)

/-- If the named permanent changes between planeswalker and battle, the
attack still refers to the same permanent and uses its current kind. -/
def currentJoinDestination (g : Game) : ATgt → ATgt
  | .pl player => .pl player
  | .pw id =>
    if (permOf g id).any (fun p => !p.pw && p.hasType SB.CT.battle) then .battle id else .pw id
  | .battle id =>
    if (permOf g id).any (fun p => p.pw && !p.hasType SB.CT.battle) then .pw id else .battle id


def respectsJoinSpecifications (g : Game) (since : Nat) (entry : Nat × Nat × Nat) : Bool :=
  let specified := joinSpecifications g since entry.1
  (specified.isEmpty || !chosenJoinTarget entry.2.1) &&
    specified.all (fun row =>
      currentJoinDestination g (joinDestination row.2) == currentJoinDestination g (joinDestination entry.2))


def joinDefender (g : Game) (protect : Nat → Option Nat) : ATgt → Option Nat
  | .pl player => some player
  | .pw id => (permOf g id).map (·.ctrl)
  | .battle id =>
    (protect id).filter (protOK g id) <|>
      (permOf g id).bind (fun p => if p.battleNS then some p.ctrl else none)

def hasJoinDefender (g : Game) (active : Nat) (protect : Nat → Option Nat) (target : ATgt) : Bool :=
  (joinDefender g protect target).any (fun p => liveP g p && opposingTeam g active p)

/-- A battlefield creature controlled by the active side joins only
when its target is legal and satisfies every specification of this entry. -/
def joinOK (g : Game) (ap : Nat) (e : Nat × Nat × Nat) (since : Nat := 0) (protect : Nat → Option Nat := fun _ => none) : Bool :=
  onBfId g e.1 && (permOf g e.1).any (fun p => seatAllowed g ap p.ctrl && !p.hasType SB.CT.battle) &&
    (joinTgtOK g (joinDestination e.2) &&
      hasJoinDefender g ap protect (currentJoinDestination g (joinDestination e.2)) &&
      respectsJoinSpecifications g since e)

theorem joinOK_battle_links (g : Game) (links : List BattleAttack) (ap since : Nat)
    (entry : Nat × Nat × Nat) (protect : Nat → Option Nat) :
    joinOK { g with atkB := links } ap entry since protect = joinOK g ap entry since protect := rfl

theorem joinOK_suffix (g : Game) (ap since : Nat) (e : Nat × Nat × Nat) (protect : Nat → Option Nat)
    (eligible : joinOK g ap e 0 protect = true) : joinOK g ap e since protect = true := by
  have subset : (joinSpecifications g since e.1).Sublist (joinSpecifications g 0 e.1) := by
    unfold joinSpecifications
    rw [List.drop_zero]
    exact List.Sublist.filter _ (List.drop_sublist _ _)
  simp only [joinOK, respectsJoinSpecifications, Bool.and_eq_true, Bool.or_eq_true] at eligible ⊢
  refine ⟨eligible.1, eligible.2.1, ?_, ?_⟩
  · rcases eligible.2.2.1 with empty | specified
    · left
      have none : joinSpecifications g 0 e.1 = [] := List.isEmpty_iff.mp empty
      exact List.isEmpty_iff.mpr (List.sublist_nil.mp (none ▸ subset))
    · exact Or.inr specified
  · exact List.all_eq_true.mpr (fun row present =>
      List.all_eq_true.mp eligible.2.2.2 row (subset.subset present))

theorem specified_join_destination (g : Game) (ap since : Nat) (entry specified : Nat × Nat × Nat)
    (protect : Nat → Option Nat) (eligible : joinOK g ap entry since protect = true)
    (pending : specified ∈ g.joinAtk.drop since) (source : specified.1 = entry.1)
    (required : chosenJoinTarget specified.2.1 = false) :
    currentJoinDestination g (joinDestination entry.2) =
      currentJoinDestination g (joinDestination specified.2) := by
  have record : specified ∈ joinSpecifications g since entry.1 :=
    List.mem_filter.mpr ⟨pending, by simp [source, required]⟩
  simp only [joinOK, respectsJoinSpecifications, Bool.and_eq_true] at eligible
  have agrees := List.all_eq_true.mp eligible.2.2.2 specified record
  exact (beq_iff_eq.mp agrees).symm

/-- W3b (509.4a, 506.3e): a creature put onto the battlefield blocking attacker a is blocking only if it
is a creature on the battlefield, a is still attacking, and its controller is a defending player for a
(the attacked player, the attacked planeswalker's controller, or the attacked battle's protector) -/
def joinBlkOK (s : CC) (e : Nat × Nat) : Bool :=
  onBfId s.c.ps.s.g e.1 && s.atk.contains e.2 &&
    (permOf s.c.ps.s.g e.1).any (fun p => !p.hasType SB.CT.battle &&
      (defOf s.c.ps.s.g s.prot (s.dfd e.2)).any (fun d => seatAllowed s.c.ps.s.g d p.ctrl))

/-- 801.3/508.7e: the defender must be within the attacking creature's
controller's range. A battle is itself in range when its protector is in range (801.2d). -/
def combatTargetInRange (s : CC) (entry : Nat × ATgt) : Bool :=
  let g := s.c.ps.s.g
  if (g.ext combatRangeTag).isEmpty then true
  else
    match permOf g entry.1 with
    | none => false
    | some attacker =>
      match combatRange g attacker.ctrl with
      | none => true
      | some range =>
        let ring := combatRangeRing g.pls.length g
        (defOf g s.prot entry.2).any (inRange ring range attacker.ctrl)

abbrev configuredReselectionInRange := combatTargetInRange

def reselectionMatchesChosenDefender (s : CC) (target : ATgt) : Bool :=
  match s.chosenCombatDefender with
  | none => true
  | some defender => defOf s.c.ps.s.g s.prot target == some defender

/-- W3b (508.7c): a reselected attack target must be an opponent of the attacking creature's
controller (the active player), a planeswalker an opponent controls or a battle an opponent protects -/
def reatkOK (s : CC) (e : Nat × ATgt) : Bool :=
  s.atk.contains e.1 && (atkTgtOK s.c.ps.s.g s.prot s.c.ps.s.g.pls.length s.c.ps.active e.2 &&
    (configuredReselectionInRange s e && reselectionMatchesChosenDefender s e.2))

/-- 508.4: creatures put onto the battlefield attacking join combat without being declared (no
508.1 costs or restrictions, no "whenever attacks" triggers); 508.4c a noncreature never joins.
W3b: creatures put onto the battlefield blocking join the blocks (509.4: no block declaration, no
block events: they never "blocked"; 509.4a/506.3e: only when legal), and reselections change what an
attacker attacks (508.7: no new attack, no event; 508.7c: only when legal) -/
def absorbA (s : CC) : CC :=
  let g := s.c.ps.s.g
  let requests := (g.joinAtk.drop s.joined).eraseDups
  let nw := requests.filter fun e => joinOK g s.c.ps.active e s.joined s.prot && !s.atk.contains e.1
  { s with atk := s.atk ++ (nw.map (·.1)).eraseDups, joined := g.joinAtk.length,
           dfd := fun i => match nw.find? (·.1 == i) with
             | some e => currentJoinDestination g (joinDestination e.2) | none => s.dfd i }

/-- W3b (509.4): the creatures put onto the battlefield blocking join the blocks when legal -/
def absorbB (s : CC) : CC :=
  let pending := (s.c.ps.s.g.joinBlk.drop s.joinedB).eraseDups
  let added := pending.filter fun pair => joinBlkOK s pair && !s.blk.contains pair
  { s with blk := s.blk ++ added, joinedB := s.c.ps.s.g.joinBlk.length }

theorem absorbB_mem_block (s : CC) (pair : Nat × Nat) :
    pair ∈ (absorbB s).blk ↔
      pair ∈ s.blk ∨ (pair ∈ s.c.ps.s.g.joinBlk.drop s.joinedB ∧ joinBlkOK s pair = true) := by
  simp only [absorbB, List.mem_append, List.mem_filter, List.mem_eraseDups, Bool.and_eq_true,
    Bool.not_eq_true']
  constructor
  · rintro (old | ⟨pending, legal, _⟩)
    · exact .inl old
    · exact .inr ⟨pending, legal⟩
  · rintro (old | ⟨pending, legal⟩)
    · exact .inl old
    · by_cases already : pair ∈ s.blk
      · exact .inl already
      · have missing : s.blk.contains pair = false :=
          Bool.eq_false_iff.mpr (fun present => already (List.contains_iff_mem.mp present))
        exact .inr ⟨pending, legal, missing⟩

def absorb (s : CC) : CC := absorbB (absorbA s)

/-- W3b (508.7): when b, legal reselections change what the attackers attack (the latest one counts);
when not b, nothing (the record's fields are kept as they are) -/
def absorbR (b : Bool) (s : CC) : CC :=
  let nr := if b then (s.c.ps.s.g.reatk.drop s.joinedR).filter (reatkOK s) else []
  { s with joinedR := if b then s.c.ps.s.g.reatk.length else s.joinedR,
           retiredWalkerTargets := if nr.isEmpty then s.retiredWalkerTargets
             else s.retiredWalkerTargets.filter (fun pair => !nr.any (·.1 == pair.1))
           dfd := fun i => match nr.reverse.find? (·.1 == i) with
             | some e => e.2 | none => s.dfd i }

/-- the 117.5 check move (no effect resolves during it) -/
def isChk : CMove → Bool
  | .t (.check _ _) => true
  | _ => false

theorem absorbR_false_dfd (s : CC) : (absorbR false s).dfd = s.dfd := by funext i; rfl

/-- the move's absorption: attackers and blocks joined after every move; reselections after every
move but the 117.5 check -/
def absorbM (m : CMove) (s : CC) : CC := absorbR (!isChk m) (absorb s)

/-- 509.1h (R92): the blocked status the declaration events fix: becomesBlocked a = blocked,
unblocked a = unblocked (in log order; the latest entry of an attacker is its status) -/
def blkOf : List Event → List (Nat × Bool)
  | [] => []
  | .becomesBlocked a :: es => (a, true) :: blkOf es
  | .unblocked a :: es => (a, false) :: blkOf es
  | _ :: es => blkOf es

/-- Exert restrictions are keyed by exerting player and battlefield identity. -/
def exertRestrictionTag : Nat := 116

private def exertAttackRows (es : List Event) : List (List Int) :=
  es.filterMap fun
    | .ext tag [player, permanent, 1] =>
      if tag == exertRestrictionTag then some [player, permanent] else none
    | _ => none

/-- Append declaration events and update the combat status they record.
An exert paid as an attack cost also records its pending untap restriction. -/
def logC (es : List Event) (s : CC) : CC :=
  let g := s.c.ps.s.g
  let exerted := exertAttackRows es
  let ext := if exerted.isEmpty then g.ext else fun tag =>
    if tag == exertRestrictionTag then
      (g.ext tag ++ exerted).eraseDups
    else g.ext tag
  { s with c := setGame { g with evs := if es.isEmpty then g.evs else g.evs ++ es,
                                 blkd := if es.isEmpty then g.blkd else g.blkd ++ blkOf es,
                                 ext } s.c }

theorem logC_other_ext (es : List Event) (s : CC) (tag : Nat)
    (other : tag ≠ exertRestrictionTag) : (logC es s).c.ps.s.g.ext tag = s.c.ps.s.g.ext tag := by
  unfold logC
  simp only [setGame]
  split <;> simp [other]

/-- 509.3a–d: one event per new pair and one per creature newly blocking or blocked. -/
def blockEvs (old new : List (Nat × Nat)) : List Event :=
  let fresh := new.eraseDups.filter fun b => !old.contains b
  let blockers := (fresh.map Prod.fst).eraseDups.filter fun b => !old.any (fun p => p.1 == b)
  let blocked := (fresh.map Prod.snd).eraseDups.filter fun a => !old.any (fun p => p.2 == a)
  (fresh.map fun (b, a) => Event.blocks b a) ++
    blockers.map Event.blocksAny ++ blocked.map Event.becomesBlocked

theorem blockEvs_same (pairs : List (Nat × Nat)) : blockEvs pairs pairs = [] := by
  have h : pairs.eraseDups.filter (fun p => !pairs.contains p) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    have hpairs : p ∈ pairs := List.mem_eraseDups.mp (List.mem_filter.mp hp).1
    simp [List.contains_iff_mem, hpairs] at hp
  simp [blockEvs, h]

-- A block shared by several creatures creates one summary event for each creature,
-- even if the same pair reaches the event log through multiple entries.
example : blockEvs [] [(1, 3), (1, 4), (2, 3), (1, 3)] =
    [.blocks 1 3, .blocks 1 4, .blocks 2 3, .blocksAny 1, .blocksAny 2,
      .becomesBlocked 3, .becomesBlocked 4] := by decide

/-- 506.5: the sole distinct blocker in the declaration, if any. -/
def declaredBlockerAlone (events : List Event) : Option Nat :=
  CR.Exal.alone ((events.filterMap fun
    | .blocks blocker _ => some blocker
    | _ => none).eraseDups)

def blocksAloneTag : Nat := 182

def blocksAloneEvs (events : List Event) : List Event :=
  (declaredBlockerAlone events).toList.map fun blocker =>
    .ext blocksAloneTag [Int.ofNat blocker]

theorem blocksAloneEvs_iff (events : List Event) (blocker : Nat) :
    Event.ext blocksAloneTag [Int.ofNat blocker] ∈ blocksAloneEvs events ↔
      declaredBlockerAlone events = some blocker := by
  cases h : declaredBlockerAlone events with
  | none => simp [blocksAloneEvs, h]
  | some id =>
    simp [blocksAloneEvs, h, Int.ofNat_inj, eq_comm]

/-- Done by Codex (GAPS 305). Log the declaration before absorbing creatures put onto
the battlefield attacking (508.3a, 508.4); use the effective block pairs for 509.3. -/
def attackEvs (ap : Nat) (attackers : List Nat) : List Event :=
  let declared := attackers.eraseDups
  declared.map Event.attacks ++ (CR.Exal.alone declared).toList.map (fun a => Event.attacksAlone a ap) ++
    (if attackers.isEmpty then [] else [Event.playerAttacks ap])

/-- Shared turns still attribute each declaration to the acting creature's controller. -/
def declaringController (g : Game) (ap attacker : Nat) : Nat :=
  if teamTurns g then ((findBf g attacker).map (ctlLive g)).getD ap else ap

def declaredAttackEvs (g : Game) (ap : Nat) (attackers : List Nat) : List Event :=
  if teamTurns g then
    let declared := attackers.eraseDups
    let controller := declaringController g ap
    declared.map Event.attacks ++
      (CR.Exal.alone declared).toList.map (fun a => Event.attacksAlone a (controller a)) ++
      ((declared.map controller).eraseDups).map Event.playerAttacks
  else attackEvs ap attackers

@[simp] theorem declaredAttackEvs_nil (g : Game) (ap : Nat) :
    declaredAttackEvs g ap [] = [] := by
  unfold declaredAttackEvs
  split <;> rfl

@[simp] theorem unblocked_not_mem_declaredAttackEvs (g : Game) (ap : Nat)
    (attackers : List Nat) (attacker : Nat) :
    Event.unblocked attacker ∉ declaredAttackEvs g ap attackers := by
  unfold declaredAttackEvs
  split <;> simp [attackEvs]

/-- Done by Codex (508.3e). Only a direct attack on a player counts for this event. -/
def directPlayer : ATgt → Option Nat
  | .pl p => some p
  | .pw _ | .battle _ => none

def attackPlayerEvs (ap : Nat) (attackers : List Nat) (target : Nat → ATgt) : List Event :=
  ((attackers.filterMap fun a => directPlayer (target a)).eraseDups).map (Event.playerAttacksPlayer ap)

/-- 805.4 and 508.3e: the team declares together, but the history of
an attack on a player belongs to the seat that controlled the creature. -/
def declaredPlayerAttackEvs (g : Game) (ap : Nat) (attackers : List Nat)
    (target : Nat → ATgt) : List Event :=
  if teamTurns g then
    let attacks := attackers.filterMap fun attacker => do
      let player ← directPlayer (target attacker)
      let creature ← findBf g attacker
      pure (ctlLive g creature, player)
    attacks.eraseDups.map fun (player, defender) => .playerAttacksPlayer player defender
  else attackPlayerEvs ap attackers target

theorem team_player_attack_event_iff (g : Game) (ap player defender : Nat) (attackers : List Nat)
    (target : Nat → ATgt) (sharedTurn : teamTurns g = true) :
    Event.playerAttacksPlayer player defender ∈ declaredPlayerAttackEvs g ap attackers target ↔
      ∃ attacker ∈ attackers, target attacker = .pl defender ∧
        ∃ creature, findBf g attacker = some creature ∧ ctlLive g creature = player := by
  simp only [declaredPlayerAttackEvs, sharedTurn, ite_true, List.mem_map, List.mem_eraseDups,
    List.mem_filterMap]
  constructor
  · rintro ⟨⟨controller, opponent⟩, ⟨attacker, present, emitted⟩, event⟩
    have names : controller = player ∧ opponent = defender := by simpa using event
    obtain ⟨rfl, rfl⟩ := names
    cases aim : target attacker <;> simp [aim, directPlayer] at emitted
    rename_i targetPlayer
    cases found : findBf g attacker <;> simp [found] at emitted
    exact ⟨attacker, present, by simp [aim, emitted.2], _, found, emitted.1⟩
  · rintro ⟨attacker, present, aim, creature, found, controlled⟩
    refine ⟨(player, defender), ⟨attacker, present, ?_⟩, rfl⟩
    simp [aim, directPlayer, found, controlled]

/-- Done by Codex (508.3b). Each distinct attacked player or permanent emits one event. -/
def attackedTargetEvs (attackers : List Nat) (target : Nat → ATgt) : List Event :=
  ((attackers.map target).eraseDups).map Event.targetAttacked

/-- 508.3a/c: keep each attacker, its controller, and its exact target together. -/
def creatureAttackEvsBy (controller : Nat → Nat) (attackers : List Nat) (target : Nat → ATgt) :
    List Event :=
  attackers.eraseDups.map fun attacker =>
    .creatureAttacksTarget attacker (controller attacker) (target attacker)

def creatureAttackEvs (ap : Nat) (attackers : List Nat) (target : Nat → ATgt) : List Event :=
  creatureAttackEvsBy (fun _ => ap) attackers target

def battleDefenderEventTag : Nat := 145

def battleDefenderEvents (after : CC) (attackers : List Nat) : List Event :=
  attackers.eraseDups.filterMap fun attacker => match after.dfd attacker with
    | .battle battle =>
      (blkDef after attacker).map fun defender =>
        .ext battleDefenderEventTag [(attacker : Int), (battle : Int), (defender : Int)]
    | _ => none

def hadToAttackTag : Nat := 179
def mustAttackEffectTag : Nat := 181

/-- Each active row represents one independent attack requirement. -/
def requiredAttackers (g : Game) : List Nat :=
  (g.ext mustAttackEffectTag).filterMap fun
    | [attacker, expires] => if lsLive g expires then some attacker.toNat else none
    | _ => none

/-- Target creature attacks each combat this turn if able. -/
def mustAttackThisTurn (creature : Nat) : EffI :=
  .book (fun g => CR.Ext.put g mustAttackEffectTag [Int.ofNat creature, Int.ofNat g.cleanups])
    (CR.Ext.put_book _ _)

theorem mustAttackThisTurn_records (g : Game) (creature : Nat) :
    requiredAttackers ((mustAttackThisTurn creature).run g) = requiredAttackers g ++ [creature] := by
  simp [mustAttackThisTurn, EffI.run, requiredAttackers, CR.Ext.put, lsLive, List.filterMap_append]

/-- Record requirements in force for the creatures that were actually declared. -/
def requiredAttackEvents (before : CC) (declared : List Nat) : List Event :=
  let g := before.c.ps.s.g
  let required := requiredAttackers g ++ g.goad.map (·.1)
  if required.isEmpty then [] else
    (declared.eraseDups.filter required.contains).map
      fun attacker => .ext hadToAttackTag [Int.ofNat attacker]

theorem requiredAttackEvents_nil (before : CC) : requiredAttackEvents before [] = [] := by
  dsimp only [requiredAttackEvents]
  split <;> rfl

@[simp] theorem unblocked_not_mem_requiredAttackEvents (before : CC) (declared : List Nat)
    (attacker : Nat) : Event.unblocked attacker ∉ requiredAttackEvents before declared := by
  dsimp only [requiredAttackEvents]
  split <;> simp

theorem mem_requiredAttackEvents (before : CC) (declared : List Nat) (attacker : Nat) :
    Event.ext hadToAttackTag [Int.ofNat attacker] ∈ requiredAttackEvents before declared ↔
      attacker ∈ declared ∧ (attacker ∈ requiredAttackers before.c.ps.s.g ∨
        ∃ entry ∈ before.c.ps.s.g.goad, entry.1 = attacker) := by
  let g := before.c.ps.s.g
  have member : attacker ∈ requiredAttackers g ++ g.goad.map (·.1) ↔
      attacker ∈ requiredAttackers g ∨ ∃ entry ∈ g.goad, entry.1 = attacker := by
    simp [List.mem_map]
  change _ ↔ attacker ∈ declared ∧ _
  rw [← member]
  dsimp only [requiredAttackEvents]
  split
  · rename_i empty
    have none := List.isEmpty_iff.mp empty
    simp [g, none]
  · constructor
    · intro present
      obtain ⟨id, membership, event⟩ := List.mem_map.mp present
      have same : id = attacker := Int.ofNat_inj.mp (by simpa using event)
      subst id
      simpa using List.mem_filter.mp membership
    · rintro ⟨present, required⟩
      apply List.mem_map.mpr
      exact ⟨attacker, by simp [present, g, required], rfl⟩

def attacksPlayerAloneTag : Nat := 180

def attacksPlayerAloneEvs (attackers : List Nat) (target : Nat → ATgt) : List Event :=
  let direct := attackers.eraseDups.filterMap fun attacker =>
    (directPlayer (target attacker)).map fun player => (attacker, player)
  direct.filterMap fun (attacker, player) =>
    if (direct.filter (·.2 == player)).length == 1 then
      some (.ext attacksPlayerAloneTag [Int.ofNat attacker, Int.ofNat player])
    else none

@[simp] theorem unblocked_not_mem_attacksPlayerAloneEvs (attackers : List Nat)
    (target : Nat → ATgt) (attacker : Nat) :
    Event.unblocked attacker ∉ attacksPlayerAloneEvs attackers target := by
  intro present
  obtain ⟨⟨_, _⟩, _, emitted⟩ := List.mem_filterMap.mp present
  split at emitted <;> split at emitted <;> simp at emitted

def attackDeclarationEvs (ap : Nat) (before after : CC) : List Event :=
  let declared := after.atk.filter (!before.atk.contains ·)
  let g := before.c.ps.s.g
  declaredAttackEvs g ap declared ++ declaredPlayerAttackEvs g ap declared after.dfd ++
    attackedTargetEvs declared after.dfd ++ creatureAttackEvsBy (declaringController g ap) declared after.dfd ++ battleDefenderEvents after declared ++
    requiredAttackEvents before declared ++ attacksPlayerAloneEvs declared after.dfd

/-- Card data puts (246, 0) in the layered ability parameters when
the permanent may be exerted as it attacks. -/
def exertAttackAbility : Nat := 246

def exertAttackKey (attacker : Nat) : Nat := 2 ^ 51 + attacker

/-- 508.1g/701.43d: only newly declared attackers can pay this optional cost.
The choice belongs to the actual controller, including on a shared turn. -/
def attackExertEvs (before after : CC) : List Event :=
  if before.attacksDeclared then [] else
    let g := before.c.ps.s.g
    ((after.atk.filter (!before.atk.contains ·)).eraseDups).filterMap fun id =>
      match findBf g id with
      | none => none
      | some o =>
        let player := ctlLive g o
        if (kwP6 g o).any (·.1 == exertAttackAbility) && g.picks (player, exertAttackKey id) == 1 then
          some (.ext exertRestrictionTag [player, id, 1])
        else none

theorem attackExertEvs_shape (before after : CC) (event : Event)
    (mem : event ∈ attackExertEvs before after) :
    ∃ player attacker : Nat, event = .ext exertRestrictionTag [player, attacker, 1] := by
  unfold attackExertEvs at mem
  split at mem
  · simp at mem
  · obtain ⟨attacker, _, h⟩ := List.mem_filterMap.mp mem
    cases found : findBf before.c.ps.s.g attacker with
    | none => simp [found] at h
    | some o =>
      simp only [found] at h
      split at h
      · exact ⟨ctlLive before.c.ps.s.g o, attacker, (Option.some.inj h).symm⟩
      · simp at h

/-- 607.2h: a reflexive trigger “when you do” sees this attack payment on its
own source. Exerting the permanent through another effect has a different event. -/
def whenExertedToAttack : GPat := fun o event =>
  match event with
  | .ext tag [_, attacker, 1] => tag == exertRestrictionTag && attacker == (o.p.id : Int)
  | _ => false

theorem attackExertEvs_alreadyDeclared (before after : CC) (h : before.attacksDeclared = true) :
    attackExertEvs before after = [] := by simp [attackExertEvs, h]

end CR.GameValidStack
