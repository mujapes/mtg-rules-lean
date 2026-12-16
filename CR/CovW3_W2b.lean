import CR.CovW2b_K03
import CR.PlayerAttacks
/-!
# W3: combat windows that need the step history (506.8d, 506.8e, 506.8f)

W3 hub: the step-begin events are logged in the game (GameValidAllP1.begT appends Event.begin), so a
card's window (Rules.castWhen nm pos g) can read which combat this is and which steps began this turn
(g.evs.drop g.tst). Windows: `firstBefore st` = "only before [st] (not 'during combat')": before the
point of the FIRST combat phase of the turn (506.8d), only before the declare attackers step ends if
blockers/damage are skipped (506.8e: the step [st] never begins), only before the precombat main phase
ends if the combat phase is skipped; `afterBlk` = "only during combat after blockers are declared"
(506.8f: not in a combat whose declare blockers step was skipped).
-/
namespace CR.CovW3_W2b
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.CovW2b_K03

/-- begin events of step code c this turn -/
def begun (g : Game) (c : Nat) : Nat :=
  ((g.evs.drop g.tst).filter (fun e => match e with | .begin c' _ => c' == c | _ => false)).length

private def keepCombatEvent (acc : List Event) (event : Event) : List Event :=
  match event with
  | .begin 4 _ => []
  | _ => event :: acc

/-- The events after the last beginning of combat this turn, in chronological order. -/
def thisCombat (g : Game) : List Event :=
  ((g.evs.drop g.tst).foldl keepCombatEvent []).reverse

private theorem reverse_combat_fold (events acc : List Event) :
    (events.foldl keepCombatEvent acc).reverse =
      events.foldl (fun acc e => match e with | .begin 4 _ => [] | _ => acc ++ [e])
        acc.reverse := by
  induction events generalizing acc with
  | nil => rfl
  | cons event rest ih =>
    simp only [List.foldl_cons, ih]
    congr 1
    cases event <;> try simp [keepCombatEvent]
    rename_i code player
    split <;> simp_all

theorem thisCombat_eq (g : Game) :
    thisCombat g =
      (g.evs.drop g.tst).foldl (fun acc e => match e with | .begin 4 _ => [] | _ => acc ++ [e]) [] :=
  reverse_combat_fold _ []

/-- 506.6: query the actual declaration in the most recent combat of this turn. -/
def attackedPlayerAloneThisCombat (g : Game) (creature player : Nat) : Bool :=
  CR.PlayerAttacks.attacksPlayerAlone (thisCombat g) creature player

theorem attackedPlayerAlone_restarts_at_combat (g : Game) (ap creature player : Nat) :
    attackedPlayerAloneThisCombat
      { g with tst := 0, evs := g.evs ++
          [.begin 4 ap, .creatureAttacksTarget creature ap (.pl player)] }
      creature player = true := by
  simp [attackedPlayerAloneThisCombat, thisCombat, List.foldl_append, keepCombatEvent,
    CR.PlayerAttacks.attacksPlayerAlone, CR.ExtraPhases.alone]

private def onlyCreature (ids : List Nat) (creature : Nat) : Bool :=
  ids.head? == some creature && ids.all (· == creature)

private theorem onlyCreature_iff (ids : List Nat) (creature : Nat) :
    onlyCreature ids creature = true ↔
      creature ∈ ids ∧ ∀ other ∈ ids, other = creature := by
  cases ids with
  | nil => simp [onlyCreature]
  | cons x rest =>
    simp only [onlyCreature, List.head?_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq,
      Option.some.injEq, List.mem_cons]
    constructor
    · rintro ⟨rfl, _, tail⟩
      refine ⟨.inl rfl, fun id h => h.elim (fun eq => eq) ?_⟩
      intro member
      exact beq_iff_eq.mp (List.all_eq_true.mp tail id member)
    · rintro ⟨_, all⟩
      have hx := all x (.inl rfl)
      exact ⟨hx, hx, List.all_eq_true.mpr fun id h => beq_iff_eq.mpr (all id (.inr h))⟩

/-- 506.6: check the current attacking creatures and destinations. -/
def attackingPlayerAlone (combat : CC) (creature player : Nat) : Bool :=
  onlyCreature (combat.atk.filter fun attacker => combat.dfd attacker == .pl player) creature

theorem attackingPlayerAlone_iff (combat : CC) (creature player : Nat) :
    attackingPlayerAlone combat creature player = true ↔
      creature ∈ combat.atk ∧ combat.dfd creature = .pl player ∧
        ∀ other ∈ combat.atk, combat.dfd other = .pl player → other = creature := by
  rw [attackingPlayerAlone, onlyCreature_iff]
  simp [and_assoc]

/-- 506.7: consult the requirements recorded at the actual declaration. -/
def hadToAttackThisCombat (g : Game) (creature : Nat) : Bool :=
  (thisCombat g).contains (.ext hadToAttackTag [Int.ofNat creature])

def blockedAloneThisCombat (g : Game) (creature : Nat) : Bool :=
  declaredBlockerAlone (thisCombat g) == some creature

/-- Current combat roles can change after the declaration. -/
def attackingAlone (combat : CC) (creature : Nat) : Bool :=
  onlyCreature combat.atk creature

def blockingAlone (combat : CC) (creature : Nat) : Bool :=
  onlyCreature (combat.blk.map Prod.fst) creature

theorem attackingAlone_iff (combat : CC) (creature : Nat) :
    attackingAlone combat creature = true ↔
      creature ∈ combat.atk ∧ ∀ other ∈ combat.atk, other = creature :=
  onlyCreature_iff _ _

theorem blockingAlone_iff (combat : CC) (creature : Nat) :
    blockingAlone combat creature = true ↔
      (∃ pair ∈ combat.blk, pair.1 = creature) ∧ ∀ pair ∈ combat.blk, pair.1 = creature := by
  rw [blockingAlone, onlyCreature_iff]
  simp

theorem one_blocker_many_attackers (blocker a b : Nat) :
    declaredBlockerAlone (blockEvs [] [(blocker, a), (blocker, b)]) = some blocker := by
  by_cases same : a = b
  · subst b
    simp [declaredBlockerAlone, blockEvs, List.eraseDups_cons, CR.Exal.alone]
  · simp [declaredBlockerAlone, blockEvs, List.eraseDups_cons, CR.Exal.alone, Ne.symm same]

example : declaredBlockerAlone (blockEvs [] [(11, 13), (12, 13)]) = none := by decide

/-- 508.6: current attacks depend on the live creature and current target. -/
def playerIsAttacking (combat : CC) (player defender : Nat) : Bool :=
  let g := combat.c.ps.s.g
  combat.atk.any fun attacker =>
    combat.dfd attacker == .pl defender &&
      (findBf g attacker).any (fun creature => ctlLive g creature == player)

/-- 508.6: declaration history keeps the original player target. -/
def playerAttackedThisCombat (g : Game) (player defender : Nat) : Bool :=
  (thisCombat g).contains (.playerAttacksPlayer player defender)

theorem playerIsAttacking_iff (combat : CC) (player defender : Nat) :
    playerIsAttacking combat player defender = true ↔
      ∃ attacker ∈ combat.atk, combat.dfd attacker = .pl defender ∧
        ∃ creature, findBf combat.c.ps.s.g attacker = some creature ∧
          ctlLive combat.c.ps.s.g creature = player := by
  simp [playerIsAttacking, List.any_eq_true, Bool.and_eq_true, Option.any_eq_true]

theorem clearing_attackers_does_not_erase_declaration (combat : CC) (player defender : Nat) :
    playerIsAttacking { combat with atk := [] } player defender = false ∧
      playerAttackedThisCombat ({ combat with atk := [] } : CC).c.ps.s.g player defender =
        playerAttackedThisCombat combat.c.ps.s.g player defender := by
  exact ⟨rfl, rfl⟩

def firstBefore (st : Step) (pos : TurnPos) (g : Game) : Bool :=
  (begun g (stepCode .beginCombat) == 0 && begun g (stepCode .main2) == 0) ||
  (begun g (stepCode .beginCombat) == 1 && inCombat pos && beforeStep st pos)

def afterBlk (pos : TurnPos) (g : Game) : Bool :=
  inCombat pos && fromStep .blockers pos && (thisCombat g).any (fun e => match e with | .begin 6 _ => true | _ => false)

/-- THEOREM (W3 hub, 500.1, 603.2b): entering a step logs exactly its begin event (after the turn-based
action's own events) -/
theorem begT_logs (abil : GO → List GPat) (p : TurnPos) (s : WG) (fx once mo) :
    (begT abil p s fx once mo).g.evs = s.g.evs ++ [Event.begin (stepCode p.step) p.active] := rfl

/-- THEOREM (506.8d): "only before [a point in combat]" without "during combat": once a second combat
phase has begun this turn the spell can't be cast; in the first combat only before that point -/
theorem first_combat_only (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (st : Step) (hR : R.castWhen o.p.name = firstBefore st) :
    (2 ≤ begun s.cc.c.ps.s.g (stepCode .beginCombat) → fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) ∧
    (begun s.cc.c.ps.s.g (stepCode .beginCombat) = 1 → (inCombat s.pos && beforeStep st s.pos) = false →
      fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) := by
  refine ⟨fun h2 => window_closed R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf ?_,
          fun h1 hb => window_closed R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf ?_⟩
  · rw [hR]; unfold firstBefore
    have e1 : (begun s.cc.c.ps.s.g (stepCode .beginCombat) == 0) = false := by simp; omega
    have e2 : (begun s.cc.c.ps.s.g (stepCode .beginCombat) == 1) = false := by simp; omega
    simp [e1, e2]
  · rw [hR]; unfold firstBefore
    have e1 : (begun s.cc.c.ps.s.g (stepCode .beginCombat) == 0) = false := by simp; omega
    simp [e1, h1, hb]

/-- THEOREM (506.8e): if blockers and damage are skipped in the first combat (no attackers), the window
"only before blockers are declared" is closed from the end of combat step on (that is: only before the
declare attackers step ends); if the combat phase was skipped, it is closed once the postcombat main
phase has begun (only before the precombat main phase ends) -/
theorem skipped_point (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hR : R.castWhen o.p.name = firstBefore .blockers) :
    (begun s.cc.c.ps.s.g (stepCode .beginCombat) = 1 → s.pos.step = .endCombat →
      fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) ∧
    (begun s.cc.c.ps.s.g (stepCode .beginCombat) = 0 → 1 ≤ begun s.cc.c.ps.s.g (stepCode .main2) →
      fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s) := by
  refine ⟨fun h1 he => window_closed R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf ?_,
          fun h0 hm => window_closed R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf ?_⟩
  · rw [hR]; unfold firstBefore
    have e1 : (begun s.cc.c.ps.s.g (stepCode .beginCombat) == 0) = false := by simp; omega
    simp only [stepCode] at h1 e1 ⊢; simp [h1, beforeStep, he, stepCode]
  · rw [hR]; unfold firstBefore
    have e2 : (begun s.cc.c.ps.s.g (stepCode .main2) == 0) = false := by simp; omega
    simp [h0, e2]

/-- THEOREM (506.8f): "only during combat after blockers are declared": in a combat whose declare
blockers step did not begin (skipped, 508.8), the spell can't be cast -/
theorem after_blockers_skipped (R ctr cpy dest tgt legal X a) (s : FC) (i md x : Nat) (tg : List Tgt) alt adds dv fd (o : GO)
    (hd : s.cc.c.ps.stepDone = false) (hf : findCast s.cc.c.ps.s.g (castPl s.cc.c.ps.s.g s.cc.c.ps.holder i) i = some o)
    (hR : R.castWhen o.p.name = afterBlk)
    (hn : (thisCombat s.cc.c.ps.s.g).any (fun e => match e with | .begin 6 _ => true | _ => false) = false) :
    fcstep R ctr cpy dest tgt legal X a s (.castC i md x tg alt adds dv fd) = s :=
  window_closed R ctr cpy dest tgt legal X a s i md x tg alt adds dv fd o hd hf (by rw [hR]; simp [afterBlk, hn])

end CR.CovW3_W2b
