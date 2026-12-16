import CR.GameMain
import CR.Require
import CR.Choice
import CR.Canon
/-!
# 508.1c/d, 509.1b/c and 101.2 in the whole-game loop: the declaration gate

GAPS 252. `CMove.apply0` accepted ANY attack/block declaration made of eligible creatures:
"can't attack/block" restrictions (508.1c/509.1b) and "attacks/blocks if able" requirements
(508.1d/509.1c: obey as many as possible without breaking a restriction) were only standalone
(`Require.lean`, `Goad.lean`). Here every attack and block input passes a gate first:

* `DRules`   : the restrictions and requirements in force in a state (data: they come from
               the permanents' abilities and resolved effects, like `Rules.abil`);
* `atkCands` : EVERY attack the active player could declare in that state: each eligible
               creature (508.1a) attacks nothing or one of the possible targets;
* `blkCands` : subsets of possible (blocker, attacker) pairs that pass the combined block checks;
* `gate`     : the declaration is one of those candidates and `Req.maxOK` over them;
               repeat declarations are refused and other inputs pass;
* `dstep`    : a refused declaration changes nothing (the player must declare again).

THEOREMS
* `drun_lrun`        : a gated run IS an ungated run of the accepted inputs, so
* `gated_game_ok`    : every whole-game invariant (`GameMain.GameOK`) holds under the gate;
* `accepted_legal`   : an accepted declaration breaks no restriction (101.2: restrictions win);
* `accepted_max`     : if some legal declaration obeys every requirement, the accepted one does;
* `cant_beats_must`  : "c can't attack" + "c attacks each combat if able": c never attacks;
* `exists_ok`        : the gate never deadlocks: if declaring nothing is legal, some
                       candidate passes (an attack/block declaration is always possible).
-/
namespace CR.DeclGate
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.GameLeaveAll CR.SeatOK CR.GameMain

abbrev ADecl := List (Nat × ATgt)
abbrev BDecl := List (Nat × Nat)

structure DRules where
  aRestr : FC → ADecl → Bool := fun _ _ => true          -- 508.1c
  aReqs  : FC → List (ADecl → Bool) := fun _ => []       -- 508.1d
  aTgts  : FC → List ATgt := fun _ => []                 -- 508.1b: what may be attacked
  bRestr : FC → BDecl → Bool := fun _ _ => true          -- 509.1b
  bReqs  : FC → List (BDecl → Bool) := fun _ => []       -- 509.1c

/-- Keep the proposed attacks aimed at one defending player, including
attacks on planeswalkers they control or battles they protect. -/
def attacksFacing (s : FC) (defender : Nat) (attacks : ADecl) : ADecl :=
  attacks.filter fun entry => defOf s.cc.c.ps.s.g s.cc.prot entry.2 == some defender

/-- Add defender-specific rules without narrowing the declaration seen
by the existing whole-group rules. -/
def withDefenderAttackRules (D : DRules) (defender : Nat)
    (restrict : FC → ADecl → Bool) (requirements : FC → List (ADecl → Bool)) : DRules :=
  { D with
    aRestr := fun s attacks => D.aRestr s attacks && restrict s (attacksFacing s defender attacks)
    aReqs := fun s => D.aReqs s ++ (requirements s).map (fun requirement attacks =>
      requirement (attacksFacing s defender attacks)) }

theorem mem_attacksFacing (s : FC) (defender : Nat) (attacks : ADecl) (entry : Nat × ATgt) :
    entry ∈ attacksFacing s defender attacks ↔
      entry ∈ attacks ∧ defOf s.cc.c.ps.s.g s.cc.prot entry.2 = some defender := by
  simp [attacksFacing]

theorem defender_attack_requirement_count (D : DRules) (s : FC) (defender : Nat)
    (restrict : FC → ADecl → Bool) (requirements : FC → List (ADecl → Bool)) (attacks : ADecl) :
    Req.count ((withDefenderAttackRules D defender restrict requirements).aReqs s) attacks =
      Req.count (D.aReqs s) attacks + Req.count (requirements s) (attacksFacing s defender attacks) := by
  simp [withDefenderAttackRules, Req.count, List.filter_append, List.filter_map, Function.comp_def]

/-- Project the combined declaration onto blocks made by one defender
against attackers assigned to that defender. -/
def blocksForDefender (s : FC) (defender : Nat) (blocks : BDecl) : BDecl :=
  blocks.filter fun entry =>
    (permOf s.cc.c.ps.s.g entry.1).any (fun blocker => blocker.ctrl == defender) &&
      blkDef s.cc entry.2 == some defender

def withDefenderBlockRules (D : DRules) (defender : Nat)
    (restrict : FC → BDecl → Bool) (requirements : FC → List (BDecl → Bool)) : DRules :=
  { D with
    bRestr := fun s blocks => D.bRestr s blocks && restrict s (blocksForDefender s defender blocks)
    bReqs := fun s => D.bReqs s ++ (requirements s).map (fun requirement blocks =>
      requirement (blocksForDefender s defender blocks)) }

theorem mem_blocksForDefender (s : FC) (defender : Nat) (blocks : BDecl) (entry : Nat × Nat) :
    entry ∈ blocksForDefender s defender blocks ↔
      entry ∈ blocks ∧ blkDef s.cc entry.2 = some defender ∧
        ∃ blocker, permOf s.cc.c.ps.s.g entry.1 = some blocker ∧ blocker.ctrl = defender := by
  simp only [blocksForDefender, List.mem_filter, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true]
  exact ⟨fun h => ⟨h.1, h.2.2, h.2.1⟩, fun h => ⟨h.1, h.2.2, h.2.1⟩⟩

theorem defender_block_requirement_count (D : DRules) (s : FC) (defender : Nat)
    (restrict : FC → BDecl → Bool) (requirements : FC → List (BDecl → Bool)) (blocks : BDecl) :
    Req.count ((withDefenderBlockRules D defender restrict requirements).bReqs s) blocks =
      Req.count (D.bReqs s) blocks + Req.count (requirements s) (blocksForDefender s defender blocks) := by
  simp [withDefenderBlockRules, Req.count, List.filter_append, List.filter_map, Function.comp_def]

/-- each creature: no attack, or attack one of `ts` -/
def opts (ts : List ATgt) : List Nat → List ADecl
  | [] => [[]]
  | c :: cs => let r := opts ts cs; r ++ ts.flatMap fun t => r.map ((c, t) :: ·)

def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => let r := subsets xs; r ++ r.map (x :: ·)

theorem nil_opts (ts : List ATgt) : ∀ cs, ([] : ADecl) ∈ opts ts cs
  | [] => by simp [opts]
  | c :: cs => by simp only [opts, List.mem_append]; exact Or.inl (nil_opts ts cs)

theorem nil_subsets {α : Type} : ∀ l : List α, [] ∈ subsets l
  | [] => by simp [subsets]
  | x :: xs => by simp only [subsets, List.mem_append]; exact Or.inl (nil_subsets xs)

private theorem opts_targets (targets : List ATgt) :
    ∀ (creatures : List Nat) (attacks : ADecl), attacks ∈ opts targets creatures →
      ∀ entry ∈ attacks, entry.2 ∈ targets
  | [], attacks, possible, entry, present => by simp [opts] at possible; simp [possible] at present
  | creature :: creatures, attacks, possible, entry, present => by
    simp only [opts, List.mem_append, List.mem_flatMap, List.mem_map] at possible
    rcases possible with old | ⟨target, allowed, rest, candidate, rfl⟩
    · exact opts_targets targets creatures attacks old entry present
    · rcases List.mem_cons.mp present with rfl | later
      · exact allowed
      · exact opts_targets targets creatures rest candidate entry later

private theorem opts_attacker_sublist (targets : List ATgt) :
    ∀ (creatures : List Nat) (attacks : ADecl), attacks ∈ opts targets creatures →
      (attacks.map Prod.fst).Sublist creatures
  | [], attacks, possible => by
    simp [opts] at possible
    subst attacks
    exact .slnil
  | creature :: creatures, attacks, possible => by
    simp only [opts, List.mem_append, List.mem_flatMap, List.mem_map] at possible
    rcases possible with old | ⟨target, _, rest, candidate, rfl⟩
    · exact .cons creature (opts_attacker_sublist targets creatures attacks old)
    · exact .cons_cons creature (opts_attacker_sublist targets creatures rest candidate)

private theorem sublist_is_attack_candidate (targets : List ATgt) (creatures : List Nat)
    (attacks : ADecl) (sources : (attacks.map Prod.fst).Sublist creatures)
    (allTargets : ∀ entry ∈ attacks, entry.2 ∈ targets) : attacks ∈ opts targets creatures := by
  induction creatures generalizing attacks with
  | nil =>
    have empty := List.sublist_nil.mp sources
    cases attacks <;> simp_all [opts]
  | cons creature rest ih =>
    simp only [opts, List.mem_append, List.mem_flatMap, List.mem_map]
    rcases List.sublist_cons_iff.mp sources with skipped | ⟨_, chosen, tail⟩
    · exact .inl (ih attacks skipped allTargets)
    · cases attacks with
      | nil => simp at chosen
      | cons entry remaining =>
        obtain ⟨source, remainingSources⟩ := List.cons.inj chosen
        refine .inr ⟨entry.2, allTargets entry (by simp), remaining, ih remaining ?_ ?_, ?_⟩
        · rw [remainingSources]
          exact tail
        · exact fun item present => allTargets item (List.mem_cons_of_mem _ present)
        · exact congrArg (· :: remaining) (Prod.ext source.symm rfl)

/-- A supplied target is a candidate only if the combat loop could
accept it for this declaration. -/
def attackCandidateTargets (D : DRules) (s : FC) : List ATgt :=
  let g := s.cc.c.ps.s.g
  (D.aTgts s).filter fun target =>
    atkTgtOK g s.cc.prot g.pls.length s.pos.active target &&
      reselectionMatchesChosenDefender s.cc target

def attackCandidateSources (s : FC) : List Nat :=
  (Gm.eligible s.cc.c.ps.s.g s.pos.active).filter (!s.cc.atk.contains ·)

def attackRangesOK (s : FC) (attacks : ADecl) : Bool :=
  if (s.cc.c.ps.s.g.ext combatRangeTag).isEmpty then true
  else attacks.all (combatTargetInRange s.cc)

def atkCands (D : DRules) (s : FC) : List ADecl :=
  let candidates := opts (attackCandidateTargets D s) (attackCandidateSources s)
  if (s.cc.c.ps.s.g.ext combatRangeTag).isEmpty then candidates
  else candidates.filter (attackRangesOK s)

theorem mem_atkCands (D : DRules) (s : FC) (attacks : ADecl) :
    attacks ∈ atkCands D s ↔
      attacks ∈ opts (attackCandidateTargets D s) (attackCandidateSources s) ∧
        attackRangesOK s attacks = true := by
  dsimp only [atkCands]
  split
  · rename_i unrestricted
    simp only [attackRangesOK, unrestricted, ite_true, and_true]
  · rename_i limited
    simp only [attackRangesOK, limited, List.mem_filter]

def attackCandidate (D : DRules) (s : FC) (attacks : ADecl) : Bool :=
  let targets := attackCandidateTargets D s
  (attacks.map Prod.fst).isSublist (attackCandidateSources s) &&
    (attacks.all fun entry => targets.contains entry.2) && attackRangesOK s attacks

theorem attackCandidate_iff (D : DRules) (s : FC) (attacks : ADecl) :
    attackCandidate D s attacks = true ↔ attacks ∈ atkCands D s := by
  simp only [attackCandidate, mem_atkCands, Bool.and_eq_true, List.isSublist_iff_sublist,
    List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun h => ⟨sublist_is_attack_candidate _ _ _ h.1.1 h.1.2, h.2⟩,
    fun h => ⟨⟨opts_attacker_sublist _ _ _ h.1, fun entry present => opts_targets _ _ _ h.1 entry present⟩, h.2⟩⟩

theorem atkCands_target_checks (D : DRules) (s : FC) (attacks : ADecl) (entry : Nat × ATgt)
    (candidate : attacks ∈ atkCands D s) (present : entry ∈ attacks) :
    atkTgtOK s.cc.c.ps.s.g s.cc.prot s.cc.c.ps.s.g.pls.length s.pos.active entry.2 = true ∧
      reselectionMatchesChosenDefender s.cc entry.2 = true ∧ combatTargetInRange s.cc entry = true := by
  obtain ⟨options, range⟩ := (mem_atkCands D s attacks).mp candidate
  have target := Bool.and_eq_true_iff.mp (List.mem_filter.mp (opts_targets _ _ _ options entry present)).2
  refine ⟨target.1, target.2, ?_⟩
  cases config : (s.cc.c.ps.s.g.ext combatRangeTag).isEmpty with
  | true => simp only [combatTargetInRange, config, ite_true]
  | false =>
    simp only [attackRangesOK, config, Bool.false_eq_true, ite_false] at range
    exact List.all_eq_true.mp range entry present

/-- 509.1a: (blocker, attacker) pairs a defending player could declare -/
def blkPairs (s : FC) : BDecl :=
  s.cc.atk.flatMap fun a =>
    ((blkDef s.cc a).toList).flatMap fun d =>
      (eligibleB s.cc.c.ps.s.g d [a]).filter fun p => declaredBlockEvasion s.cc.c.ps.s.g d p.1 p.2

private theorem blockCapacityOK_sublist (g : Game) {small large : BDecl}
    (sub : small.Sublist large) (legal : blockCapacityOK g large = true) :
    blockCapacityOK g small = true := by
  apply List.all_eq_true.mpr
  intro pair present
  rcases pair with ⟨blocker, attacker⟩
  have bound := List.all_eq_true.mp legal (blocker, attacker) (sub.subset present)
  change (match blockCapacity g blocker with
    | none => true
    | some limit => decide ((small.filter (fun p => p.1 == blocker)).length ≤ limit)) = true
  cases capacity : blockCapacity g blocker with
  | none => rfl
  | some limit =>
    have largeBound : (large.filter (fun p => p.1 == blocker)).length ≤ limit := by
      simpa [capacity] using bound
    have smaller := (sub.filter (fun p => p.1 == blocker)).length_le
    exact decide_eq_true (Nat.le_trans smaller largeBound)

private theorem blockCapacityOK_perm (g : Game) {left right : BDecl} (permutation : left.Perm right) :
    blockCapacityOK g left = blockCapacityOK g right := by
  suffices preserve :
      ∀ {a b : BDecl}, a.Perm b → blockCapacityOK g a = true → blockCapacityOK g b = true by
    exact Bool.eq_iff_iff.mpr ⟨preserve permutation, preserve permutation.symm⟩
  intro a b perm accepted
  apply List.all_eq_true.mpr
  intro pair member
  rcases pair with ⟨blocker, attacker⟩
  have h := List.all_eq_true.mp accepted (blocker, attacker) (perm.mem_iff.mpr member)
  have equal := (perm.filter (fun p => p.1 == blocker)).length_eq
  change (match blockCapacity g blocker with
    | none => true
    | some limit => decide ((b.filter (fun p => p.1 == blocker)).length ≤ limit)) = true
  cases capacity : blockCapacity g blocker with
  | none => rfl
  | some limit =>
    have bound : (a.filter (fun p => p.1 == blocker)).length ≤ limit := by
      simpa [capacity] using h
    exact decide_eq_true (equal ▸ bound)

private def capacitySubsets (g : Game) (chosen : BDecl) : BDecl → List BDecl
  | [] => [[]]
  | pair :: remaining =>
    let without := capacitySubsets g chosen remaining
    if blockCapacityOK g (pair :: chosen) then
      without ++ (capacitySubsets g (pair :: chosen) remaining).map (pair :: ·)
    else without

private theorem capacitySubsets_eq (g : Game) (chosen possible : BDecl)
    (legal : blockCapacityOK g chosen = true) :
    capacitySubsets g chosen possible =
      (subsets possible).filter (fun blocks => blockCapacityOK g (blocks ++ chosen)) := by
  induction possible generalizing chosen with
  | nil => simp [capacitySubsets, subsets, legal]
  | cons pair remaining ih =>
    simp only [capacitySubsets, subsets, List.filter_append, List.filter_map, ih chosen legal]
    have rearranged :
        ((fun blocks : BDecl => blockCapacityOK g (blocks ++ chosen)) ∘ fun blocks => pair :: blocks) =
          (fun blocks => blockCapacityOK g (blocks ++ pair :: chosen)) := by
      funext blocks
      exact blockCapacityOK_perm g List.perm_middle.symm
    rw [rearranged]
    split
    · rename_i extended
      rw [ih _ extended]
    · rename_i refused
      have empty : ((subsets remaining).filter
          (fun blocks => blockCapacityOK g (blocks ++ pair :: chosen))) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro blocks membership
        have accepted := (List.mem_filter.mp membership).2
        have chosenSublist : (pair :: chosen).Sublist (blocks ++ pair :: chosen) := List.sublist_append_right _ _
        exact refused (blockCapacityOK_sublist g chosenSublist accepted)
      simp [empty]

def blkCands (s : FC) : List BDecl :=
  (capacitySubsets s.cc.c.ps.s.g [] (blkPairs s)).filter
    (blockProposalOK { s.cc with blocksDeclared := false })

/-- Pruning an over-capacity choice during enumeration preserves exactly
the candidate sequence obtained by generating all subsets first. -/
theorem blkCands_eq_filtered_subsets (s : FC) :
    blkCands s = (subsets (blkPairs s)).filter (blockProposalOK { s.cc with blocksDeclared := false }) := by
  unfold blkCands
  rw [capacitySubsets_eq _ _ _ (by simp [blockCapacityOK]), List.filter_filter]
  simp only [List.append_nil]
  congr
  funext blocks
  cases capacity : blockCapacityOK s.cc.c.ps.s.g blocks <;> simp [blockProposalOK, capacity]

theorem nil_blkCands (s : FC) : [] ∈ blkCands s := by
  rw [blkCands_eq_filtered_subsets]
  exact List.mem_filter.mpr ⟨nil_subsets _, by simp [blockProposalOK, blkDecl, menaceKeep, blockCapacityOK]⟩

theorem blkCands_proposal (s : FC) (blocks : BDecl) (fresh : s.cc.blocksDeclared = false)
    (candidate : blocks ∈ blkCands s) : blockProposalOK s.cc blocks = true := by
  have legal := (List.mem_filter.mp candidate).2
  have same : { s.cc with blocksDeclared := false } = s.cc :=
    congrArg (fun declared => { s.cc with blocksDeclared := declared }) fresh.symm
  rw [same] at legal
  exact legal

/-- Defenders who have an attacker to block, in turn order from the
active player. A defender with no blocks still submits an empty group. -/
def blockerDeclarationOrder (n : Nat) (s : FC) : List Nat :=
  (Choice.apOrder n s.pos.active).filter fun defender =>
    liveP s.cc.c.ps.s.g defender &&
      s.cc.atk.any fun attacker => blkDef s.cc attacker == some defender

private def combatAnnouncementReady (s : FC) : Bool :=
  !needProt s && !waitF s && !out s

/-- Validate one group per defender in APNAP order. Return the same
block pairs in the enumeration order used by the combined gate. -/
def orderedBlocks (n : Nat) (s : FC) (groups : List (Nat × BDecl)) : Option BDecl :=
  let blocks := groups.flatMap (·.2)
  let possible := blkPairs s
  if combatAnnouncementReady s && groups.map (·.1) == blockerDeclarationOrder n s &&
      groups.all (fun group => blocksForDefender s group.1 group.2 == group.2) &&
      decide blocks.Nodup && blocks.all possible.contains then
    some (possible.eraseDups.filter blocks.contains)
  else none

theorem orderedBlocks_has_defender_order (n : Nat) (s : FC) (groups : List (Nat × BDecl))
    (blocks : BDecl) (accepted : orderedBlocks n s groups = some blocks) :
    groups.map (·.1) = blockerDeclarationOrder n s := by
  unfold orderedBlocks at accepted
  dsimp only at accepted
  split at accepted
  · rename_i checks
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at checks
    exact checks.1.1.1.2
  · contradiction

abbrev DamageDecl := List (Nat × Tgt × Nat)

/-- Use APNAP seat order in individual-turn combat. With shared team
turns, the attacking team's seats announce before the defending team. -/
def damageDeclarationOrder (n : Nat) (s : FC) : List Nat :=
  let g := s.cc.c.ps.s.g
  let dealers := stepDealersC s.cc
  let seats := (Choice.apOrder n s.pos.active).filter fun player =>
    liveP g player && dealers.any (fun id => (permOf g id).any (fun p => p.ctrl == player))
  if teamTurns g then
    let attackingSide := fun player => teamOf g player == teamOf g s.pos.active
    seats.filter attackingSide ++ seats.filter (fun player => !attackingSide player)
  else seats

private def readyForDamageAnnouncements (s : FC) : Bool :=
  combatAnnouncementReady s && s.pos.step == .damage && !s.cc.c.ps.stepDone && decide (s.cc.stage < 2)

private def damageGroupOwned (s : FC) (group : Nat × DamageDecl) : Bool :=
  group.2.all fun row =>
    (permOf s.cc.c.ps.s.g row.1).any (fun p => p.ctrl == group.1)

private def damageTotalsOK (s : CC) (dealers : List Nat) (assignments : DamageDecl) : Bool :=
  amountsOKC s.c.ps.s.g dealers s.atk s.blk (combatDamageDestination s) (assignments.map (normalizeWalkerSpill s))

private def controlledDamageDealers (s : CC) (player : Nat) : List Nat :=
  (stepDealersC s).filter fun id => (permOf s.c.ps.s.g id).any (fun p => p.ctrl == player)

def playerDamageTotalsOK (s : CC) (player : Nat) (assignments : DamageDecl) : Bool :=
  damageTotalsOK s (controlledDamageDealers s player) assignments

private def orderedDamageUsing (ready : FC → Bool) (n : Nat) (s : FC) (groups : List (Nat × DamageDecl)) : Option DamageDecl :=
  let assignments := groups.flatMap (·.2)
  if ready s &&
      groups.map (·.1) == damageDeclarationOrder n s &&
      groups.all (damageGroupOwned s) &&
      (damageProposalOK s.cc assignments && damageAnnouncementsOK s.cc assignments) then
    some assignments
  else none

def orderedDamage (n : Nat) (s : FC) (groups : List (Nat × DamageDecl)) : Option DamageDecl :=
  orderedDamageUsing readyForDamageAnnouncements n s groups

private def canonicalDamageReady (R : Rules) (s : FC) : Bool :=
  if EndPhaseResolution.regularDamageWindow s then
    combatAnnouncementReady s && s.cc.c.ps.stepDone && !EndPhaseResolution.skipsRegularDamage R s
  else readyForDamageAnnouncements s

theorem orderedDamage_has_announcement_order (n : Nat) (s : FC) (groups : List (Nat × DamageDecl))
    (assignments : DamageDecl) (accepted : orderedDamage n s groups = some assignments) :
    groups.map (·.1) = damageDeclarationOrder n s := by
  unfold orderedDamage orderedDamageUsing at accepted
  dsimp only at accepted
  split at accepted
  · rename_i checks
    simp only [Bool.and_eq_true, beq_iff_eq] at checks
    exact checks.1.1.2
  · contradiction

/-- The validated announcement also passes the main loop's ordering
check for the combined damage input. -/
theorem orderedDamage_passes_combined_order (n : Nat) (s : FC) (groups : List (Nat × DamageDecl))
    (assignments : DamageDecl) (accepted : orderedDamage n s groups = some assignments) :
    damageAnnouncementsOK s.cc assignments = true := by
  unfold orderedDamage orderedDamageUsing at accepted
  dsimp only at accepted
  split at accepted
  · rename_i checks
    cases accepted
    simp only [Bool.and_eq_true] at checks
    exact checks.2.2
  · contradiction

/-- Every accepted damage row belongs to a creature controlled by the
player who submitted that group. -/
theorem orderedDamage_sources_controlled (n : Nat) (s : FC) (groups : List (Nat × DamageDecl))
    (assignments : DamageDecl) (accepted : orderedDamage n s groups = some assignments)
    (group : Nat × DamageDecl) (submitted : group ∈ groups)
    (row : Nat × Tgt × Nat) (present : row ∈ group.2) :
    ∃ creature, permOf s.cc.c.ps.s.g row.1 = some creature ∧ creature.ctrl = group.1 := by
  unfold orderedDamage orderedDamageUsing at accepted
  dsimp only at accepted
  split at accepted
  · rename_i checks
    simp only [Bool.and_eq_true, List.all_eq_true] at checks
    have owned := checks.1.2 group submitted
    simp only [damageGroupOwned, List.all_eq_true] at owned
    simpa only [Option.any_eq_true, beq_iff_eq] using owned row present
  · contradiction

inductive PendingAnnouncements where
  | none
  | blockers (groups : List (Nat × BDecl))
  | damage (groups : List (Nat × DamageDecl))

structure DeclarationState where
  game : FC
  pending : PendingAnnouncements := .none

inductive DeclarationInput where
  | game (input : FIn)
  | blockers (defender : Nat) (blocks : BDecl)
  | damage (player : Nat) (assignments : DamageDecl)

/-- "creature c attacks each combat if able" (a requirement) -/
def mustAttack (c : Nat) (as : ADecl) : Bool := as.any (·.1 == c)

namespace GoadRequirement

/-- one step of `dedup`: add x unless it is there already -/
def dstep (acc : List (Nat × Nat)) (x : Nat × Nat) : List (Nat × Nat) :=
  if acc.contains x then acc else acc ++ [x]

/-- keep the first copy of each element (order of first appearance) -/
def dedup (l : List (Nat × Nat)) : List (Nat × Nat) := l.foldl dstep []

theorem dstep_mem (acc : List (Nat × Nat)) (x z : Nat × Nat) : z ∈ dstep acc x ↔ z ∈ acc ∨ z = x := by
  unfold dstep; split
  · rename_i h
    have hx : x ∈ acc := by simpa using h
    constructor
    · exact Or.inl
    · rintro (h1 | h1)
      · exact h1
      · exact h1 ▸ hx
  · rw [List.mem_append, List.mem_singleton]

theorem dedup_mem_aux : ∀ (l acc : List (Nat × Nat)) (z : Nat × Nat),
    z ∈ l.foldl dstep acc ↔ z ∈ acc ∨ z ∈ l
  | [], acc, z => by simp
  | y :: ys, acc, z => by
    rw [List.foldl_cons, dedup_mem_aux ys, dstep_mem, List.mem_cons, or_assoc]

theorem dedup_mem (l : List (Nat × Nat)) (x : Nat × Nat) : x ∈ dedup l ↔ x ∈ l := by
  unfold dedup; rw [dedup_mem_aux]; simp

theorem dedup_snoc (l : List (Nat × Nat)) (x : Nat × Nat) : dedup (l ++ [x]) = dstep (dedup l) x := by
  unfold dedup; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem dedup_snoc_mem (l : List (Nat × Nat)) (x : Nat × Nat) (h : x ∈ l) :
    dedup (l ++ [x]) = dedup l := by
  have hm : x ∈ dedup l := (dedup_mem l x).mpr h
  rw [dedup_snoc]; unfold dstep; simp [hm]

theorem dedup_snoc_new (l : List (Nat × Nat)) (x : Nat × Nat) (h : x ∉ l) :
    dedup (l ++ [x]) = dedup l ++ [x] := by
  have hm : x ∉ dedup l := fun h' => h ((dedup_mem l x).mp h')
  rw [dedup_snoc]; unfold dstep; simp [hm]

/-- the goad designations in force: distinct (creature, goading player) pairs of Game.goad -/
def goadPairs (g : Game) : List (Nat × Nat) := dedup (g.goad.map fun e => (e.1, e.2.1))

/-- 701.15b: "c attacks" -/
abbrev reqAtk := mustAttack
/-- 701.15b: "c attacks a player other than p" -/
def reqOther (c p : Nat) : ADecl → Bool :=
  fun as => as.any fun x => x.1 == c && (match x.2 with | .pl q => q != p | _ => false)

def goadReqsG (g : Game) : List (ADecl → Bool) :=
  (goadPairs g).flatMap fun cp => [reqAtk cp.1, reqOther cp.1 cp.2]

end GoadRequirement

/-- Card-supplied declaration rules and requirements recorded by resolving effects. -/
def attackRequirements (D : DRules) (s : FC) : List (ADecl → Bool) :=
  D.aReqs s ++ (requiredAttackers s.cc.c.ps.s.g).map mustAttack ++
    GoadRequirement.goadReqsG s.cc.c.ps.s.g

theorem recorded_attack_requirement (D : DRules) (s : FC) (attacker : Nat)
    (required : attacker ∈ requiredAttackers s.cc.c.ps.s.g) :
    mustAttack attacker ∈ attackRequirements D s :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem required))

/-- A declaration meeting every requirement cannot be improved by another candidate. -/
def attackGate (D : DRules) (s : FC) (attacks : ADecl) : Bool :=
  attackCandidate D s attacks &&
    let requirements := attackRequirements D s
    if requirements.all (· attacks) then D.aRestr s attacks
    else Req.maxOK (D.aRestr s) requirements (atkCands D s) attacks

@[simp] theorem attackGate_eq (D : DRules) (s : FC) (attacks : ADecl) :
    attackGate D s attacks =
      (decide (attacks ∈ atkCands D s) &&
        Req.maxOK (D.aRestr s) (attackRequirements D s) (atkCands D s) attacks) := by
  have candidate : attackCandidate D s attacks = decide (attacks ∈ atkCands D s) := by
    by_cases present : attacks ∈ atkCands D s
    · simp [present, (attackCandidate_iff D s attacks).mpr present]
    · have absent := Bool.eq_false_iff.mpr (fun accepted => present ((attackCandidate_iff D s attacks).mp accepted))
      simp [present, absent]
  dsimp only [attackGate]
  rw [candidate]
  split
  · rename_i all
    have maximal : Req.count (attackRequirements D s) attacks = (attackRequirements D s).length :=
      List.length_filter_eq_length_iff.mpr (List.all_eq_true.mp all)
    have bounded : (atkCands D s).all (fun other =>
        !D.aRestr s other || Req.count (attackRequirements D s) other ≤ (attackRequirements D s).length) =
      true := by
      apply List.all_eq_true.mpr
      intro other _
      simp [Req.count_le]
    simp [Req.maxOK, maximal, bounded]
  · rfl

def gate (D : DRules) (s : FC) : FIn → Bool
  | .attack as => !s.cc.attacksDeclared && attackGate D s as
  | .block B => !s.cc.blocksDeclared &&
      (decide (B ∈ blkCands s) && Req.maxOK (D.bRestr s) (D.bReqs s) (blkCands s) B)
  | _ => true

/-- Done by Codex (508.1). The single attacker declaration has already taken effect. -/
theorem repeat_attack_refused (D : DRules) (s : FC) (as : ADecl) (h : s.cc.attacksDeclared = true) :
    gate D s (.attack as) = false := by
  simp [gate, h]

/-- Done by Codex (509.1). The combined blocker declaration has already taken effect. -/
theorem repeat_block_refused (D : DRules) (s : FC) (B : BDecl) (h : s.cc.blocksDeclared = true) :
    gate D s (.block B) = false := by
  simp [gate, h]

/-- an accepted attack is one of the possible ones and obeys 508.1c/d -/
theorem gate_atk {D : DRules} {s : FC} {as : ADecl} (h : gate D s (.attack as) = true) :
    as ∈ atkCands D s ∧ Req.maxOK (D.aRestr s) (attackRequirements D s) (atkCands D s) as = true := by
  simp only [gate, attackGate_eq, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2

/-- On a board with unique object IDs, candidates admitted by the
attack gate also pass the ordinary loop's proposal check. -/
theorem gate_attack_proposal (D : DRules) (s : FC) (attacks : ADecl)
    (unique : Valid₂ s.cc.c.ps.s.g) (accepted : gate D s (.attack attacks) = true) :
    attackProposalOK s.cc.c.ps.s.g.pls.length s attacks = true := by
  let g := s.cc.c.ps.s.g
  have possible := (gate_atk accepted).1
  have sub := opts_attacker_sublist _ _ _ ((mem_atkCands D s attacks).mp possible).1
  have eligibleUnique : (Gm.eligible g s.pos.active).Nodup := by
    unfold Gm.eligible
    exact (List.filter_sublist.map (fun o : GO => o.p.id)).nodup unique
  have fresh : s.cc.attacksDeclared = false := by
    by_cases declared : s.cc.attacksDeclared = true
    · rw [repeat_attack_refused D s attacks declared] at accepted
      contradiction
    · exact Bool.eq_false_iff.mpr declared
  have noDuplicates := sub.nodup (List.filter_sublist.nodup eligibleUnique)
  simp only [attackProposalOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true']
  refine ⟨⟨fresh, noDuplicates⟩, ?_⟩
  intro entry present
  have member := sub.subset (List.mem_map_of_mem (f := Prod.fst) present)
  have ⟨eligible, absent⟩ := List.mem_filter.mp member
  exact ⟨⟨List.contains_iff_mem.mpr eligible, by simpa using absent⟩,
    atkCands_target_checks D s attacks entry possible present⟩

/-- An accepted declaration satisfies the whole-group restriction
and the restriction for the specified defender. -/
theorem gate_checks_defender_restriction (D : DRules) (s : FC) (defender : Nat)
    (restrict : FC → ADecl → Bool) (requirements : FC → List (ADecl → Bool)) (attacks : ADecl)
    (accepted : gate (withDefenderAttackRules D defender restrict requirements) s (.attack attacks) = true) :
    D.aRestr s attacks = true ∧ restrict s (attacksFacing s defender attacks) = true := by
  have legal := Req.ok_legal _ _ _ _ (gate_atk accepted).2
  simpa [withDefenderAttackRules, Bool.and_eq_true] using legal

/-- The gate compares whole legal declarations by the sum of their
whole-group and defender-specific requirements. -/
theorem gate_maximizes_combined_attack_requirements (D : DRules) (s : FC) (defender : Nat)
    (restrict : FC → ADecl → Bool) (requirements : FC → List (ADecl → Bool))
    (attacks alternative : ADecl)
    (accepted : gate (withDefenderAttackRules D defender restrict requirements) s (.attack attacks) = true)
    (possible : alternative ∈ atkCands D s) (wholeLegal : D.aRestr s alternative = true)
    (defenderLegal : restrict s (attacksFacing s defender alternative) = true) :
    Req.count (attackRequirements D s) alternative +
        Req.count (requirements s) (attacksFacing s defender alternative) ≤
      Req.count (attackRequirements D s) attacks +
        Req.count (requirements s) (attacksFacing s defender attacks) := by
  let combined := withDefenderAttackRules D defender restrict requirements
  have maximal := (gate_atk accepted).2
  change Req.maxOK (combined.aRestr s) (attackRequirements combined s) (atkCands D s) attacks = true at maximal
  simp only [Req.maxOK, Bool.and_eq_true, List.all_eq_true] at maximal
  have comparison := maximal.2 alternative possible
  have legal : combined.aRestr s alternative = true := by
    simp [combined, withDefenderAttackRules, wholeLegal, defenderLegal]
  simp only [legal, Bool.not_true, Bool.false_or, decide_eq_true_eq] at comparison
  simp only [attackRequirements, Req.count, List.filter_append, List.length_append] at comparison ⊢
  simp only [combined, withDefenderAttackRules, List.filter_append, List.length_append,
    List.filter_map, List.length_map, Function.comp_def] at comparison ⊢
  omega

/-- an accepted block is one of the possible ones (509.1a pairs) and obeys 509.1b/c -/
theorem gate_blk {D : DRules} {s : FC} {B : BDecl} (h : gate D s (.block B) = true) :
    B ∈ blkCands s ∧ Req.maxOK (D.bRestr s) (D.bReqs s) (blkCands s) B = true := by
  simp only [gate, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2

/-- An accepted combined block passes both the existing restrictions
and the restriction checked only on the named player's blocks. -/
theorem gate_checks_defender_block_restriction (D : DRules) (s : FC) (defender : Nat)
    (restrict : FC → BDecl → Bool) (requirements : FC → List (BDecl → Bool)) (blocks : BDecl)
    (accepted : gate (withDefenderBlockRules D defender restrict requirements) s (.block blocks) = true) :
    D.bRestr s blocks = true ∧ restrict s (blocksForDefender s defender blocks) = true := by
  have legal := Req.ok_legal _ _ _ _ (gate_blk accepted).2
  simpa [withDefenderBlockRules, Bool.and_eq_true] using legal

/-- A legal replacement that keeps the other requirements satisfied
cannot improve this defender's requirement count after an accepted block. -/
theorem gate_maximizes_defender_block_requirements (D : DRules) (s : FC) (defender : Nat)
    (restrict : FC → BDecl → Bool) (requirements : FC → List (BDecl → Bool))
    (blocks alternative : BDecl)
    (accepted : gate (withDefenderBlockRules D defender restrict requirements) s (.block blocks) = true)
    (possible : alternative ∈ blkCands s) (wholeLegal : D.bRestr s alternative = true)
    (defenderLegal : restrict s (blocksForDefender s defender alternative) = true)
    (otherRequirements : Req.count (D.bReqs s) blocks ≤ Req.count (D.bReqs s) alternative) :
    Req.count (requirements s) (blocksForDefender s defender alternative) ≤
      Req.count (requirements s) (blocksForDefender s defender blocks) := by
  let combined := withDefenderBlockRules D defender restrict requirements
  have maximal := (gate_blk accepted).2
  change Req.maxOK (combined.bRestr s) (combined.bReqs s) (blkCands s) blocks = true at maximal
  simp only [Req.maxOK, Bool.and_eq_true, List.all_eq_true] at maximal
  have comparison := maximal.2 alternative possible
  have legal : combined.bRestr s alternative = true := by
    simp [combined, withDefenderBlockRules, wholeLegal, defenderLegal]
  simp only [legal, Bool.not_true, Bool.false_or, decide_eq_true_eq] at comparison
  simp only [combined, defender_block_requirement_count] at comparison
  omega

section run
variable (D : DRules) (R : Rules) (ctr cpy : (Nat × Nat) → Option Nat) (dest : Nat → Zone)
  (tgt : (Nat × Nat) → List Tgt) (legal : Game → Tgt → Bool) (X : RCtx) (a : Bool)

def dstep (s : FC) (i : FIn) : FC :=
  if gate D s i then lstep R ctr cpy dest tgt legal X a s i else s

/-- Apply ordered blocker submissions through the ordinary combined
declaration gate after validating the per-defender groups. -/
def dstepOrderedBlocks (s : FC) (groups : List (Nat × BDecl)) : FC :=
  match orderedBlocks R.table.n s groups with
  | none => s
  | some blocks => dstep D R ctr cpy dest tgt legal X a s (.block blocks)

private def maxRequirementCount (reqs : List (BDecl → Bool)) (candidates : List BDecl) : Nat :=
  candidates.foldr (fun blocks best => max (Req.count reqs blocks) best) 0

private theorem maxRequirementCount_le (reqs : List (BDecl → Bool)) (candidates : List BDecl)
    (bound : Nat) :
    maxRequirementCount reqs candidates ≤ bound ↔
      ∀ blocks ∈ candidates, Req.count reqs blocks ≤ bound := by
  induction candidates with
  | nil => simp [maxRequirementCount]
  | cons blocks rest ih =>
    simp only [maxRequirementCount, List.foldr_cons, Nat.max_le, List.forall_mem_cons] at ih ⊢
    rw [ih]

/-- A partial submission must match a legal declaration that meets the
maximum number of requirements among all legal declarations. -/
def hasBlockCompletion (s : FC) (groups : List (Nat × BDecl)) : Bool :=
  if s.cc.blocksDeclared then false else
    let candidates := (blkCands s).filter (D.bRestr s)
    let reqs := D.bReqs s
    let best := maxRequirementCount reqs candidates
    candidates.any fun combined =>
      best ≤ Req.count reqs combined &&
        groups.all (fun group => (blocksForDefender s group.1 combined).isPerm group.2)

theorem hasBlockCompletion_iff (s : FC) (groups : List (Nat × BDecl)) :
    hasBlockCompletion D s groups = true ↔
      ∃ combined ∈ blkCands s,
        blockProposalOK s.cc combined = true ∧ gate D s (.block combined) = true ∧
          ∀ group ∈ groups, (blocksForDefender s group.1 combined).Perm group.2 := by
  by_cases declared : s.cc.blocksDeclared = true
  · simp [hasBlockCompletion, gate, declared]
  have fresh : s.cc.blocksDeclared = false := Bool.eq_false_iff.mpr declared
  simp only [hasBlockCompletion, fresh, Bool.false_eq_true, ite_false, List.any_eq_true,
    List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.isPerm_iff]
  constructor
  · rintro ⟨blocks, ⟨possible, legal⟩, best, matching⟩
    refine ⟨blocks, possible, blkCands_proposal s blocks fresh possible, ?_, matching⟩
    simp only [gate, fresh, Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
      Req.maxOK, List.all_eq_true]
    refine ⟨possible, legal, ?_⟩
    intro other member
    by_cases allowed : D.bRestr s other = true
    · have score := (maxRequirementCount_le _ _ _).mp best other (List.mem_filter.mpr ⟨member, allowed⟩)
      simp [allowed, score]
    · simp [Bool.eq_false_iff.mpr allowed]
  · rintro ⟨blocks, possible, _, accepted, matching⟩
    have checks := (gate_blk accepted).2
    simp only [Req.maxOK, Bool.and_eq_true, List.all_eq_true] at checks
    refine ⟨blocks, ⟨possible, checks.1⟩, (maxRequirementCount_le _ _ _).mpr ?_, matching⟩
    intro other member
    obtain ⟨candidate, legal⟩ := List.mem_filter.mp member
    simpa [legal] using checks.2 other candidate

theorem hasBlockCompletion_witness (s : FC) (groups : List (Nat × BDecl))
    (viable : hasBlockCompletion D s groups = true) :
    ∃ combined ∈ blkCands s,
      blockProposalOK s.cc combined = true ∧ gate D s (.block combined) = true ∧
        ∀ group ∈ groups, (blocksForDefender s group.1 combined).Perm group.2 :=
  (hasBlockCompletion_iff D s groups).mp viable

/-- Validate announcement order, then send one simultaneous damage
assignment to the existing combat loop. -/
def dstepOrderedDamage (s : FC) (groups : List (Nat × DamageDecl)) : FC :=
  match orderedDamage R.table.n s groups with
  | none => s
  | some assignments => lstep R ctr cpy dest tgt legal X a s (.fight assignments)

/-- Collect one player's announcement without applying damage before
every player with an assignment has submitted. -/
private def submitDamageGroupUsing (ready : FC → Bool) (n : Nat) (applyInput : FC → FIn → FC) (s : FC) (submitted : List (Nat × DamageDecl)) (player : Nat)
    (assignments : DamageDecl) : Option (Sum (List (Nat × DamageDecl)) FC) :=
  let order := damageDeclarationOrder n s
  let dealers := controlledDamageDealers s.cc player
  if ready s &&
      submitted.map (·.1) == order.take submitted.length &&
      order[submitted.length]? == some player &&
      assignments.all (fun row => dealers.contains row.1 && planeswalkerAssignmentOK s.cc row &&
        combatDamageTargetOK s.cc (normalizeWalkerSpill s.cc row)) &&
      playerDamageTotalsOK s.cc player assignments then
    let groups := submitted ++ [(player, assignments)]
    if groups.length < order.length then some (.inl groups)
    else do
      let combined ← orderedDamageUsing ready n s groups
      some (.inr (applyInput s (.fight combined)))
  else none

def submitDamageGroup (s : FC) (submitted : List (Nat × DamageDecl)) (player : Nat)
    (assignments : DamageDecl) : Option (Sum (List (Nat × DamageDecl)) FC) :=
  submitDamageGroupUsing readyForDamageAnnouncements R.table.n (lstep R ctr cpy dest tgt legal X a) s submitted player assignments

theorem submitDamageGroup_refuses_wrong_player (s : FC) (submitted : List (Nat × DamageDecl))
    (player : Nat) (assignments : DamageDecl)
    (wrong : (damageDeclarationOrder R.table.n s)[submitted.length]? ≠ some player) :
    submitDamageGroup R ctr cpy dest tgt legal X a s submitted player assignments = none := by
  simp [submitDamageGroup, submitDamageGroupUsing, wrong]

theorem submitDamageGroup_checks_player_totals (s : FC) (submitted : List (Nat × DamageDecl))
    (player : Nat) (assignments : DamageDecl) (result : Sum (List (Nat × DamageDecl)) FC)
    (accepted : submitDamageGroup R ctr cpy dest tgt legal X a s submitted player assignments = some result) :
    playerDamageTotalsOK s.cc player assignments = true := by
  unfold submitDamageGroup submitDamageGroupUsing at accepted
  dsimp only at accepted
  split at accepted
  · rename_i checks
    exact (Bool.and_eq_true_iff.mp checks).2
  · contradiction

/-- A successful submission has passed the per-row target checks.
Checks that depend on the combined assignment run after all submissions. -/
theorem submitDamageGroup_checks_player_targets (s : FC) (submitted : List (Nat × DamageDecl))
    (player : Nat) (assignments : DamageDecl) (result : Sum (List (Nat × DamageDecl)) FC)
    (accepted : submitDamageGroup R ctr cpy dest tgt legal X a s submitted player assignments = some result)
    (row : Nat × Tgt × Nat) (present : row ∈ assignments) :
    planeswalkerAssignmentOK s.cc row = true ∧
      combatDamageTargetOK s.cc (normalizeWalkerSpill s.cc row) = true := by
  unfold submitDamageGroup submitDamageGroupUsing at accepted
  dsimp only at accepted
  split at accepted
  · rename_i checks
    simp only [Bool.and_eq_true, List.all_eq_true] at checks
    have allowed := checks.1.2 row present
    exact ⟨allowed.1.2, allowed.2⟩
  · contradiction

/-- A completed damage submission enters the ordinary loop as one
validated combined assignment. -/
private theorem submitDamageGroupUsing_commit (ready : FC → Bool) (n : Nat) (applyInput : FC → FIn → FC) (s : FC) (submitted : List (Nat × DamageDecl))
    (player : Nat) (assignments : DamageDecl) (result : FC)
    (completed : submitDamageGroupUsing ready n applyInput s submitted player assignments = some (.inr result)) :
    ∃ combined, orderedDamageUsing ready n s (submitted ++ [(player, assignments)]) = some combined ∧
      result = applyInput s (.fight combined) := by
  unfold submitDamageGroupUsing at completed
  dsimp only at completed
  split at completed
  · split at completed
    · cases completed
    · cases checked : orderedDamageUsing ready n s (submitted ++ [(player, assignments)]) with
      | none => simp [checked] at completed
      | some combined =>
        simp [checked] at completed
        exact ⟨combined, rfl, completed.symm⟩
  · cases completed

theorem submitDamageGroup_commit (s : FC) (submitted : List (Nat × DamageDecl))
    (player : Nat) (assignments : DamageDecl) (result : FC)
    (completed : submitDamageGroup R ctr cpy dest tgt legal X a s submitted player assignments = some (.inr result)) :
    ∃ combined, orderedDamage R.table.n s (submitted ++ [(player, assignments)]) = some combined ∧
      result = lstep R ctr cpy dest tgt legal X a s (.fight combined) :=
  submitDamageGroupUsing_commit readyForDamageAnnouncements R.table.n (lstep R ctr cpy dest tgt legal X a)
    s submitted player assignments result completed

/-- Accept one defender's blocks. A partial result holds the submitted
groups without advancing the game. The last submission commits only a
complete declaration accepted by both gates. -/
private def submitBlockGroupUsing (n : Nat) (applyInput : FC → FIn → FC) (s : FC) (submitted : List (Nat × BDecl)) (defender : Nat) (blocks : BDecl) :
    Option (Sum (List (Nat × BDecl)) FC) :=
  let order := blockerDeclarationOrder n s
  if combatAnnouncementReady s && s.pos.step == .blockers && !s.cc.c.ps.stepDone && !s.cc.blocksDeclared &&
      submitted.map (·.1) == order.take submitted.length &&
      order[submitted.length]? == some defender &&
      blocksForDefender s defender blocks == blocks &&
      decide blocks.Nodup && blocks.all (blkPairs s).contains then
    let groups := submitted ++ [(defender, blocks)]
    if groups.length < order.length then
      if hasBlockCompletion D s groups then some (.inl groups) else none
    else do
      let combined ← orderedBlocks n s groups
      if blockProposalOK s.cc combined && gate D s (.block combined) then
        some (.inr (applyInput s (.block combined)))
      else none
  else none

def submitBlockGroup (s : FC) (submitted : List (Nat × BDecl)) (defender : Nat) (blocks : BDecl) :
    Option (Sum (List (Nat × BDecl)) FC) :=
  submitBlockGroupUsing D R.table.n (dstep D R ctr cpy dest tgt legal X a) s submitted defender blocks

theorem submitBlockGroup_refuses_wrong_defender (s : FC) (submitted : List (Nat × BDecl))
    (defender : Nat) (blocks : BDecl)
    (wrong : (blockerDeclarationOrder R.table.n s)[submitted.length]? ≠ some defender) :
    submitBlockGroup D R ctr cpy dest tgt legal X a s submitted defender blocks = none := by
  simp [submitBlockGroup, submitBlockGroupUsing, wrong]

/-- A completed blocker submission enters the ordinary declaration
gate as one legal combined block declaration. -/
private theorem submitBlockGroupUsing_commit (n : Nat) (applyInput : FC → FIn → FC) (s : FC) (submitted : List (Nat × BDecl))
    (defender : Nat) (blocks : BDecl) (result : FC)
    (completed : submitBlockGroupUsing D n applyInput s submitted defender blocks = some (.inr result)) :
    ∃ combined, orderedBlocks n s (submitted ++ [(defender, blocks)]) = some combined ∧
      gate D s (.block combined) = true ∧
      result = applyInput s (.block combined) := by
  unfold submitBlockGroupUsing at completed
  dsimp only at completed
  split at completed
  · split at completed
    · split at completed <;> cases completed
    · cases checked : orderedBlocks n s (submitted ++ [(defender, blocks)]) with
      | none => simp [checked] at completed
      | some combined =>
        simp only [checked] at completed
        change (if blockProposalOK s.cc combined && gate D s (.block combined) then
          some (Sum.inr (α := List (Nat × BDecl)) (applyInput s (.block combined)))
          else none) = some (Sum.inr (α := List (Nat × BDecl)) result) at completed
        split at completed
        · rename_i legalBlocks
          have accepted := (Bool.and_eq_true_iff.mp legalBlocks).2
          cases completed
          exact ⟨combined, rfl, accepted, rfl⟩
        · cases completed
  · cases completed

theorem submitBlockGroup_commit (s : FC) (submitted : List (Nat × BDecl))
    (defender : Nat) (blocks : BDecl) (result : FC)
    (completed : submitBlockGroup D R ctr cpy dest tgt legal X a s submitted defender blocks = some (.inr result)) :
    ∃ combined, orderedBlocks R.table.n s (submitted ++ [(defender, blocks)]) = some combined ∧
      gate D s (.block combined) = true ∧
      result = lstep R ctr cpy dest tgt legal X a s (.block combined) := by
  obtain ⟨combined, ordered, accepted, applied⟩ := submitBlockGroupUsing_commit D R.table.n (dstep D R ctr cpy dest tgt legal X a)
    s submitted defender blocks result completed
  exact ⟨combined, ordered, accepted, by simpa [dstep, accepted] using applied⟩

/-- Initial combat announcements are turn-based actions. The next
strike step can still follow the priority window after first strike. -/
def initialCombatAnnouncementPending (s : FC) : Bool :=
  combatAnnouncementReady s && !s.cc.c.ps.stepDone &&
    ((s.pos.step == .attackers && !s.cc.attacksDeclared) ||
      (s.pos.step == .blockers && !s.cc.blocksDeclared) ||
      (s.pos.step == .damage && s.cc.stage == 0 && s.cc.c.ps.s.stack.isEmpty))

/-- Keep an in-progress combat announcement in the runner state.
Priority inputs wait during a declaration. A concession clears any
pending groups so the remaining players can declare from the new state. -/
private def declarationStepUsing (damageReady : FC → Bool) (n : Nat) (applyInput : FC → FIn → FC) (state : DeclarationState) (input : DeclarationInput) : DeclarationState :=
  let blockers := fun groups defender blocks =>
    match submitBlockGroupUsing D n applyInput state.game groups defender blocks with
    | some (.inl pending) => { state with pending := .blockers pending }
    | some (.inr game) => { game }
    | none => state
  let damage := fun groups player assignments =>
    match submitDamageGroupUsing damageReady n applyInput state.game groups player assignments with
    | some (.inl pending) => { state with pending := .damage pending }
    | some (.inr game) => { game }
    | none => state
  match state.pending, input with
  | _, .game (.concede player) => { game := applyInput state.game (.concede player) }
  | .none, .blockers defender blocks => blockers [] defender blocks
  | .blockers groups, .blockers defender blocks => blockers groups defender blocks
  | .none, .damage player assignments => damage [] player assignments
  | .damage groups, .damage player assignments => damage groups player assignments
  | .none, .game (.attack attacks) => { game := applyInput state.game (.attack attacks) }
  | .none, .game (.block blocks) =>
    if teamTurns state.game.cc.c.ps.s.g then
      { game := applyInput state.game (.block blocks) }
    else if blocks.isEmpty then
      match orderedBlocks n state.game [] with
      | none => state
      | some combined => { game := applyInput state.game (.block combined) }
    else state
  | .none, .game (.fight []) =>
    match orderedDamageUsing damageReady n state.game [] with
    | none => state
    | some assignments => { game := applyInput state.game (.fight assignments) }
  | .none, .game (.fight _) => state
  | .none, .game input =>
    if initialCombatAnnouncementPending state.game then state
    else { game := applyInput state.game input }
  | _, _ => state

def declarationStep (state : DeclarationState) (input : DeclarationInput) : DeclarationState :=
  declarationStepUsing D readyForDamageAnnouncements R.table.n (dstep D R ctr cpy dest tgt legal X a) state input

def declarationRun (inputs : List DeclarationInput) (state : DeclarationState) : DeclarationState :=
  inputs.foldl (declarationStep D R ctr cpy dest tgt legal X a) state

/-- A defending team submits one combined block through the declaration gate. -/
theorem team_block_uses_combined_gate (game : FC) (blocks : BDecl)
    (shared : teamTurns game.cc.c.ps.s.g = true) :
    declarationStep D R ctr cpy dest tgt legal X a ⟨game, .none⟩ (.game (.block blocks)) =
      ⟨dstep D R ctr cpy dest tgt legal X a game (.block blocks), .none⟩ := by
  simp [declarationStep, declarationStepUsing, shared]

theorem pass_cannot_skip_initial_combat_announcement (game : FC)
    (required : initialCombatAnnouncementPending game = true) :
    declarationStep D R ctr cpy dest tgt legal X a ⟨game, .none⟩ (.game (.m .pass)) =
      ⟨game, .none⟩ := by
  simp [declarationStep, declarationStepUsing, required]

/-- Run ordered announcements with the canonical layer readers and
the phase-ending resolution path. -/
def canonicalDeclarationRun (inputs : List DeclarationInput) (base : Nat → Int × Int)
    (ptab : Nat → List UNowPT.PAb) (tf : Nat → Option Nat) (state : DeclarationState) : DeclarationState :=
  let applyInput := fun game input =>
    if gate D game input then EndPhaseResolution.step R ctr cpy dest tgt legal X a game input else game
  inputs.foldl (declarationStepUsing D (canonicalDamageReady R) R.table.n applyInput) { state with game := Canon.fcC base ptab tf state.game }

/-- The announcement state preserves any game property preserved by the
ordinary loop, including on partial, rejected, and completed inputs. -/
private theorem declarationStepUsing_preserves (damageReady : FC → Bool) (n : Nat) (applyInput : FC → FIn → FC) (P : FC → Prop)
    (ordinary : ∀ game input, P game → P (applyInput game input))
    (state : DeclarationState) (input : DeclarationInput) (valid : P state.game) :
    P (declarationStepUsing D damageReady n applyInput state input).game := by
  rcases state with ⟨game, pending⟩
  change P game at valid
  have emptyBlocks : P ((match orderedBlocks n game [] with
    | none => { game }
    | some blocks => { game := applyInput game (.block blocks) } : DeclarationState).game) := by
    split
    · exact valid
    · exact ordinary game _ valid
  have emptyDamage : P ((match orderedDamageUsing damageReady n game [] with
    | none => { game }
    | some assignments => { game := applyInput game (.fight assignments) } : DeclarationState).game) := by
    split
    · exact valid
    · dsimp only
      exact ordinary game _ valid
  have blockGroup (previous : PendingAnnouncements) (groups : List (Nat × BDecl)) (defender : Nat) (blocks : BDecl) :
      P ((match submitBlockGroupUsing D n applyInput game groups defender blocks with
        | some (.inl next) => { game, pending := .blockers next }
        | some (.inr next) => { game := next }
        | none => { game, pending := previous } : DeclarationState).game) := by
    cases result : submitBlockGroupUsing D n applyInput game groups defender blocks with
    | none => exact valid
    | some value =>
      cases value with
      | inl pending => exact valid
      | inr next =>
        obtain ⟨combined, _, _, rfl⟩ := submitBlockGroupUsing_commit D n applyInput
          game groups defender blocks next result
        exact ordinary game (.block combined) valid
  have damageGroup (previous : PendingAnnouncements) (groups : List (Nat × DamageDecl)) (player : Nat) (assignments : DamageDecl) :
      P ((match submitDamageGroupUsing damageReady n applyInput game groups player assignments with
        | some (.inl next) => { game, pending := .damage next }
        | some (.inr next) => { game := next }
        | none => { game, pending := previous } : DeclarationState).game) := by
    cases result : submitDamageGroupUsing damageReady n applyInput game groups player assignments with
    | none => exact valid
    | some value =>
      cases value with
      | inl pending => exact valid
      | inr next =>
        obtain ⟨combined, _, rfl⟩ := submitDamageGroupUsing_commit damageReady n applyInput
          game groups player assignments next result
        exact ordinary game (.fight combined) valid
  cases input with
  | blockers defender blocks =>
    cases pending with
    | none => exact blockGroup .none [] defender blocks
    | blockers groups => exact blockGroup (.blockers groups) groups defender blocks
    | damage _ => exact valid
  | damage player assignments =>
    cases pending with
    | none => exact damageGroup .none [] player assignments
    | blockers _ => exact valid
    | damage groups => exact damageGroup (.damage groups) groups player assignments
  | game i =>
    cases i with
    | attack attacks => cases pending <;> first | exact valid | exact ordinary game (.attack attacks) valid
    | block blocks =>
      cases pending <;> try exact valid
      simp only [declarationStepUsing]
      split
      · exact ordinary game (.block blocks) valid
      · split
        · exact emptyBlocks
        · exact valid
    | fight assignments => cases pending <;> cases assignments <;> first | exact valid | exact emptyDamage
    | concede player => cases pending <;> exact ordinary game (.concede player) valid
    | _ =>
      cases pending <;> try exact valid
      all_goals simp only [declarationStepUsing]
      all_goals split <;> dsimp only <;> first | exact valid | exact ordinary game _ valid

private theorem declarationRunUsing_preserves (damageReady : FC → Bool) (n : Nat) (applyInput : FC → FIn → FC) (P : FC → Prop)
    (ordinary : ∀ game input, P game → P (applyInput game input))
    (inputs : List DeclarationInput) (state : DeclarationState) (valid : P state.game) :
    P (inputs.foldl (declarationStepUsing D damageReady n applyInput) state).game := by
  induction inputs generalizing state with
  | nil => exact valid
  | cons input rest ih =>
    exact ih _ (declarationStepUsing_preserves D damageReady n applyInput P ordinary state input valid)

theorem declarationStep_preserves (P : FC → Prop)
    (ordinary : ∀ game input, P game → P (lstep R ctr cpy dest tgt legal X a game input))
    (state : DeclarationState) (input : DeclarationInput) (valid : P state.game) :
    P (declarationStep D R ctr cpy dest tgt legal X a state input).game := by
  apply declarationStepUsing_preserves D readyForDamageAnnouncements R.table.n (dstep D R ctr cpy dest tgt legal X a) P _ state input valid
  intro game input h
  unfold dstep
  split
  · exact ordinary game input h
  · exact h

theorem declarationRun_preserves (P : FC → Prop)
    (ordinary : ∀ game input, P game → P (lstep R ctr cpy dest tgt legal X a game input))
    (inputs : List DeclarationInput) (state : DeclarationState) (valid : P state.game) :
    P (declarationRun D R ctr cpy dest tgt legal X a inputs state).game := by
  apply declarationRunUsing_preserves D readyForDamageAnnouncements R.table.n (dstep D R ctr cpy dest tgt legal X a) P _ inputs state valid
  intro game input h
  unfold dstep
  split
  · exact ordinary game input h
  · exact h

/-- Canonical phase resolution preserves the whole-game invariant while
ordered combat announcements are collected and committed. -/
theorem canonicalDeclarationRun_ok (hR : RulesOK R.table.n R) (hX : RCtxOK R.table.n X)
    (inputs : List DeclarationInput) (base ptab tf) (state : DeclarationState)
    (fresh : Fresh R.table.n state.game) :
    GameOK R.table.n
      (canonicalDeclarationRun D R ctr cpy dest tgt legal X a inputs base ptab tf state).game := by
  unfold canonicalDeclarationRun
  apply declarationRunUsing_preserves
  · intro game input valid
    split
    · exact EndPhaseResolution.run_ok R ctr cpy dest tgt legal X a [input] game hR hX valid
    · exact valid
  · exact fresh_ok _ _ (Canon.fresh_C _ base ptab tf _ fresh)

theorem canonicalDeclarationRun_pt (inputs : List DeclarationInput) (base ptab tf)
    (state : DeclarationState) :
    (canonicalDeclarationRun D R ctr cpy dest tgt legal X a inputs base ptab tf state).game.cc.c.ps.s.pt =
      UNowPT.ptA base ptab := by
  unfold canonicalDeclarationRun
  apply declarationRunUsing_preserves (P := fun game => game.cc.c.ps.s.pt = UNowPT.ptA base ptab)
  · intro game input pt
    split
    · exact (EndPhaseResolution.step_pt R ctr cpy dest tgt legal X a game input).trans pt
    · exact pt
  · rfl

theorem declarationRun_ok (hR : RulesOK R.table.n R) (hX : RCtxOK R.table.n X)
    (inputs : List DeclarationInput) (state : DeclarationState) (valid : GameOK R.table.n state.game) :
    GameOK R.table.n (declarationRun D R ctr cpy dest tgt legal X a inputs state).game :=
  declarationRun_preserves D R ctr cpy dest tgt legal X a (GameOK R.table.n)
    (fun game input h => lrun_ok R hR X hX ctr cpy dest tgt legal a [input] game h) inputs state valid

theorem pass_keeps_pending_blockers (game : FC) (groups : List (Nat × BDecl)) :
    declarationStep D R ctr cpy dest tgt legal X a ⟨game, .blockers groups⟩ (.game (.m .pass)) =
      ⟨game, .blockers groups⟩ := rfl

theorem pass_keeps_pending_damage (game : FC) (groups : List (Nat × DamageDecl)) :
    declarationStep D R ctr cpy dest tgt legal X a ⟨game, .damage groups⟩ (.game (.m .pass)) =
      ⟨game, .damage groups⟩ := rfl

theorem concession_clears_pending_announcements (state : DeclarationState) (player : Nat) :
    (declarationStep D R ctr cpy dest tgt legal X a state (.game (.concede player))).pending = .none := by
  cases state
  rename_i game pending
  cases pending <;> rfl

def drun (is : List FIn) (s : FC) : FC := is.foldl (dstep D R ctr cpy dest tgt legal X a) s

/-- the inputs the gate lets through, in order -/
def accepted : List FIn → FC → List FIn
  | [], _ => []
  | i :: is, s =>
    if gate D s i then i :: accepted is (lstep R ctr cpy dest tgt legal X a s i)
    else accepted is s

/-- THEOREM: a gated run is an ordinary run of the accepted inputs -/
theorem drun_lrun : ∀ (is : List FIn) (s : FC),
    drun D R ctr cpy dest tgt legal X a is s =
      lrun R ctr cpy dest tgt legal X a (accepted D R ctr cpy dest tgt legal X a is s) s
  | [], _ => rfl
  | i :: is, s => by
    simp only [drun, List.foldl_cons, accepted, dstep]
    split
    · simp only [lrun, List.foldl_cons]; exact drun_lrun is _
    · exact drun_lrun is s
end run

/-- THEOREM: under the gate, every whole-game invariant holds after any input sequence -/
theorem gated_game_ok (D : DRules) (R : Rules) (hR : RulesOK R.table.n R) (X : RCtx)
    (hX : RCtxOK R.table.n X) (ctr cpy dest tgt legal a) (s : FC) (hs : Fresh R.table.n s)
    (is : List FIn) : GameOK R.table.n (drun D R ctr cpy dest tgt legal X a is s) := by
  rw [drun_lrun]; exact no_invalid_game_state_ever R hR X hX ctr cpy dest tgt legal a s hs _

/-- THEOREM (101.2, 508.1d/509.1c "without violating restrictions"): accepted = legal -/
theorem accepted_legal (D : DRules) (s : FC) (as : ADecl) (B : BDecl) :
    (gate D s (.attack as) = true → D.aRestr s as = true) ∧
    (gate D s (.block B) = true → D.bRestr s B = true) :=
  ⟨fun h => Req.ok_legal _ _ _ _ (gate_atk h).2, fun h => Req.ok_legal _ _ _ _ (gate_blk h).2⟩

/-- THEOREM (508.1d): if some legal attack obeys every requirement, the accepted one does -/
theorem accepted_max (D : DRules) (s : FC) (as c : ADecl) (h : gate D s (.attack as) = true)
    (hc : c ∈ atkCands D s) (hl : D.aRestr s c = true)
    (hall : Req.count (attackRequirements D s) c = (attackRequirements D s).length) :
    Req.count (attackRequirements D s) as = (attackRequirements D s).length :=
  Req.all_if_possible _ _ _ _ _ (gate_atk h).2 hc hl hall

/-- "creature c can't attack" (a restriction) -/
def cantAttack (c : Nat) (as : ADecl) : Bool := !as.any (·.1 == c)

/-- THEOREM (101.2 consistency pair): a creature that can't attack never attacks, even when
it must attack if able, whatever the other restrictions and requirements are -/
theorem cant_beats_must (D : DRules) (s : FC) (c : Nat) (as : ADecl)
    (hr : ∀ d, D.aRestr s d = true → cantAttack c d = true)
    (h : gate D s (.attack as) = true) : ∀ x ∈ as, x.1 ≠ c := by
  have hl := (accepted_legal D s as []).1 h
  have := hr as hl
  simp only [cantAttack, Bool.not_eq_true', List.any_eq_false] at this
  intro x hx hxc; exact absurd (by simp [hxc]) (this x hx)

/-- the legal candidate obeying the most requirements exists -/
theorem exists_best {Dt : Type} (lg : Dt → Bool) (reqs : List (Dt → Bool)) : ∀ l : List Dt,
    (∃ x ∈ l, lg x = true) →
    ∃ d ∈ l, lg d = true ∧ ∀ c ∈ l, lg c = true → Req.count reqs c ≤ Req.count reqs d
  | [], ⟨_, hx, _⟩ => absurd hx (List.not_mem_nil)
  | x :: xs, hex => by
    by_cases hxs : ∃ y ∈ xs, lg y = true
    · obtain ⟨d, hd, hld, hmax⟩ := exists_best lg reqs xs hxs
      by_cases hb : lg x = true ∧ Req.count reqs d < Req.count reqs x
      · refine ⟨x, List.mem_cons_self .., hb.1, fun c hc hlc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Nat.le_refl _
        · have := hmax c hc hlc; omega
      · refine ⟨d, List.mem_cons_of_mem _ hd, hld, fun c hc hlc => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · by_cases hx : lg c = true
          · have : ¬ Req.count reqs d < Req.count reqs c := fun h => hb ⟨hx, h⟩
            omega
          · exact absurd hlc hx
        · exact hmax c hc hlc
    · have hx : lg x = true := by
        obtain ⟨y, hy, hly⟩ := hex
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hly
        · exact absurd ⟨y, hy, hly⟩ hxs
      refine ⟨x, List.mem_cons_self .., hx, fun c hc hlc => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Nat.le_refl _
      · exact absurd ⟨c, hc, hlc⟩ hxs

theorem exists_maxOK {Dt : Type} (lg : Dt → Bool) (reqs : List (Dt → Bool)) (l : List Dt)
    (hex : ∃ x ∈ l, lg x = true) : ∃ d ∈ l, Req.maxOK lg reqs l d = true := by
  obtain ⟨d, hd, hld, hmax⟩ := exists_best lg reqs l hex
  refine ⟨d, hd, ?_⟩
  simp only [Req.maxOK, hld, Bool.true_and, List.all_eq_true]
  intro c hc
  by_cases hlc : lg c = true
  · simp [hlc, hmax c hc hlc]
  · simp [hlc]

/-- Before the relevant declaration, a legal empty candidate guarantees that some declaration passes. -/
theorem exists_ok (D : DRules) (s : FC) :
    (s.cc.attacksDeclared = false → D.aRestr s [] = true → ∃ as ∈ atkCands D s, gate D s (.attack as) = true) ∧
    (s.cc.blocksDeclared = false → D.bRestr s [] = true → ∃ B ∈ blkCands s, gate D s (.block B) = true) :=
  ⟨fun hfirst h => by
     obtain ⟨d, hd, hm⟩ := exists_maxOK (D.aRestr s) (attackRequirements D s) (atkCands D s) ⟨[], (mem_atkCands D s []).mpr ⟨nil_opts _ _, by simp [attackRangesOK]⟩, h⟩
     exact ⟨d, hd, by simp [gate, hfirst, hd, hm]⟩,
   fun hfirst h => by
     obtain ⟨d, hd, hm⟩ := exists_maxOK (D.bRestr s) (D.bReqs s) (blkCands s) ⟨[], nil_blkCands s, h⟩
     exact ⟨d, hd, by simp [gate, hfirst, hd, hm]⟩⟩

end CR.DeclGate
