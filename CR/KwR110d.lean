import CR.GameValidStackP8
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
/-!
# R110: declaration events of the real combat moves (GameValidStack.declEvs, logged by CMove.apply)

For the block move `.block dp B` (before s0, after s1) and the attack move `.attackAt ap as`:
* 509.3a `blocker_event`: a creature blocking for the first time (in no old pair) gets blocksAny.
* 509.3b/509.3d `pair_event`: each new (blocker, attacker) pair gets its own blocks event, so
  "becomes blocked by a creature" fires once per blocker.
* 509.3g/508.3f `unblocked_event`: at the (first) blocker declaration each attacker with no blocker
  gets `unblocked`; the attack declaration logs no `unblocked` event (`attack_no_unblocked`).
* 508.3d `player_attacks_event`: declaring one or more new attackers logs `playerAttacks ap`.
* 508.3b `target_attacked_event`: each attacked target of a newly declared attacker gets targetAttacked.
* 508.3c `creature_target_event`: each newly declared attacker gets creatureAttacksTarget with its target.
* 508.3e `player_attacked_event`: an attacker attacking player p directly gives playerAttacksPlayer ap p.
-/
namespace CR.KwR110d
open CR CR.Gm CR.GameValid CR.GameValidStack

theorem blocker_event (dp : Nat) (B : List (Nat × Nat)) (s0 s1 : CC) (b a : Nat) (h : (b, a) ∈ s1.blk)
    (fresh : ∀ p ∈ s0.blk, p.1 ≠ b) : Event.blocksAny b ∈ declEvs (.block dp B) s0 s1 := by
  have hOld : (b, a) ∉ s0.blk := fun hp => fresh _ hp rfl
  have hNew : (b, a) ∈ s1.blk.eraseDups.filter (fun p => !s0.blk.contains p) := by simp [h, hOld]
  have hAny : s0.blk.any (fun p => p.1 == b) = false := by
    simp [List.any_eq_false]; intro x y hxy; exact fresh (x, y) hxy
  simp only [declEvs, blockEvs]
  apply List.mem_append_left
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_right
  exact List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨List.mem_eraseDups.mpr
    (List.mem_map.mpr ⟨(b, a), hNew, rfl⟩), by simp [hAny]⟩, rfl⟩

theorem pair_event (dp : Nat) (B : List (Nat × Nat)) (s0 s1 : CC) (b a : Nat) (h : (b, a) ∈ s1.blk)
    (hOld : (b, a) ∉ s0.blk) : Event.blocks b a ∈ declEvs (.block dp B) s0 s1 := by
  have hNew : (b, a) ∈ s1.blk.eraseDups.filter (fun p => !s0.blk.contains p) := by simp [h, hOld]
  simp only [declEvs, blockEvs]
  apply List.mem_append_left
  apply List.mem_append_left; apply List.mem_append_left; apply List.mem_append_left
  exact List.mem_map.mpr ⟨(b, a), hNew, rfl⟩

theorem unblocked_event (dp : Nat) (B : List (Nat × Nat)) (s0 s1 : CC) (a : Nat) (hf : s0.blocksDeclared = false)
    (ha : a ∈ s1.atk) (hn : ∀ p ∈ s1.blk, p.2 ≠ a) : Event.unblocked a ∈ declEvs (.block dp B) s0 s1 := by
  have hAny : s1.blk.any (fun p => p.2 == a) = false := by
    simp [List.any_eq_false]; intro x y hxy; exact hn (x, y) hxy
  simp only [declEvs, unblockedEvs, hf]
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨List.mem_eraseDups.mpr ha, by simp [hAny]⟩, rfl⟩

/-- 506.5: a lone declared blocker gets a trigger event even when it blocks several attackers. -/
theorem blocks_alone_event (dp : Nat) (B : List (Nat × Nat)) (s0 s1 : CC) (blocker : Nat)
    (alone : declaredBlockerAlone (blockEvs s0.blk s1.blk) = some blocker) :
    Event.ext blocksAloneTag [Int.ofNat blocker] ∈ declEvs (.block dp B) s0 s1 :=
  List.mem_append_right _ ((blocksAloneEvs_iff _ _).mpr alone)

theorem attack_no_unblocked (ap : Nat) (as : List (Nat × ATgt)) (s0 s1 : CC) (a : Nat) :
    Event.unblocked a ∉ declEvs (.attackAt ap as) s0 s1 := by
  have absent : Event.unblocked a ∉ attackExertEvs s0 s1 := by
    intro h
    obtain ⟨_, _, impossible⟩ := attackExertEvs_shape _ _ _ h
    cases impossible
  have noBattle (declared : List Nat) : Event.unblocked a ∉ battleDefenderEvents s1 declared := by
    intro found
    obtain ⟨id, _, event⟩ := List.mem_filterMap.mp found
    cases target : s1.dfd id with
    | pl player => simp [target] at event
    | pw walker => simp [target] at event
    | battle battle => cases defender : blkDef s1 id <;> simp [target, defender] at event
  have noPlayer (declared : List Nat) :
      Event.unblocked a ∉ declaredPlayerAttackEvs s0.c.ps.s.g ap declared s1.dfd := by
    unfold declaredPlayerAttackEvs
    split <;> simp [attackPlayerEvs]
  simp [declEvs, attackDeclarationEvs, attackedTargetEvs, creatureAttackEvsBy,
    absent, noBattle, noPlayer]

theorem player_attacks_event (ap : Nat) (as : List (Nat × ATgt)) (s0 s1 : CC) (a : Nat)
    (ha : a ∈ s1.atk) (hn : a ∉ s0.atk)
    (individualTurn : teamTurns s0.c.ps.s.g = false) :
    Event.playerAttacks ap ∈ declEvs (.attackAt ap as) s0 s1 := by
  have hne : (s1.atk.filter (!s0.atk.contains ·)).isEmpty = false := by
    cases e : (s1.atk.filter (!s0.atk.contains ·)) with
    | nil => have : a ∈ s1.atk.filter (!s0.atk.contains ·) := by simp [ha, hn]
             rw [e] at this; cases this
    | cons _ _ => rfl
  simp only [declEvs, attackDeclarationEvs, declaredAttackEvs, individualTurn,
    Bool.false_eq_true, ite_false, attackEvs, hne]
  simp

theorem target_attacked_event (ap : Nat) (as : List (Nat × ATgt)) (s0 s1 : CC) (a : Nat)
    (ha : a ∈ s1.atk) (hn : a ∉ s0.atk) : Event.targetAttacked (s1.dfd a) ∈ declEvs (.attackAt ap as) s0 s1 := by
  simp only [declEvs, attackDeclarationEvs, attackedTargetEvs]
  apply List.mem_append_right
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left; apply List.mem_append_right
  exact List.mem_map.mpr ⟨s1.dfd a, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨a, by simp [ha, hn], rfl⟩), rfl⟩

theorem creature_target_event (ap : Nat) (as : List (Nat × ATgt)) (s0 s1 : CC) (a : Nat)
    (ha : a ∈ s1.atk) (hn : a ∉ s0.atk) :
    Event.creatureAttacksTarget a (declaringController s0.c.ps.s.g ap a) (s1.dfd a) ∈
      declEvs (.attackAt ap as) s0 s1 := by
  simp only [declEvs, attackDeclarationEvs, creatureAttackEvsBy]
  apply List.mem_append_right
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨a, List.mem_eraseDups.mpr (by simp [ha, hn]), rfl⟩

private theorem declaration_includes_player_attack_events (ap : Nat) (as : List (Nat × ATgt))
    (before after : CC) (event : Event)
    (emitted : event ∈ declaredPlayerAttackEvs before.c.ps.s.g ap
      (after.atk.filter (!before.atk.contains ·)) after.dfd) :
    event ∈ declEvs (.attackAt ap as) before after := by
  simp only [declEvs, attackDeclarationEvs, List.mem_append]
  exact Or.inr (.inl (.inl (.inl (.inl (.inl (.inr emitted))))))

theorem player_attacked_event (ap : Nat) (as : List (Nat × ATgt)) (s0 s1 : CC) (a p : Nat)
    (ha : a ∈ s1.atk) (hn : a ∉ s0.atk) (hp : s1.dfd a = .pl p)
    (individualTurn : teamTurns s0.c.ps.s.g = false) :
    Event.playerAttacksPlayer ap p ∈ declEvs (.attackAt ap as) s0 s1 := by
  apply declaration_includes_player_attack_events
  simp only [declaredPlayerAttackEvs, individualTurn, Bool.false_eq_true, ite_false, attackPlayerEvs]
  exact List.mem_map.mpr ⟨p, List.mem_eraseDups.mpr (List.mem_filterMap.mpr
    ⟨a, by simp [ha, hn], by simp [hp, directPlayer]⟩), rfl⟩

theorem team_player_attacked_event (ap : Nat) (choices : List (Nat × ATgt)) (before after : CC)
    (attacker player defender : Nat) (creature : GO)
    (declared : attacker ∈ after.atk) (fresh : attacker ∉ before.atk)
    (aim : after.dfd attacker = .pl defender) (sharedTurn : teamTurns before.c.ps.s.g = true)
    (found : findBf before.c.ps.s.g attacker = some creature)
    (controller : ctlLive before.c.ps.s.g creature = player) :
    Event.playerAttacksPlayer player defender ∈ declEvs (.attackAt ap choices) before after := by
  apply declaration_includes_player_attack_events
  apply (team_player_attack_event_iff _ _ _ _ _ _ sharedTurn).mpr
  exact ⟨attacker, by simp [declared, fresh], aim, creature, found, controller⟩

end CR.KwR110d
