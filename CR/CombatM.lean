import CR.GameDamage
/-!
# R112: 510.1a/510.1c/702.19b/702.2c on the machine's combat damage step (a LEAF)

Restates the standalone `CR.Combat` rules on the loop's own check `GameDamage.asgOK` (used by
`GameDamage.deal`, the machine's combat damage action) and its per-attacker views `atkOf`/`blkList`.
-/
namespace CR.CombatM
open CR CR.Gm

theorem legal_of (g : Game) (fb : FB) (dp : Nat) (asg) (h : asgOK g fb dp asg = true) (a : Nat) (ha : a ∈ fb.fa.attackers) :
    CR.legal (atkOf g a) (blkList g fb a) (!(blockersFor fb a).isEmpty) (assignOf g fb asg a) = true := by
  simp only [asgOK, amountsOK, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.2 a ha

/-- THEOREM (510.1a): in an accepted assignment every attacker with something to hit assigns exactly its power -/
theorem assigns_power (g : Game) (fb : FB) (dp : Nat) (asg) (h : asgOK g fb dp asg = true)
    (a : Nat) (ha : a ∈ fb.fa.attackers) (hk : (blockersFor fb a).isEmpty = true ∨ blkList g fb a ≠ []) :
    (assignOf g fb asg a).total = (atkOf g a).power := attacker_assigns_power g fb dp asg h a ha hk

/-- THEOREM (510.1c): a blocked attacker whose blockers are all gone assigns no combat damage -/
theorem blocked_gone_none (g : Game) (fb : FB) (dp : Nat) (asg) (h : asgOK g fb dp asg = true)
    (a : Nat) (ha : a ∈ fb.fa.attackers) (hb : (blockersFor fb a).isEmpty = false) (hn : blkList g fb a = []) :
    (assignOf g fb asg a).total = 0 := by
  have hl := legal_of g fb dp asg h a ha
  rw [hn, hb] at hl
  exact CR.blocked_none_left _ _ hl

/-- THEOREM (702.19b): a blocked attacker without trample assigns nothing to the player -/
theorem no_trample_no_player (g : Game) (fb : FB) (dp : Nat) (asg) (h : asgOK g fb dp asg = true)
    (a : Nat) (ha : a ∈ fb.fa.attackers) (hb : (blockersFor fb a).isEmpty = false) (ht : (atkOf g a).trample = false) :
    (assignOf g fb asg a).toPlayer = 0 := by
  have hl := legal_of g fb dp asg h a ha
  rw [hb] at hl
  exact CR.no_trample_no_player _ _ _ ht hl

/-- THEOREM (702.2c): an attacking permanent with deathtouch needs to assign only 1 damage to a blocker
for it to count as lethal in the machine's assignment check -/
theorem deathtouch_one (g : Game) (a : Nat) (p : SB.Perm) (hp : permOf g a = some p) (hd : p.has SB.Flag.deathtouch = true)
    (b : CR.Blocker) : CR.lethalFor (atkOf g a) b ≤ 1 := by
  apply CR.deathtouch_one; unfold atkOf; rw [hp]; exact hd

end CR.CombatM
