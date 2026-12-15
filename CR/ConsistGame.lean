import CR.DeclGate
import CR.BlockGame
/-!
# Consistency pairs over the real game loop (PLAN goal 2)

## 506.4c vs 509.1a (HOLES #57)
506.4c: an attacker whose planeswalker/battle has left combat attacks nothing, "It may be blocked."
509.1a (literal): only a creature attacking you, your planeswalker or a battle you protect.
The literal pair contradicts (`Consist.contra`): such an attacker has no player who may block it.

Perfected rule in the loop (`blkDef`): the blocking player is the one it attacks now (509.1a),
otherwise its declared defending player (508.5, recorded as `CC.ddef` at declaration).
Proved here, over the real declaration gate (`DeclGate.blkPairs` / `gate`) and the real
block move (`CMove.apply0 .block`):

* `removed_may_be_blocked` : 506.4c holds: an attacker with no current target is still blockable
                             by every untapped creature of its declared defending player
* `present_is_509`          : wherever the attacker still attacks something, the perfected rule
                             is exactly 509.1a (same blocking player)
* `gate_pair_509`           : every pair the gate offers satisfies the perfected rule
* `gate_no_allow_forbid`    : no pair is both offered by the gate and forbidden by the
                             perfected 509.1a (consistency, both directions on eligible pairs)
-/
namespace CR.ConsistGame
open CR CR.Gm CR.GameValid CR.GameValidStack CR.GameValidAll CR.DeclGate

/-- the perfected 509.1a, as a predicate: blocker creature b may block attacker a -/
def may (s : FC) (b a : Nat) : Prop :=
  a ∈ s.cc.atk ∧ ∃ d, blkDef s.cc a = some d ∧ b ∈ blockersOf s.cc.c.ps.s.g d ∧ declaredBlockEvasion s.cc.c.ps.s.g d b a = true

theorem mem_blkPairs (s : FC) (b a : Nat) : (b, a) ∈ blkPairs s ↔ may s b a := by
  unfold blkPairs may
  simp only [List.mem_flatMap, Option.mem_toList, List.mem_filter, eligibleB, List.mem_map, List.mem_singleton]
  constructor
  · rintro ⟨a', ha', d, hd, ⟨b', hb', a'', rfl, e⟩, hev⟩
    cases e
    exact ⟨ha', d, hd, hb', hev⟩
  · rintro ⟨ha, d, hd, hb, hev⟩
    exact ⟨a, ha, d, hd, ⟨b, hb, a, rfl, rfl⟩, hev⟩

/-- THEOREM (506.4c): an attacker whose planeswalker/battle is gone may still be blocked, by
any untapped creature of the defending player declared for it -/
theorem removed_may_be_blocked (s : FC) (a d b : Nat) (ha : a ∈ s.cc.atk)
    (hgone : defOf s.cc.c.ps.s.g s.cc.prot (s.cc.dfd a) = none) (hdecl : s.cc.ddef (s.cc.dfd a) = some d)
    (hb : b ∈ blockersOf s.cc.c.ps.s.g d) (hev : declaredBlockEvasion s.cc.c.ps.s.g d b a = true) : (b, a) ∈ blkPairs s := by
  rw [mem_blkPairs]
  exact ⟨ha, d, by simp [blkDef, hgone, hdecl], hb, hev⟩

/-- THEOREM (509.1a): while the attacker attacks a player/planeswalker/battle, the perfected
rule names exactly the player behind it -/
theorem present_is_509 (s : FC) (a d : Nat)
    (h : defOf s.cc.c.ps.s.g s.cc.prot (s.cc.dfd a) = some d) : blkDef s.cc a = some d := by
  simp [blkDef, h]

/-- THEOREM: every block pair the gate offers obeys the perfected 509.1a -/
theorem gate_pair_509 (D : DRules) (s : FC) (B : List (Nat × Nat)) (h : gate D s (.block B) = true)
    (p : Nat × Nat) (hp : p ∈ B) : may s p.1 p.2 := by
  have hc := (gate_blk h).1
  rw [blkCands_eq_filtered_subsets] at hc
  have subset := (List.mem_filter.mp hc).1
  have := (CR.BlockGame.sublist_of_subsets _ _ subset).subset hp
  exact (mem_blkPairs s p.1 p.2).1 this

/-- THEOREM (consistency): no (blocker, attacker) pair is both possible under the gate and
forbidden by the perfected 509.1a; and every pair the rule allows is possible -/
theorem gate_no_allow_forbid (s : FC) (b a : Nat) :
    ¬ ((b, a) ∈ blkPairs s ∧ ¬ may s b a) ∧ (may s b a → (b, a) ∈ blkPairs s) :=
  ⟨fun ⟨h1, h2⟩ => h2 ((mem_blkPairs s b a).1 h1), (mem_blkPairs s b a).2⟩

end CR.ConsistGame
