import CR.DmgLoop
/-!
# 120.1a on the loop's damage primitives (R34)

120.1a: "Damage can't be dealt to an object that's not a battle, a creature, or a planeswalker."
Both damage primitives of the machine, `prim` (effects of resolving spells and abilities, GameEff)
and `primD` (damage with its 120.3 results: combat damage and replaced damage events, DmgLoop),
deal damage to object t only when `dmgAt g t`: t is on the battlefield and is a creature, a battle
or a planeswalker. Otherwise nothing happens at all: no marked damage, no shield counter removed
(no damage would be dealt, so there is nothing to prevent, 122.1c), no damage event (so nothing
triggers on it, 120.4d), and no lifelink life gain (120.3f needs damage dealt).
-/
namespace CR.DmgKinds
open CR CR.Gm

/-- THEOREM (120.1a): damage from a resolving effect to anything that is not a creature, battle or
planeswalker on the battlefield changes nothing -/
theorem prim_not_dealt (src : Nat) (g : Game) (t n : Nat) (h : dmgAt g t = false) :
    prim src g (.dmg t n) = g := by
  simp [prim, h]

/-- THEOREM (120.1a, 120.3f): the same for damage with its results (combat, replaced events): in
particular the source's controller gains no life from lifelink -/
theorem primD_not_dealt (sp : SB.Perm) (src : Nat) (g : Game) (t n : Nat) (h : dmgAt g t = false) :
    primD sp src g (.dmg t n) = g := by
  simp [primD, h]

/-- THEOREM (120.1a, 120.4d): a damage event to an object is only ever recorded for a creature,
battle or planeswalker on the battlefield -/
theorem dmg_event_kind (src : Nat) (g : Game) (t n : Nat) (s : Nat) (k : Nat)
    (he : Event.dmgObj s t k ∈ (prim src g (.dmg t n)).evs) (hn : Event.dmgObj s t k ∉ g.evs) :
    ∃ o ∈ g.objs, o.p.id = t ∧ o.zone = .battlefield ∧ (o.p.creatureOrBattle || o.p.pw) = true := by
  cases e : dmgAt g t
  · rw [prim_not_dealt src g t n e] at he; exact absurd he hn
  · unfold dmgAt at e
    obtain ⟨o, ho, hc⟩ := List.any_eq_true.mp e
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨o, ho, hc.1.1, hc.1.2, hc.2⟩

/-- THEOREM (120.1a, 122.1c): a shield counter on a noncreature, nonbattle, nonplaneswalker permanent
is never removed by damage (no damage would be dealt to it) -/
theorem shield_kept (src : Nat) (g : Game) (t n : Nat) (h : dmgAt g t = false) :
    (prim src g (.dmg t n)).objs = g.objs := by
  rw [prim_not_dealt src g t n h]

/-- THEOREM: on a creature, battle or planeswalker nothing changes from before R34 (dmgAt implies present) -/
theorem kinds_present (g : Game) (t : Nat) (h : dmgAt g t = true) : present g t = true := dmgAt_present h

end CR.DmgKinds
