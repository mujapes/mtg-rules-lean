import Core
/-! Ground truth from XMage's own test suite (Mage.Tests/.../combat), expectations written
by XMage developers, not by me. Cards reduced to their stats + keywords. -/

def bf (id p t : Nat) (c : Nat := 1) : Obj := { id := id, zone := .battlefield, creature := true, power := p, toughness := t, controller := c }

-- FirstStrikeTest.firstStrikeAttacker: White Knight 2/2 FS attacks, Grizzly Bears blocks: bears die, knight lives
theorem xm_fs_attacker :
    (combatAll { objs := [{ bf 1 2 2 with firstStrike := true }, bf 2 2 2 2], life := 20 } [1] [(2, 1)]).objs.map (·.zone)
      = [.battlefield, .graveyard] := by decide
-- FirstStrikeTest.firstStrikeBlocker: bears attack, knight blocks: bears die
theorem xm_fs_blocker :
    (combatAll { objs := [bf 1 2 2, { bf 2 2 2 2 with firstStrike := true }], life := 20 } [1] [(2, 1)]).objs.map (·.zone)
      = [.graveyard, .battlefield] := by decide
-- FirstStrikeTest.firstStrikeBoth: Anaba Bodyguard 2/3 FS vs Dragon's Eye Sentry 1/3 FS:
-- both live; bodyguard has 1 damage, sentry 2 (checked mid-combat in XMage; here before cleanup)
theorem xm_fs_both :
    (combatAll { objs := [{ bf 1 2 3 with firstStrike := true }, { bf 2 1 3 2 with firstStrike := true }], life := 20 } [1] [(2, 1)]).objs.map
      (fun o => (o.zone, o.damage)) = [(.battlefield, 1), (.battlefield, 2)] := by decide
-- DamageDistributionTest.testDoubleStrike: Warren Instigator 1/1 DS blocked by Merfolk Looter 1/1:
-- looter dies, B stays at 4, instigator tapped
theorem xm_ds_blocked :
    let g := combatAll { objs := [{ bf 1 1 1 with doubleStrike := true }, bf 2 1 1 2], life := 20, life2 := 4 } [1] [(2, 1)]
    g.objs.map (fun o => (o.zone, o.tapped)) = [(.battlefield, true), (.graveyard, false)] ∧ g.life2 = 4 := by decide
-- DamageDistributionTest.testDoubleStrikeUnblocked: B 4 -> 2
theorem xm_ds_unblocked :
    (combatAll { objs := [{ bf 1 1 1 with doubleStrike := true }], life := 20, life2 := 4 } [1] []).life2 = 2 := by decide

/-! Kindled Fury (+1/+0 and first strike) cast in declare blockers: resolves before damage,
so it is modelled as the post-resolution stats. -/
-- FirstStrikeTest.firstStrikeGainedAttacker: Goblin Piker 2/1 -> 3/1 FS vs bears: bears die, piker lives
theorem xm_fs_gained_attacker :
    (combatAll { objs := [{ bf 1 3 1 with firstStrike := true }, bf 2 2 2 2], life := 20 } [1] [(2, 1)]).objs.map (·.zone)
      = [.battlefield, .graveyard] := by decide
-- firstStrikeGainedBlocker: bears attack, piker blocks and gains it: bears die
theorem xm_fs_gained_blocker :
    (combatAll { objs := [bf 1 2 2, { bf 2 3 1 2 with firstStrike := true }], life := 20 } [1] [(2, 1)]).objs.map (·.zone)
      = [.graveyard, .battlefield] := by decide
-- firstStrikeGainedBothDie: White Knight 2/2 FS vs bears that gain 3/2 FS: both die
theorem xm_fs_gained_both_die :
    (combatAll { objs := [{ bf 1 2 2 with firstStrike := true }, { bf 2 3 2 2 with firstStrike := true }], life := 20 } [1] [(2, 1)]).objs.map (·.zone)
      = [.graveyard, .graveyard] := by decide
-- firstStrikeGainedMidCombat (702.7c): knight FS hits for 2 (B=18); Warpath Ghoul 3/2 gains FS
-- AFTER the first step: it still deals regular damage (+1 power from Fury) -> 14.
-- Our model fixes the FS set at the first step's start, so the ghoul (no FS then) deals in step 2.
theorem xm_fs_gained_mid_combat :
    (combatAll { objs := [{ bf 1 2 2 with firstStrike := true }, bf 2 4 2], life := 20 } [1, 2] []).life2 = 14 := by decide
-- FlyersCantBeBlockedTest: Pilgrim's Eye 1/1 flying attacks; Necropede 1/1 can't block: 1 damage, attacker tapped
theorem xm_flyer_unblockable :
    let g := combatK { objs := [{ bf 1 1 1 with flying := true }, bf 2 1 1 2], life := 20 } [1] [(2, 1)]
    g.life2 = 19 ∧ g.objs.map (·.tapped) = [true, false] := by decide

-- DeathtouchTest.simpleDeathtouchDuringCombat (seats mirrored: attacker is our player 1):
-- Typhoid Rats 1/1 deathtouch attacks, Archangel of Thune 3/4 flying lifelink blocks:
-- both die; the Archangel's controller gains 3 (20 -> 23); attacker's controller stays at 20.
theorem xm_deathtouch_lifelink_block :
    let g := combatAll { objs := [{ bf 1 1 1 with deathtouch := true },
                                  { bf 2 3 4 2 with flying := true, lifelink := true }], life := 20 } [1] [(2, 1)]
    g.objs.map (·.zone) = [.graveyard, .graveyard] ∧ g.life2 = 23 ∧ g.life = 20 := by decide

-- PersistTest.testUndyingdoesntTriggerWithMinusCounter: Safehold Elite 2/2 persist with a
-- -1/-1 counter already, then Lightning Bolt: it stays dead.
theorem xm_persist_with_counter :
    (sbaLoop { objs := [{ bf 1 2 2 with persist := true, minus := 1, damage := 3 }], life := 20 } 4).objs.map (·.zone)
      = [.graveyard] := by decide

-- PersistTest.testInteractionWithLifelink (mirrored): Wurmcoil Engine 6/6 deathtouch lifelink
-- attacks, Kitchen Finks 3/2 persist blocks: Finks returns; Wurmcoil's controller +6;
-- XMage asserts Finks is 2/1 afterwards (the -1/-1 counter lowers POWER too).
def finks : Game := combatAll { objs := [{ bf 1 6 6 with deathtouch := true, lifelink := true },
                                        { bf 2 3 2 2 with persist := true }], life := 20 } [1] [(2, 1)]

theorem xm_persist_lifelink :
    finks.objs.map (fun o => (o.zone, o.power + o.counters - o.minus, tough o)) = [(.battlefield, 6, 6), (.battlefield, 2, 1)] ∧
    finks.life = 26 := by decide

-- PersistTest.testInteractionWithToporOrb (mirrored; Torpor Orb only suppresses Finks' ETB life,
-- which we don't model; Wurm tokens not modelled): two Kitchen Finks 3/2 persist double-block
-- Wurmcoil 6/6 deathtouch lifelink: both Finks return as 2/1, Wurmcoil dies, its controller +6.
theorem xm_persist_double_block :
    let g := combatAll { objs := [{ bf 1 6 6 with deathtouch := true, lifelink := true },
                                  { bf 2 3 2 2 with persist := true }, { bf 3 3 2 2 with persist := true }],
                         life := 20 } [1] [(2, 1), (3, 1)]
    g.objs.map (fun o => (o.zone, o.power + o.counters - o.minus, tough o)) =
      [(.graveyard, 6, 6), (.battlefield, 2, 1), (.battlefield, 2, 1)] ∧ g.life = 26 ∧ g.life2 = 20 := by decide

-- NestOfScarabsTest.scarab_witherDamageTriggers (Nest's Insect tokens not modelled):
-- Sickle Ripper 2/1 wither attacks, Wall of Omens 0/4 blocks: wall gets two -1/-1 counters
-- (XMage: P/T -2/2), Ripper survives, no damage to the player.
-- NOTE: XMage shows power -2; our effective power is Nat-floored (shows 0). Damage is the same
-- (510.1a: 0 or less deals none) but the displayed value differs: representation gap, logged.
theorem xm_wither_counters :
    let g := combatAll { objs := [{ bf 1 2 1 with wither := true }, bf 2 0 4 2], life := 20 } [1] [(2, 1)]
    g.objs.map (fun o => (o.zone, o.minus, tough o)) = [(.battlefield, 0, 1), (.battlefield, 2, 2)] ∧
    g.life2 = 20 := by decide

-- LifelinkInCombatTest (Heliod's +1/+1 counter trigger not modelled; life totals only):
-- testOneBlockerTrample: Elderwood Scion 4/4 trample lifelink, Grizzly Bears blocks: A 24, B 18.
-- testTwoBlockers: Brion Stoutarm 4/4 lifelink, Boros Recruit 1/1 + Suntail Hawk 1/1 block: A 24, B 20.
-- testTwoBlockersTrample: Scion vs Recruit + Hawk: A 24, B 18.
theorem xm_lifelink_combat :
    (let g := combatAll { objs := [{ bf 1 4 4 with trample := true, lifelink := true }, bf 2 2 2 2], life := 20 } [1] [(2, 1)]
     g.life = 24 ∧ g.life2 = 18) ∧
    (let g := combatAll { objs := [{ bf 1 4 4 with lifelink := true }, bf 2 1 1 2, bf 3 1 1 2], life := 20 } [1] [(2, 1), (3, 1)]
     g.life = 24 ∧ g.life2 = 20) ∧
    (let g := combatAll { objs := [{ bf 1 4 4 with trample := true, lifelink := true }, bf 2 1 1 2, bf 3 1 1 2], life := 20 } [1] [(2, 1), (3, 1)]
     g.life = 24 ∧ g.life2 = 18) := by decide
