# Rules-first rebuild (user 12-05 15:50): Lean = general completeness of the CR machine

Order (each file: definitions cite rule numbers; theorems quantified over all states):
1. Priority.lean   117 priority loop, 405 stack order, 608 pop contract        DONE 12-05
2. Window.lean     117.5 + 704.3 + 603.3: SBA-to-fixpoint, then triggers (APNAP), repeat   DONE 12-05
3. Events.lean     event type (zone change, damage, life, draw, tap, counters); every action emits events DONE 12-05 (action changes game iff event; events replay the change; 120.3a damage = life loss)
4. Triggers.lean   603: match after event, look-back for leaves-battlefield (603.10), queue, APNAP order   DONE 12-05
5. Replace.lean    614-616: proposal -> applicable replacements, each once (614.5), order rules (616.1)   DONE 12-05 (incl. replace_settled: ends with no applicable effect left)
6. Zones.lean      400: zone changes make new objects (400.7), library/hand/graveyard/stack/exile/battlefield
7. Resolve.lean    608.2: targets rechecked, fizzle, instructions in order, impossible parts skipped (101.3)   DONE 12-05
8. Layers.lean     613: characteristics from base by layers 1-7, timestamps, dependency   DONE 12-05 incl. 613.8 dependency (Depend.lean: every effect applied exactly once, re-evaluated each step)
9. Turn.lean       500-514: phases/steps, turn-based actions (703)   DONE 12-05 (steps, 508.8, 103.8a; 514.3a in Cleanup.lean; todo 703 turn-based actions)
10. Combat.lean    506-511 on top of the above   DONE 12-05 (damage assignment, trample, deathtouch, simultaneity; 508.1 attackers legality in Attack.lean; 509.1 blockers in Block.lean via generic Declare.lean, first strike step 510.4 DONE in Strike.lean)
11. Casting.lean   601-602 cast/activate, costs (118), mana (605)   DONE 12-05 (timing, total cost, payment conservation+iff, failed cast reverts)
Cards come after: card = data (abilities as event patterns + effects) run by this machine.
Old proofs/Core.lean stays as the reference for agreement checks until replaced.

## Agreed workflow (user 12-05 15:57)
Lean = a compile step, not part of the engine. 1) Formalize the whole CR in Lean, filling
holes with sensible behaviour (every filled hole listed in CR/HOLES-FILLED.md for review).
2) Prove completeness: totality (every state has a defined next step), termination of every
loop (SBA, replacement, priority rounds), invariants. 3) That spec is ground truth. 4) The
ARM64 engine is built on top and checked against the executable Lean spec on sampled games.
5) New cards: Lean work only when they bring a new mechanic; ordinary cards are data.

## Hole-filling sources (user 12-05 16:0x)
Fill holes from judge material FIRST: Gatherer/WotC rulings (~/mtg/rules/rulings_core_uniq.jsonl,
extra/rulings_text.txt), MTR (extra/mtr.txt), Commander rules, judge docs. Own judgement only
when none covers it. Each HOLES-FILLED.md entry names its source.
12. SBA.lean      704.5a-c,f-k,m,n,p,q,s (d,e in Game.lean; todo r counter caps) concrete SBAs as SBASys: termination, settled, legend uniqueness   DONE 12-05
13. Untap.lean    502.1/502.3 untap step, phasing alternation, 500.5 mana empties   DONE 12-05

## Public mirror
https://github.com/mujapes/mtg-rules-lean (public, user 12-05 16:1x). Staged copy ~/pub/mtg-rules-lean: CR/ + legacy rule proofs (no card files). Sync after new CR files.
14. Game.lean     one state for all zones; 704.5d/e + SBA moves to graveyard; termination over all states   DONE 12-05 (400.7 fresh ids + zone events done; next: triggers read Game.evs)
15. GameTrig.lean triggers on Game: SBA deaths fire own leaves-battlefield abilities (603.10a), events from run   DONE 12-05 (next: put triggers onto stack via Window on Game)
16. GameWin.lean  117.5 window on Game: SBA rounds collect triggers, then APNAP to stack; game_window_ready, death_trigger_waits   DONE 12-05 (next: priority/resolve on Game)
17. GamePrio.lean resolution on Game: pop+effect+window; ready after, rest of stack kept (405.5), empty = no-op   DONE 12-05 (next: hook Priority.pass rounds to resolveTop; casting onto Game)
18. GamePass.lean priority rounds on Game: rotate, resolve->AP priority+ready, step ends only on empty stack, act keeps priority   DONE 12-05 (next: casting 601 onto Game, turn loop on Game)
19. GameCast.lean casting on Game: priority-only, 307.1 timing, hand->stack new object + event, pay conserves, 727 unpaid=unchanged   DONE 12-05 (next: turn loop on Game; spell resolution moves card to bf/gy)
20. GameSpell.lean 608.3 permanent spell -> battlefield, 608.2n instant/sorcery -> graveyard, new objects + events, old id gone   DONE 12-05

## Simulation alongside rules (user OK 12-05 16:45)
Step 1: random-game runner ON the executable Lean spec (synthetic cards, random choices; checks totality: no stuck/undefined states, invariants hold every step). Est. 2-3 h build, then cheap runs (niced / VPS). Step 2 later: differential vs Forge/XMage/17lands logs (est. a day+ for log translation).
Step 1 running 12-05 16:5x: sim/Sim.lean, 1000 games x 200 steps = 13,319 zone events in 14 s, 0 join violations. Mutation check (fresh off by one) -> 124 I1 violations caught, so the checker bites. Next: richer synthetic cards (damage spells, counters, auras, tokens dying), turn steps, more invariants.
21. GameEff.lean  effect primitives (damage, counters, life) with events; gone target / zero = no-op; effects never move/create objects   DONE 12-05; sim uses them (300 games 0 violations)
22. GameTarget.lean 601.2c targets at cast (illegal = no cast), 608.2b fizzle to graveyard, fizzle touches nothing else   DONE 12-05; sim casts with targets
23. GameCombat.lean 510.2 simultaneity: any two damage instructions commute on the board (dmg_comm)   DONE 12-05 + combat_any_order: any permutation of a damage list gives the same board; prim_is_D links to the spec primitive (next: combat step wiring)

## Engine accuracy route (discussed with user 12-05 16:5x)
Recommended: a FAST Lean spec (arrays, in-place updates) proved equal to the slow spec in Lean; compiled to ARM64 by our own IR->ARM64 back end (SLIM-LEAN stage 4). Differential game checks run alongside as a check on the compiler. Full proof of hand-written ARM64 = CompCert-scale, not now.
24. GameCombatStep.lean 510.1/510.4 damage step on Game: only this step's dealers, unblocked = life loss event, no object moves   DONE 12-05; Perm.power added

ARM64 formal model for a proved Lean->ARM64 back end: github.com/opencompl/sail-arm-lean (Arm v9.4-a semantics generated from the official ASL via Sail, Lean backend WIP, updated 2025-11-25); Sail Lean backend in rems-project/sail src/sail_lean_backend. Verified 12-05.
25. GameLayers.lean 613 on Game: P/T computed from base + layered effects (refresh), idempotent, keeps ids, SBA reads layered toughness   DONE 12-05
26. GameReplace.lean 614-616 joined: every effect instruction passes the replacement loop; none applicable = unchanged; prevented = no change; never moves objects   DONE 12-05
27. GameTurn.lean 502.3 untap + 514.2 cleanup on Game: AP's permanents untapped, no damage after cleanup, ids/zones/events kept, idempotent   DONE 12-05 (next: wire advance+TBAs+draw into one turn loop on Game, totality)
28. GameTurnLoop.lean 504.1 draw on Game (fresh id + one zone event, count kept, empty library -> drewEmpty for 704.5b), enter = TBA per step, tick = advance + enter (total); tick_untap, tick_cleanup, tick_count   DONE 12-05 (next: priority rounds inside each step via GamePass, then full turn = tick until stack empty + all pass)
29. GameFlow.lean whole flow: FS = turn position + priority state; move = pass/act, total; step changes only when all pass on empty stack (500.2), AP priority at new step (117.3a), untap/cleanup no priority (502.4/514.3), actions keep the step   DONE 12-05 (next: 514.3a cleanup repeat, 508.8 attacked flag from declared attackers, sim on FS)
   12-05: 514.3a cleanup repeat done (FS.again, cleanup_repeats, cleanup_acts_priority, untap_no_priority, quiet_cleanup_no_priority)
30. GameAttack.lean 508.1 declare attackers in the flow (TBA before priority, Declare.legal), 508.1a eligible only, 508.1f tapped, 508.8 attacked flag derived (no_attackers_skip), attackers reset each turn   DONE 12-05 (next: summoning sickness + vigilance fields, declare blockers 509 in flow, sim on FA)
   12-05: sickness + vigilance added (SBA.Perm.sick/vigil), full rebuild ok
31. GameBlock.lean 509.1 declare blockers in flow (pairs, Declare.legal), 509.1a block_ok, blocking keeps game; haste (Perm.haste, 702.10) in eligible   DONE 12-05. Rebuild habit: use `make one` (39 files, 25 s one process) for full checks; new files must be appended to ORDER.
32. GameDamage.lean 510.1-510.2 combat damage in flow: TBA at damage step, assignment = input checked by asgOK (unblocked->defending player, blocked->its blockers, blocker->its attacker), dealt once, keeps ids; player_damage_unblocked, deal_once, deal_keeps_ids   DONE 12-05. HOLES: 510.4 first-strike step, trample/excess amounts (Combat.legal) not joined yet.
   12-05: trample/deathtouch amounts joined (amountsOK via Combat.legal, attacker_assigns_power, player_damage_attacker); new keywords cost 0 record fields
33. GameStrike.lean 510.4 first/double strike in flow: FX stage+snapshot, step dealers from Strike.strikeSteps, amounts checked for this step's attackers, second damage step with AP priority (stays_for_second), no third step, keeps ids   DONE 12-05
34. sim/Flow2.lean: full combat in random games (FX: declare, block, first/double strike, default assignments) J1-J8; FOUND MODEL BUG: empty attacker/blocker declaration did not count as declared -> canDeclare stayed true forever (stall). Fixed: FA.declared, FB.declaredB, declare_once. After fix: 50 games x 300 moves, 0 violations, 188 turns, 79 combats with player damage.
35. 704.5j legend choice threaded: SB.G.keep + Game.keep, before(), legend_unique restated over the player's ranking   DONE 12-05
36. Window.own_order_kept (603.3b): stable APNAP sort keeps each player's chosen trigger order   DONE 12-05
37. GameOrder.lean 603.3b explicit trigger-order input (validIx permutation; reorder_perm, reorder_keeps)   DONE 12-05
38. GameLand.lean 305.1/305.2/116.2a land play on Game: active player w/ priority, main, empty stack, one per turn (land_once), no stack + keeps priority (land_no_stack), fresh object + zone event   12-05 (next: reset drops in turn loop, 305.2 extra-drop effects)
COVERAGE 12-05 18:2x: 134/3182 rules cited directly (4%), 336 counting sub-rules under cited parents (11%); 7xx (1542 rules) only 35 cited. Lists in prof/{all,cited,hit}.txt
39. 704.5r counter limits in SBA.lean (Perm.cap/capped, over in chg, measure counts capped counters, cap_settled)   DONE 12-05
40. Evasion.lean 702 evasion as one block restriction: flying/reach, shadow, horsemanship, fear, intimidate, skulk, menace; evasion_exists (legal block always exists), flying_blocked_by, menace_two, shadow_matches   DONE 12-05 + landwalk, unblockable, protection blocking (landwalk, unblockable, protection_block) (next: protection D-T-E parts, wire into GameBlock)
41. GameEvasion.lean evasion joined to the flow's declareB: blockRules = one-each + evN; declared_evasion, flow_flying, flow_unblockable, empty_restrict   DONE 12-05 (next: protection DEBT in damage/attach/target)
42. GameProtect.lean 702.16 protection D/E/T on Game (B in GameEvasion): primP prevents damage (prot_damage, prot_only_damage), legalTP refuses targeting cast (prot_target), attachOKP feeds 704.5m/n (prot_attach)   DONE 12-05 (next: attachOKP wired into SBA attachOK computation; hexproof/shroud/ward 702.11/18/21)
43. hexproof/shroud/ward in GameProtect.lean: legalTK (shroud_target, hexproof_target, hexproof_own), wardResolve (ward_paid, ward_unpaid_gone, ward_keeps_others)   DONE 12-05 (next: ward trigger wired to GameTrig on becomes-target event; attachOKP into SBA)
44. Event.target (115.10) added; castTE emits it on every cast that happened (castTE_event, castTE_refused); wardPat triggers on opponent targeting (ward_triggers, ward_own_quiet)   DONE 12-05 (next: attachOKP into SBA; 702 next keyword families: static P/T granters, flash 702.8, defender 702.3, indestructible 702.12)
45. 702.12 indestructible in SBA.dies (Flag.indestr): indestr_survives_damage, indestr_zero_dies (704.5f still applies)   DONE 12-05
46. 702.3 defender (Flag.defender, GameAttack.eligible; eligible_no_defender), 702.8 flash (GameKw.lean sorcF; flash_any_time, no_flash_same)   DONE 12-05
47. protection -> 704.5m/n: prot_aura_dies, prot_equip_falls (GameProtect)   DONE 12-05 (next: P/T keyword families in layer 7c, e.g. 702.xx static pumps; 702.15 lifelink/702.2 deathtouch already in Combat)
48. GameMove.lean 701.8 destroy / 701.21 sacrifice / 701.13 exile on Game: destroy_indestr, sacrifice_moves (ignores indestructible), sacrifice_own, move_event (400.7), move_old_gone, move_gone_noop   DONE 12-05 (next: these as Prim instructions through replacement (614 'instead' for dies), 701 other actions: tap/untap, counter, discard, mill)
49. GameCards.lean 701.17 mill (mill_count, mill_no_loss: no 704.5b flag), 701.9 discard, generic moveFirst (count kept, one fresh id + event, no-op when nothing)   DONE 12-05
50. GameCounter.lean 701.6 counter on WG: counter_gone, counter_keeps_rest, counter_absent, counter_count, counter_pend   DONE 12-05 (next: wardResolve -> counter on WG; moves through replacement loop)
51. wardW = counter on WG when unpaid; wardW_agrees with GameProtect.wardResolve   DONE 12-05
52. GameMoveR.lean moves through replacement (Mv proposal): moveR_plain, moveR_prevented, moveR_result (instead), destroyR_nil, destroyR_indestr   DONE 12-05. LESSON: untyped def binders (pick rs) made Lean grind >3 min before erroring; always type def params.
53. Event.created + GameToken.lean 701.7a create: create_new (fresh id + event), create_keeps, createN_count, createN_fresh   DONE 12-05 (next: ETB triggers read .created; tap/untap 701.26 actions)
54. 603.6a ETB patterns in GameToken: entersSelf / entersAny cover zone-in and .created (etb_token, etb_card, etb_not_leave)   DONE 12-05
55. GameTap.lean 701.26 tap/untap actions: tap_same (no change, no event), tap_event, tap_ids, tap_gone   DONE 12-05
56. Commander.lean 903.8 tax (tax_first, tax_step, cmdCost via totalCost), 903.10a/704.6c ledger (noncombat_ignored, record_mono, loses_stays, separate_commanders)   DONE 12-05 (next: command zone in Zone, 903.9a SBA return, 903.9b replacement exempt from 614.5)
57. Zone.command (408) added, nothing broke; 903.9b cmdDest (idempotent = may apply repeatedly, cmdDest_idem; gy/exile untouched), 903.9a sbaReturnOK on zone events   DONE 12-05 (next: wire cmdDest into GameMoveR destinations, commander cast from command zone with tax in GameCast)
58. castCmd: commander cast from command zone on Game with taxed cost (castCmd_priority, castCmd_unpaid, castCmd_counts, cmdCost_generic = base + 2k)   DONE 12-05
59. moveRC: 903.9b applied after the 616 loop on Game moves (moveRC_plain = GameMoveR for non-commanders, moveRC_never_hand)   DONE 12-05
60. GO.owner (108.3) + Leave.lean 800.4a leaving player: leave_no_owned, leave_no_control, leave_others   DONE 12-05 (next: priority skips players who left, 800.4a last sentence; 104.2a last player standing wins)
61. Leave.lean: nextIn (priority/turn order skips players who left; nextIn_in), winner = only player left (104.2a; winner_is_in, winner_alone)   DONE 12-05
COVERAGE 12-05 19:1x: 194/3182 cited directly (6.1%, was 134), 422 counting sub-rules (13.3%, was 336)
62. Event.cast (601.2i) + GameCastEv.lean: castE emits it; youCast pattern family; prowess 702.108a (prowess_fires, prowess_creature_quiet, youCast_opponent_quiet, castE_none)   DONE 12-05
63. GameDuration.lean durations (eot/static/forever), cleanupD = 514.2 damage + eot effects end + P/T refresh (endEot_none, endEot_keeps, endEot_idem, eot_gone_after_cleanup)   DONE 12-05 (next: put cleanupD into the flow's cleanup step)
64. tickD: turn loop with effect durations (tickD_other = tick outside cleanup, tickD_cleanup_eot, tickD_pos)   DONE 12-05. NOTE: memory guard killed 2 Lean runs 19:0x-19:1x (free ~1 GB); just rerun.
65. GameFlashback.lean 702.34: castFb from graveyard with flashback cost (fb_needs_keyword, fb_needs_priority), fbDest exile-instead on stack exits (fb_exiled, fbDest_idem, fbDest_plain)   DONE 12-05 (next: generic cast-from-zone permission family: 702.34 flashback, 702.81? retrace, escape, 903.8 commander share one castFrom)
66. CastFrom.lean 601.3 general cast from any zone with permission/cost (castFrom_forbidden, castFrom_priority, castFrom_unpaid, castFrom_one, toStackFrom_event, gyToStack_general)   DONE 12-05 20:3x (59 files ok). Makefile now includes generated prof/deps.mk for per-file builds when memory is tight.
67. cast_general: GameCast.cast = castFrom with permission (hand -> mana cost); findHand_general, findIn_zone   DONE 12-05
68. castFb_general + castCmd_general: flashback and commander casts ARE castFrom with their permission data. BUG FIXED: castCmd used toStack (event said from HAND); now toStackFrom (event names the command zone). findIn/toStackFrom moved to Commander.lean.   DONE 12-05
69. GameActivate.lean 602 activated abilities on Game: {T}+mana costs, 302.6 sickness w/ haste, sorcery-speed, controller only (act_priority, act_sick, act_tapped, act_controller, act_one)   DONE 12-05 (next: 605 mana abilities don't use the stack; resolve ability stack entries)
70. 605 mana abilities (GameActivate): activateMana no stack, immediate pool add, usable while paying (mana_no_stack, mana_sick)   DONE 12-05 (next: resolve ability stack entries (src,k+1) via text table, 608.2b; 117.4 mana empties already in Untap)
71. GameEquip.lean 701.3 attach (attach_illegal, attach_same, attach_ids) + 702.6 equipOK (equip_not_opponent)   DONE 12-05. FIXED 20:4x: Perm.ts added; attach sets ts := g.fresh (attach_new_ts). Next: layer effects from a static ability take their source's Perm.ts.
72. GameStatic.lean 611.3/613.7a: staticEffs from battlefield sources stamped with source Perm.ts (static_ts), attachedGets (Equipment/Aura +x/+y, attachedGets_none)   DONE 12-05 (next: feed staticEffs into GameLayers.refresh in the flow)
73. refreshS = refresh over staticEffs + duration effects (refreshS_ids, refreshS_nil)   DONE 12-05 (next: use refreshS in tickD/flow before SBA checks)
74. SBA rounds on recomputed game: μ_refresh (recompute keeps the termination measure), wstepS + wstepS_dec (704.3 loop with layers still terminates), refreshS_μ   DONE 12-05 (next: WinSys instance for wstepS so the whole window runs with layers)
75. wsysR: 117.5 window with layers recomputed every SBA round (WinSys instance), window_ready_layers   DONE 12-05
COVERAGE 12-05 20:5x: 221 cited (6.9%), 472 with sub-rules (14.8%)
76. GameCopy.lean 707.10 copy a spell: copy_not_cast (no events), copy_on_top (original kept), copy_ceases (704.5e), copy_absent   DONE 12-05
77. CastKw.lean cast-from-zone keywords as data (flashback, retrace, jump-start, escape, harmonize) on castFrom via permKw (permKw_none, permKw_plain, permKw_hand, permKw_flashback)   DONE 12-05. HOLE: non-mana additional costs (discard a land/card, exile other cards) not modelled -> next: Cost = mana + action list.
78. GameCosts.lean 118 non-mana costs (discard, sacrifice, exile from gy, tap, life) all-or-nothing payAll (life_needs_total 119.4, tapped_cant_pay 118.3, payAll_first_fails, payAll_nil)   DONE 12-05 (next: castFrom takes mana + CAct list; retrace/jump-start/escape costs filled)
79. castFromA: castFrom + action costs paid after the card is on the stack (601.2a,h), any failure reverts everything (castFromA_unpaid, 727), no actions = castFrom (castFromA_plain); retraceReq (702.81a)   DONE 12-05
80. jumpStartReq (702.133a, jumpStart_one), escapeReq (702.138a exile n OTHER distinct gy cards; escape_not_self, escape_count)   DONE 12-05
81. BUG FIXED: GameLayers.refresh ignored plus-one/minus-one counters. Now 613.4c: P/T = layered base + (plus - minus); sba_reads_layers restated with counters; refresh_idem, μ_refresh etc. still hold   DONE 12-05 21:0x
82. 122.1b keyword counters: Perm.kwc, Perm.has = kw OR kwc; every keyword rule (evasion flags in Perm, haste, defender, indestructible...) sees counters automatically; counter_grants, indestr_counter   DONE 12-05. HOLE: layer-6 'loses all abilities' should also remove counter-granted keywords (613.1f) - not modelled.
83. GameInfo.lean: Evasion.Info now asks hasK (not a bitmask); infoOf builds it from Perm.has, so printed, granted AND counter keywords count for blocking (flying_read, flying_counter_read, gone_no_evasion); SB.Flag.flying..unbl (9-17)   DONE 12-05. LESSON: a bare simp_all in GameAttack.declared_tapped blew Lean's memory (killed 3x) once Perm.has became an OR; replaced with a direct rewrite. Prefer targeted rewrites over simp_all near Perm.has.
84. ExtraTurn.lean 500.7 extra turns LIFO (extra_lifo, no_extra_normal, extra_left_skipped, nextTurn_shrinks)   DONE 12-05 (next: hook nextTurn into the turn loop's new-turn step; 500.7 APNAP order when several players get extra turns at once)
85. 500.7 APNAP adding: addAll (addAll_extra = reversed order on top), apnap_last_first   DONE 12-05
86. advanceX: turn loop with extra turns + players who left (advanceX_inside = Turn.advance within a turn, advanceX_extra: owed extra turn is next)   DONE 12-05
87. GameAura.lean 702.5/303.4 Aura spells: resolveAura enters attached to target with entering ts (aura_enters_attached), illegal target -> graveyard (aura_fizzles), aura_absent   DONE 12-05
88. GameAbil.lean 613.1f layer 6 computed: refreshK (keyword counters = timestamped layer-6 grants per 613.7c, ctrEffs), Perm.has = layered kw only; refreshK_idem, loses_all_kw, last_const (last-sorted constant effect decides = loses all abilities removes counter keywords). CLOSES hole from 82.   DONE 12-05 22:0x (69/69 build; also fixed memory guard over-killing niced builds, stale deps, 4 proofs broken by has change)
89. Depend.lean 613.8b loops exact: rank ready/inLoop(reach)/waiting; only loop members fall back to timestamp (better_ready, better_loop); sched_perm/sched_result unchanged. Closes Layers.lean 613.8 'NOT YET'.   DONE 12-05
90. GameAbil: refreshAll = layer-6 keywords then 7a-d P/T; μ_refreshK, μ_refreshAll; wsysAll = SBA window with all computed characteristics, terminates (WinSys via wsysR)   DONE 12-05
91. DmgResult.lean 120.3a-h + 702.2b/702.15/702.80 wither/702.90 infect as one results table (LKI = src value): zero_nothing, infect_no_loss, wither_not_marked, lifelink_gains, plain_player, plain_creature   DONE 12-05 (next: apply Res list on Game, replacing toPrim's plain damage)
92. DmgResult: applyRes/dealDmg on Game (poison, -1/-1 via minus prim, loyalty off, deathtouch dt flag, lifelink gain); dealDmg_zero, dealDmg_plain_player/creature (= old prims, earlier theorems still apply), infect_poison   DONE 12-05. OPEN: battle defense counters (no Perm field); next: damageStep uses dealDmg with LKI source.
93. damageStepR: combat damage step through 120.3 results, sources read once from the pre-damage game (510.2 + LKI); nondealerR, damageStepR_nil   DONE 12-05 (next: plain-equivalence theorem damageStepR = damageStep when no source has wither/infect/deathtouch/lifelink/toxic and targets are plain creatures; then swap into GameDamage.deal)
94. damageStepR_plain: with plain sources/targets the full-results step = old damageStep on objects AND players (prim_src_state, step_plain, fold_agree), so all earlier combat theorems carry over   DONE 12-05 (next: swap damageStepR into GameDamage.deal)
95. dealR: flow combat damage step using damageStepR (same legality gate as deal); dealR_once, dealR_illegal   DONE 12-05 (next: GameStrike first/double-strike steps call dealR; battle defense counters field)
96. GameStrike.dealXG (damage function as parameter; dealX = plain), no_third_stepG; DmgResult.dealXR = strike flow with 120.3 results   DONE 12-05
97. 310.4/704.5v Siege battles: Perm.siege/defense, dies when defense 0 unless source of a pending trigger; DmgResult defenseOff applied (120.3h) — closes battle hole   DONE 12-05 (70/70)
COVERAGE 12-05 22:1x: 258 rule numbers cited (8.1% of 3182 incl sub-rules), 444 general theorems, 70 files; MILESTONE: core machine (turn, priority, stack, casting, SBA, combat, damage results, layers 6-7, replacement, commander) in place; next phase = keyword families (702.x), copy/face-down/DFC (706-712), multiplayer (800s)
98. Keywords.lean: 702 as one layer (Kw.flag bit | Kw.trig pattern; allPats); kwBits_has, kwBits_dup (702.xf redundancy), kwBits_swap, kwPats_replicate (each instance triggers), kwPats_flags. KEYWORDS.md: 196 keywords classified from 702.Xa (77 static, 49 triggered, 24 activated, 18 static+triggered, 24 unclassified)   DONE 12-05 (next: Kw.act / Kw.castPerm / Kw.cost kinds; then go down KEYWORDS.md by kind)
99. Keywords: Kw.act (602) and Kw.cast (601.3 CastKw) kinds; allAbs/allCasts; kwAbs_replicate, allAbs_printed (indices stable), kw_kinds_apart   DONE 12-05 (next: wire allPats/allAbs/allCasts as the abil/ability/permission sources in the flow; then KEYWORDS.md static list -> flags)
100. Keywords: fires_at (general: any matching ability index on a battlefield object yields a waiting trigger), kw_trigger_fires (keyword instance j triggers at index printed+j via allPats)   DONE 12-05
101. Keywords: allAbs_kw (keyword instance j = ability index printed+j), activate_printed (keywords never change printed activations)   DONE 12-05 (next: static keyword list from KEYWORDS.md -> Flag bits)
102. CostMod.lean 601.2f/118.8/118.9a cost family as ONE machine: total = base (mana or one alternative) + additional costs + incr - red; addAll_perm (order free), total_colored (reductions only generic), total_generic_big (never below 0), addAll_replicate_generic (702.33c multikicker), total_plain   DONE 12-05 (covers arithmetic of kicker/buyback/entwine/splice/bargain/affinity/overload/surge/spectacle/prowl/emerge...; next: 702.51-style payment substitutes convoke/improvise/delve at 601.2h)
103. PaySub.lean 601.2h payment substitutes (convoke 702.51 colored-or-generic, delve 702.66 / improvise 702.126 generic) as one rule: subAll_size (each object pays exactly one mana), subAll_distinct (each object once), subAll_bounded   DONE 12-05 (eligibility of objects = data: untapped creature/artifact you control, gy card)
104. Phasing.lean 702.26: Game.out status list (direct/indirect), view g hides phased-out (702.26b); phaseOut/phaseIn change no objs/zones/events (702.26d), out_hidden, attached_hidden (702.26g), phase_round_trip   DONE 12-05 (next: untap-step phasing 702.26a, rules read view)
105. Phasing 702.26a untap phasing event: goingOut/comingIn from the pre-event state (simultaneous), phaseEvent_skip (702.26m), in_out_disjoint (no flicker), phaseEvent_objs (702.26d)   DONE 12-05 (next: Untap step calls phaseEvent before untapping; SBA/combat read view)
106. Phasing withView: any rule step runs on view, phased-out objects re-attached unchanged; hidden_untouched (702.26b for every rule at once), withView_none (no phasing = rule as is)   DONE 12-05
107. FaceDown.lean 708 (morph/megamorph/disguise/manifest/cloak as one profile rule): Game.down, baseFD, turnDown_idem (708.2b), down_base, up_base, turn_no_event (708.8), up_other   DONE 12-05
108. CopyVal.lean 707.2-707.9 copiable values (layer 1): copyOnto snapshot; copy_gets, copy_fixed (707.2b), copy_of_copy (707.3+707.9b), copy_other, copy_then_layers   DONE 12-05
109. Faces.lean 709 split + 712 DFC as one face-view rule: split_offstack (709.4b), fused_both (709.4d), flip_flip, dfc_flip (712.8, 701.27/28), split_cost   DONE 12-05
110. Range.lean 801 limited range of influence (seat distance on the ring of remaining players): self_in_range (801.2b), dist_symm, big_range_all (= no option), neighbour_in_range (801.2a)   DONE 12-05 (next: gate targeting/attacks by inRange 801.3-801.10)
111. AttackTgt.lean 508.1b/802.3/801.3/506.2 per-attacker targets (player/planeswalker/battle): one_target_each, only_opponents, attacked_in_range   DONE 12-05 (next: FA carries targets; damage to the chosen target)
112. AttackTgt: defenders_opp (506.2 every defending player is an opponent)   DONE 12-05
113. AttackTgt: tgtOf + tgtOf_declared (510.1b unblocked damage goes to the declared target, unique by 508.1b)   DONE 12-05 (next: GameDamage player hit uses tgtOf)
114. GameAtkTgt.lean entryOKT: 510.1a player damage checked per attacker against its declared target; entryOKT_single (all attack dp => = entryOK), entryOKT_pl   DONE 12-05
115. GameAtkTgt: entryOKP adds 510.1a damage to attacked planeswalker/battle (unblocked only); entryOKP_players (= entryOKT when only players attacked), blocked_no_obj   DONE 12-05 (next: damage step uses entryOKP; trample over to pw 702.19c)
116. GameAtkTgt entryOKX: 702.19c trample excess onto the attacked planeswalker/battle; entryOKX_no_trample, trample_pw_not_player   DONE 12-05 (next: assignOf excess slot = player OR attacked obj entries, then damage step uses entryOKX)
117. GameAtkTgt assignOfX: excess slot = attacked player or planeswalker/battle entries, so Combat.legal (trample lethal-first) governs pw damage too; assignOfX_players (= assignOf)   DONE 12-05 (next: amountsOKX + asgOKX, then dealing step variant)
118. GameAtkTgt asgOKX: full 510.1 multiplayer assignment check (entries per declared target, trample to pw/battle, amounts via Combat.legal); asgOKX_single (two-player = asgOK, so all old combat theorems carry)   DONE 12-05 (next: dealRX flow step gated by asgOKX)
119. GameAtkTgt dealX: multiplayer combat damage step; dealX_single (= deal in two-player), dealX_player_target (510.1a per attacker)   DONE 12-05. Multiplayer attack targets chain 111-119 complete.
120. LibOps.lean 701.22 scry/701.25 surveil/701.29 fateseal/701.17 mill as ONE look-split rule: look_perm (no card made/lost), mill_count (min n size, 701.17b), keep_all, look_zero   DONE 12-05 (next: hook into Game zones; 701.24 shuffle, 701.23 search as same family)
121. LibOps: 701.24 shuffle (any perm), 701.23 search (found cards have quality, fewer allowed 701.23b); search_quality, search_none, search_shuffle_perm   DONE 12-05
122. Prolif.lean 701.34a proliferate: no_new_kind, plus_one, unchosen, none_id, mono   DONE 12-05 (next: kinds that interact via 122.3 +1/-1 annihilation handled by SBA already)
123. Fight.lean 701.14: fight_gone (14b), fight_self (14c 2x power), fight_symm, fight_sources   DONE 12-05 (next: feed fight events into DmgResult.dealDmg so deathtouch/lifelink/infect apply)
124. FightG.lean fight on Game through 120.3 results (LKI: both sources read before), fightG_gone (701.14b), fightG_zero   DONE 12-05
125. Double.lean 701.10/701.11 double/triple as delta (m-1)*x modification read at resolution: mult_result, double_neg (10c), double_double (=4x), triple_double (=6x)   DONE 12-05
126. Exchange.lean 701.12 exchange (control, life, numbers) as swap with all-or-nothing gate: not_can (12a), swap_a/b, swap_same (12b), swap_swap, lifeDelta_sum (12c events)   DONE 12-05 (zones 12d-f, text 12h not yet)
127. Goad.lean 701.15 goad as 508.1d requirements: goad_again (15d), attack_beats_stay, nongoader_max (attack a non-goader = max obeyed), obeyed_le   DONE 12-05 (duration 15a = GameDuration 'until your next turn'; next: 508.1d max-requirements check over a whole declaration)
128. Require.lean 508.1d/509.1c max-requirements over ANY declaration type: maxOK, all_if_possible, ok_legal (restrictions win), no_reqs   DONE 12-05 (next: Goad.obeyed + 'attacks each combat' as reqs on legalDecl)
129. GoadReq.lean goad as data for Require: goadReqs_count (= Goad.obeyed), goad_must (if a non-goader can legally be attacked, the goaded creature must attack such a player, 701.15b+508.1d)   DONE 12-05
130. Regen.lean 701.19 regenerate as destroy replacement (one-use shields 19a, static 19b, can't-be-regenerated 19c, cleanup expiry 514.2): regen_survives, regen_effects, shield_used, no_regen_dies, no_shield_dies, cleanup_then_dies   DONE 12-05 (next: hook into GameReplace / SBA 704.5g lethal-damage destroy)
131. RegenSBA.lean 704.5f is graveyard not destroy (zero_tough_no_regen), 704.5g/h destroy goes through regen shields (lethal_shield_saves), out_matches (same deaths as SB.dies)   DONE 12-05
132. Vote.lean 701.38 vote: order from specified player (order_first, order_length), multiple votes contiguous (701.38d ballot), ballot_length, one_each, tally   DONE 12-05
133. CtrActs.lean 701.37 monstrosity / 701.46 adapt / 701.39 bolster: monstrosity_once, adapt_once, adapt_again, bolster_least, bolster_none   DONE 12-05. LESSON: '-1/-1' inside a Lean comment opens a nested comment (/-).
134. Explore.lean 701.44 explore (explore_land, explore_nonland_counter, explore_cards conservation; empty library -> counter) + 701.50 connive counters (connive_le, connive_lands)   DONE 12-05
135. Dig.lean 702.85 cascade / 701.57 discover as one exile-until-hit rule: dig_misses, dig_hit, dig_split (all cards accounted), dig_none (no hit = whole library)   DONE 12-05 (next: bottom random order = LibOps.shuffleOK on misses; cast-free via CastFrom)
136. Dig finishOK: misses (+unused hit) to bottom in random order via LibOps.shuffleOK; finish_perm (library keeps exactly its cards)   DONE 12-05
137. Exert.lean 701.43: exert_twice (43b), exert_offbf (43c), exerted_stays_tapped, untaps_after (one untap step only), twice_same_expiry   DONE 12-05 (43d optional attack cost -> 508.1g later)
138. Amass.lean 701.47: amass_empty (0/0 token + N counters), amass_no_token, amass_chosen (type added once, +N)   DONE 12-05
139. Populate.lean 701.36 populate (populate_copy only creature tokens you control, populate_none) + 701.35 detain (detain_stops, detain_twice)   DONE 12-05
140. Populate: detainP with detaining player, canAct (attack/block/activate), turnBegins; detainP_stops, freed_next_turn (701.35a duration)   DONE 12-05
141. Clash.lean 701.30: wins (strictly higher MV than all others), empty_loses, tie_no_win, not_both, beats_empty   DONE 12-05 (top/bottom choice = LibOps look with n=1)
142. Evidence.lean 701.59 collect evidence: possible_whole, total_le (any distinct subset of gy sums ≤ whole), impossible (gy total < N => can't), zero_free; psum (Perm preserves Nat sum, no Mathlib)   DONE 12-05. Clash empty-library hole logged in HOLES-FILLED.md
143. Suspect.lean 701.60: suspect_idem (60d), suspected_menace (60c), leave_clears (60a), copy_not_suspected (60b), loses_all_keeps_flag   DONE 12-05
144. Forage.lean 701.61 forage (forage_impossible: <3 gy cards and no Food => can't, via Evid.total_le) + 701.63 endure (endure_zero 63b)   DONE 12-05. CHECK: no sorry in tree.
145. Venture.lean 701.49/309 venture: start_top (49a), follows_arrow (49b), bottom_completes (49c, 309.7), completed_mono   DONE 12-05 (49d quality variant = pick constraint; room abilities = triggers 309.4c later)
146. Ring.lean 701.54 the Ring tempts you: tempt_counts (54d even if no creature), new_bearer, bearer_yours (always your creature), abilities_cap (4 max), lost_clears (control change)   DONE 12-05
147. TimeTravel.lean 701.56: no_counter_untouched, at_most_one, to_zero   DONE 12-05
148. Suspend.lean 702.62: after_eq, fires_nth (cast trigger on exactly N-th upkeep), not_before, travel_fires (701.56 removing last counter also fires)   DONE 12-05
149. CumUp.lean 702.24 cumulative upkeep: cost_grows, decline_sacrifices, run_total (k paid upkeeps from a counters = k(2a+k+1)/2)   DONE 12-05
150. Fading.lean 702.32 fading vs 702.63 vanishing: fade_alive, fade_dies (sacrificed upkeep N+1), van_alive, van_dies (sacrificed upkeep N), van_zero_forever, iter_succ'   DONE 12-05
151. Evolve.lean 702.100 evolve with 603.4 intervening if: same_size_no, grown_no, at_most_one, power_only   DONE 12-05
152. IntervIf.lean 603.4 intervening-if as one generic rule over any state: false_at_event_never, false_at_res_nothing, self_limiting, stable   DONE 12-05 (next: Triggers/GameTrig carry an optional cond checked at trigger + resolution; Evolve becomes data)
153. GameIIf.lean 603.4 on Game: firesC (condition read on the look-back state), firesC_true (= fires, old theorems carry), firesC_sub, firesC_false   DONE 12-05 (resolution side = IIf.resolve)
154. Delayed.lean 603.7 delayed triggers: oneshot_once (7b once even for simultaneous events, then gone), lasting_each (duration: one per event, stays), no_match, fired_ctl (7d-g source/controller fixed)   DONE 12-05 (7c zone check = Leave/LKI; 7a only future events = created after)
155. StateTrig.lean 603.8 state triggers: no_double, fires_when_free, at_most_once (never re-triggers while pending, over any state sequence)   DONE 12-05
156. BlockTrig.lean 702.23 rampage / 702.25 flanking / 702.45 bushido: rampage_one, rampage_more (+N per extra blocker), flank_immune, flank_stacks, bushido_split (instances add)   DONE 12-05
157. Exalted.lean 702.83 exalted + 506.5 attacks alone: two_attackers_none, alone_gets_all, bonus_split (instances add)   DONE 12-05
157b. Undying.lean 702.93 undying + 702.79 persist as one rule: returns_once, returned_counter, annihilation_resets (704.5q removing the counter lets it return again)   DONE 12-05
158. Storm.lean 702.40 storm / 702.69 gravestorm as copy-N: first_none, nth_spell, copies_not_counted (707.10 copies don't add), cast_counts   DONE 12-05
159. Temp.lean dash/blitz/evoke/unearth as one temporary-permanent rule (fate + leave replacement): unearth_always_exiled, unearth_bounce, dash_keeps, blitz_keeps, gone_after   DONE 12-05
160. Embalm.lean 702.128 embalm / 702.129 eternalize as copy-with-exceptions (707.9b): copy_of_embalmed, eternal_idem, eternal_pt, zombie_added   DONE 12-05 (encore 702.141 / myriad = same token-copy family + delayed sacrifice)
161. Encore.lean 702.141 encore / 702.116 myriad on AttackTgt: encore_count, encore_targets (only opponents), myriad_not_defender, myriad_count (opps-1)   DONE 12-05
162. Modular.lean 702.43 modular (LKI count, modular_total) / 702.58 graft (graft_conserves, graft_empty, grafts_conserve)   DONE 12-05
163. Crew.lean 702.122 crew / 702.171 saddle as Evid's 'distinct subset total ≥ N' rule: crew_impossible, crew_all, crew_zero   DONE 12-05 (same rule now serves collect evidence + crew + saddle)
164. DayNight.lean 732 day/night check: neither_stays (2c), one_spell_keeps, never_back, to_night_iff (2a), to_day_iff (2b)   DONE 12-05
165. Monarch.lean 726 monarch: unique, no_hits, hit_steals, miss_keeps, last_wins (simultaneous combat damage: every hit triggers, last resolving decides), none_stays   DONE 12-05 (727 initiative same shape + dungeon Undercity via Venture)
166. Rad.lean 729 rad counters via LibOps.mill: loss_le, conserve (loss + left = before), no_rad, empty_lib   DONE 12-05
167. Madness.lean 702.35 madness (madness_never_stuck: ends on stack or gy, never left in exile; no_cast_gy) + 702.94 miracle (second_draw_no, first_draw_ok)   DONE 12-05
168. SplitSecond.lean 702.61: no_cast, mana_ok, special_ok, free, only_safe (only mana abilities/special actions/pass while on stack)   DONE 12-05 (next: plug allowed into Priority action filter)
169. PriSS.lean split second in the 117 window: actF_free (= act), actF_blocks_cast, actF_keeps_stack   DONE 12-05
170. AtkTrig.lean 702.86 annihilator (annihilate_le) / 702.91 battle cry (cry_not_self, cry_others) / 702.121 melee (distinct opponents) / 702.105 dethrone (dethrone_tie, dethrone_most)   DONE 12-05
171. EntersWith.lean enters-with-counters family 702.44 sunburst (not_cast=0, le_five, one_color) / amplify / devour (devour_zero) / bloodthirst (none) / fabricate / riot   DONE 12-05
172. Soulbond.lean 702.95: no_self, no_triangle (one partner), unpair_free, partner_free (break frees both)   DONE 12-05. FULL BUILD 23:09: make all exit 0, 130 files, 0 sorry.
173. Merge.lean 731 merged permanents + 702.140 mutate: same_object (731.2c), over_takes_chars / under_keeps_chars (731.2a), keeps_abils (702.140e), token_by_top (731.2d), leaves_all_cards   DONE 12-05
174. Level.lean 702.87 level up / 711 leveler bands: no_counters (printed section), top_band (open-ended band covers all higher levels)   DONE 12-05 (class 716 = same band shape by class level)
175. ClassCard.lean 717 class levels: default_one (717.2d), no_skip, step, cumulative (abilities never lost on level up)   DONE 12-05
176. Adventure.lean 716: adv_exiled (716.3d), no_double_adventure, then_creature, countered_gy   DONE 12-05
177. Saga.lean 715.2b chapter triggers: split / not_both (each chapter once across additions), remove_none; 702.155a read ahead: read_ahead_skips, read_ahead_chosen, read_ahead_later. NOTE: first draft had read ahead triggering all chapters <= k — WRONG per 702.155a, fixed before commit.   DONE 12-05
178. Prototype.lean 719: proto_stack_bf (719.3b), proto_gy (719.4), normal_cast   DONE 12-05 (719.3c copy = CopyVal todo)
179. Meld.lean 701.42/713: token_no, other_pair_no (701.42b,c), mv_sum (713.5c), both_leave (713.8c)   DONE 12-05
180. FlipCard.lean 710: flip_idem (710.4 one-way), flip_keeps_cost_color (710.1c), off_bf_normal (710.2), leave_forgets, flipped_alt   DONE 12-05
181. Banding.lean 702.22: one_nonbander (22c), extend_band (22h block spreads to band), extend_keeps, attackerAssigner/blockerAssigner (22j,k defending/active player assigns)   DONE 12-05 (22d same target = AttackTgt constraint; next: feed assigner into GameDamage asgOK)
182. BandDmg.lean 702.22j: legalBanded (defending player divides freely among blockers), banded_unblocked, banded_superset (non-trample)   DONE 12-05; trample+banding = open hole
183. Champion.lean 702.72 champion as 607 linked pair: no_choice_sacrificed, illegal_choice_sacrificed, only_linked (607.2a), gone_not_returned (400.7)   DONE 12-05 (hideaway 702.75 / Oblivion-Ring style = same linked-exile shape)
184. Hideaway.lean 702.75: hide_perm (exiled + new library = old library), from_top   DONE 12-05
185. Sacrifice.lean 702.110 exploit (exploit_self, exploit_decline) + 702.153 casualty (casualty_small/paid/none)   DONE 12-05
186. Ascend.lean 702.131: never_lost, nine_not, ten_gets, run_monotone (rest of the game), no_ascend   DONE 12-05
187. Mentor.lean 702.134 mentor (mentor_not_equal, mentor_fizzles 608.2b) + 702.149 training (alone_no_training, biggest_no_training)   DONE 12-05
188. Extort.lean 702.112 renown (renown_once) + 702.101 extort (extort_gain, extort_zero_sum 2p)   DONE 12-05 (extort with life-loss replacement: todo)
189. Afterlife.lean 702.135 afterlife (instances add) + 702.97 scavenge (power, negative=0)   DONE 12-05
190. Foretell.lean 702.143 foretell (not_same_turn, next_turn_ok, not_opp_turn) + once-per-turn gate for 702.142 boast / 702.57 forecast (second_blocked)   DONE 12-05
191. Rebound.lean 702.88: hand_exiles, rebound_once (second resolution from exile -> gy), non-hand casts -> gy   DONE 12-05
192. Cipher.lean 702.99: copy_cant (99a only cards), creature_leaves, card_leaves (99c)   DONE 12-05
193. Companion.lean 702.139: once (per game), not_revealed, stack_nonempty   DONE 12-05
194. Partner.lean 702.124: identity_left/right (124c union), all_below (124d per-commander 21), one_reaches   DONE 12-05
195. Aftermath.lean 702.127: not_from_hand, from_gy, other_half_free, always_exiled (any leave), hand_cast_normal   DONE 12-05 (flashback 702.34 same leave-replacement)
196. Disturb.lean 702.146: disturb_back (146b), normal_front, disturb_only_gy   DONE 12-05
197. Escalate.lean 702.120: one_mode_free, each_more   DONE 12-05
198. Awaken.lean 702.113: still_land, pt (N/N), twice (stacks)   DONE 12-05
199. Devoid.lean 604.3 CDAs: 702.114 devoid (devoid_colorless, later_wins), 702.73 changeling (changeling_has)   DONE 12-05
200. Unleash.lean 702.98 unleash (with_counter_no, counter_gone, not_unleash) + 702.68 frenzy   DONE 12-05
201. Provoke.lean 702.39 as Require data: must_block (if able, it blocks), cant_forced (restrictions win)   DONE 12-05
202. Reconfig.lean 702.151: attached_not_creature (151b), not_to_self, unattach_creature   DONE 12-05
203. Enlist.lean 702.154: not_self (154c), not_attacker, sick_no   DONE 12-05
204. Decayed.lean 702.147: never_blocks, attacked_gone, stayed_home   DONE 12-05
205. Prevent.lean 615 prevention (amount 615.7 / next-instance 615.8 / static 615.10 / unpreventable 615.12): conserve, unprev_full, amount_total (carry-over), next_once, static_stays   DONE 12-05 (next: several shields — affected player/controller orders them, 616.1; hook into DmgResult before 120.3 results; 702.64 absorb = static 615.10)
206. Shields.lean 616.1 several shields, affected player orders: conserve (any order), unprev (615.12 all untouched), order-matters examples, length_same   DONE 12-05 (next: hook into DmgResult before 120.3; 702.64 absorb = static)
207. PrevDmg.lean 615 before 120.3: all_prevented (no results incl lifelink/deathtouch), no_shields, unprev_results   DONE 12-05 (next: wire into combat deal step)
208. CombatPrev.lean 510.1/510.2+615: assign raw, prevent per target shields (616.1 order), dealP: prevent_shape, prevent_le, prevent_none, dealP_once, dealP_keeps_ids   DONE 12-05 (next: shields live in Game state; 615.5 prevention side effects)
209. PrevExtra.lean 615.5/615.12/615.12a shields with extra effects (amount-prevented param): extras_once, unprev_extras (all fire with 0), conserve   DONE 12-05 (next: shields live in Game state)
210. ShieldLife.lean 514.2/611.3 shield lifetimes: Store (recipient, eot|whileOn src, Sh); cleanup_no_eot, cleanup_keeps_static, alive_gone, spent_inert   DONE 12-05 (store kept beside Game to avoid full rebuild; next: 615.6 redirection-free 'prevent damage from source' shields keyed by source)
211. ShieldMatch.lean applicability (recipient/source/combat-only): others_kept, none_sees, combat_only, other_source   DONE 12-05 (next: 615.11 prevent-and-redirect is 614 replacement? check; then Fog-style 'prevent all combat damage' = static-like eot shield)
212. Redirect.lean 614.9 redirection (gone_target_nothing, gone_source_nothing, other_recipient) + 615.9 recheck (no_match_kept, match_same)   DONE 12-05 (next: Fog = eot ShieldMatch combatOnly static; then 615 done -> move to 616.2 self-replacement/ordering edge)
213. Fog.lean 'prevent all combat damage this turn' from general pieces: stops_combat, lets_noncombat, unprev_through   DONE 12-05 (615 complete enough; next: 616.2 ordering edge cases)
214. BandTrample.lean trample+banding HOLE CLOSED (own call: 702.22j moves chooser, 702.19b keeps legality; no ruling found locally): bandT_no_trample, bandT_lethal_first   DONE 12-05
215. ProtoCopy.lean 719.3c prototyped flag is copiable: copy_same_look, copy_proto_on_stack, copy_gy_normal   DONE 12-05 (closes 178 todo)
216. CostActs.lean 601.2f/h non-mana costs as actions (S -> Option S), late = random/library: fail_unchanged (no partial payment), early_first, one_unpayable   DONE 12-05 (NOTE: GameCosts.lean already wires CAct into castFromA — 77 hole was closed earlier; CostActs adds only 601.2h early/late order, not yet in GameCosts)
217. CouldProduce.lean GAP 14 (106.7 recursive could-produce): least fixed point by iteration; iter_below, iter_mono, stable_least, orchards example = nothing. CONFIRMED by WotC Exotic Orchard ruling 2009-02-01 (not own call)   DONE 12-05
218. ReqSplit.lean GAP 7 independent case: pointwise_max (per-creature best = global best when no linking restrictions/costs; linear not exponential); linked case = BlockReq full search   DONE 12-05
219. LoopDraw.lean GAP 5/6 (104.4b): mandatory = step function; state repeat (period p>0) => shift, never_reaches (no unseen outcome ever) => draw safe; optional actions excluded   DONE 12-05 (104.4f limited-range variant = gap 12 todo)
220. LoopRange.lean GAP 12: drawers (104.4b all players without range option; 104.4f/801.16 loop controllers + in-range): unlimited_all, loop_ctrl_draws, outsider_continues   DONE 12-05
221. DrawLose.lean GAP 16 (104.3c vs 704.5b): drawN as single draws; agree (flag iff lib < n), drawn_min, up_to_safe   DONE 12-05
222. WinLose.lean GAP 17 (104.2a vs 104.3f vs 104.4a): batch losses first, then last-standing; winner_remains, loser_never_wins, all_lose_draw, last_standing   DONE 12-05
223. Undef.lean GAP 11 five 'undefined' meanings = neutral element of consuming op (Neutral class: Nat 0/+, List []/++): undef_inert   DONE 12-05
224. XValue.lean GAP 13 X decided by one classify (text > free-cast 0 > delayed inherit > choice): text_wins, free_cast_zero, delayed_same   DONE 12-05
225. APNAPRestart.lean GAP 15 (101.4d restart termination): budget of creatable choices; measure_drops, finishes (≤ pending+budget choices); unbounded = LoopDraw   DONE 12-05
226. ManaWindow.lean GAP 4 mana ability windows (priority / cast payment / effect asks payment only): not_mid_resolution, when_asked, stack_untouched   DONE 12-05
227. LayerLock.lean GAP 2 (613.6 lock vs 613.8c): orthogonal — lock WHICH objects at first application, re-evaluate only ORDER; outside_untouched (fold_out, applyAt_out)   DONE 12-05 (next: wire lock into Layers.CEff multi-layer effects)
228. Override.lean GAP 3 (101.1 scope): situation = one rule hook; other_hooks (override changes no other hook), overrides_here, cant_wins (101.2)   DONE 12-05
229. DieIgnore.lean GAP 232 (706.6): roll+ignore = one event, emit only kept rolls -> no un-triggering; one_fewer, tie example, no_ignore   DONE 12-05
230. FaceDownReveal.lean GAP 234 OWN CALL: reveal = printed (708.12 ignores copy too), turn-up = copied (708.10), face-down view unchanged   DONE 12-05
231. MeldReplace.lean GAP 236 (713.8d literal): same_zone, one_match_moves_both, withCommander (903.9b-c)   DONE 12-05 (flagged)
232. MergedTransform.lean GAP 240 (731.2i specific exception): none_nothing, non_dfc_untouched, twice_back   DONE 12-05
233. Sourceless.lean GAPS 226/238/239: sourceless abilities = source none + explicit ctrl; never_matches, unstoppable_by_source, ctrl_defined   DONE 12-05
234. RefreshBeforeTriggers.lean GAPS 220/228: refresh-then-match after every event; patch_redundant (keyword sentences subsumed, idempotent refresh = refreshK_idem), sees_refreshed   DONE 12-05
235. Immediate2.lean GAPS 222/243 third automatic-action kind: settle after every atomic event (before SBA); none_pending, settles_by_measure   DONE 12-05
236. YourCommander.lean GAP 221 OWN CALL conditions = any commander: single_same, either_enough, neither_false   DONE 12-05
237. ReconfigLayer.lean GAP 223: reconfigure = layer-4 'not creature' with attach timestamp; latest timestamp wins vs animate-all (two examples), printed   DONE 12-05
238. BackupOrder.lean GAP 224: 'printed below' = later in copiable ability list; copy_same, not_self (count)   DONE 12-05
239. ZoneScope.lean GAP 225: type-word zone scope per clause, default {battlefield} (109.2); craft adds graveyard; default_no_gy, craft_widens, craft_gy   DONE 12-06
240. SpeedNull.lean GAP 227: speed = Option Nat; effects read none as 0, SBA tests isNone; read_conflates, sba_separates, raise_le4, raise_starts   DONE 12-06
241. NameLog.lean GAP 229: append-only (player,name) resolution log; monotone, self_seen   DONE 12-06
242. CopyExcOrder.lean GAP 233 OWN CALL: literal 707.9f fixed point can be ambiguous (literal_ambiguous); printed order gives one answer (ordered_unique)   DONE 12-06
243. PrepareOne.lean GAP 237 OWN CALL: one live prepare copy per permanent, create replaces; at_most_one, twice   DONE 12-06
244. MostRecent.lean GAP 24: 'most recent prevails' = 613 order, last applied wins; latest_wins   DONE 12-06
245. GrantForm.lean GAP 25: grant iff gains/has + keyword/quoted (Ruxa ruling); phrase_is_quality, vanilla_stays, flying_counts   DONE 12-06
246. FunctionZones.lean GAP 26 OWN CALL: zone mask = explicit (6b/c/m) alone, else union of clauses, else default; default_when_none, explicit_wins, overlap_union   DONE 12-06
247. NegClamp.lean GAP 20: clamp default, closed exempt list {double,triple,set}x{life,P,T}; clamps_default, loyalty_clamps, double_power_neg   DONE 12-06
248. XSlots.lean GAP 21: X per ability slot; ETB reads spellCast X, text X = 0 (107.3m); two_values   DONE 12-06
249. DefaultController.lean GAP 22: stored defaultCtl + layer-2 overrides; no_override, latest_override, leave_returns   DONE 12-06
250. FaceDownAnyZone.lean GAP 23: faceDown = object field in all zones, status only on battlefield; 708.9 reveal on leaving unless instruction says face down; spell_to_perm_keeps, leaving_reveals, exile_face_down, stack_not_status   DONE 12-06
251. LkiQueries.lean GAP 27: existence queries read current game, value queries read LKI when gone; target_gone_illegal, value_gone_uses_lki, value_present_current   DONE 12-06
252. UnpayableRewind.lean GAP 28: cast = transaction, unpaid -> rewind to saved state; unpayable_no_change, payable_on_stack   DONE 12-06
253. ExcessOne.lean GAP 29: one excess definition incl. deathtouch + marked damage for redirects AND triggers (Torch the Witness/Megatron rulings); deathtouch_case, marked_case, le_dealt   DONE 12-06
254. CantBeatsReplace.lean GAP 30 OWN CALL: can't removes event before replacements, symmetric gain/loss; gain_symmetric, loss_symmetric, other_kind_replaced   DONE 12-06
255. KeywordVariants.lean GAP 31: variant = CR 'is a variant of' sentence; hexproof from, trample over PW; hexproof_from_ok, tow_ok, other_not   DONE 12-06
256. MarkerPersist.lean GAP 33 (+32 n/a): markers carry persistence zone set; counters none, stickers public (123.5); counters_vanish, sticker_to_gy, sticker_to_hand   DONE 12-06
257. LiteralScopes.lean GAPS 34+35 literal: sticker PT creature|vehicle vs counter PT creature; differentName asymmetric (201.2c verified); vehicle_split, nameless_never_different, asymmetric   DONE 12-06
258. NameDB.lean GAP 37 (+36, 38 n/a): name legality = f(card DB); unknown_illegal, db_matters   DONE 12-06
259. MVSource.lean GAP 39: MV = front MV if object is the transformed DFC (non-copiable flag), else own cost; original_front, copy_zero, differ   DONE 12-06
260. TypeSetParse.lean GAPS 40+41: setTypes keeps instant/sorcery (literal); longest-match subtype parse; sorcery_creature, artifact_replaced, time_lord   DONE 12-06
261. MVSymbols.lean GAPS 42+43: symbol MV = max MANA option (life never counts) unifies hybrid+Phyrexian; printed P/T off-battlefield per 208.3; hybrid_2B, phyrexian_B, vehicle_has_pt   DONE 12-06
262. NoTurnYet.lean GAP 44 OWN CALL: no most-recent turn -> sick; no_turn_sick, before_turn_ok, gained_mid_turn_sick   DONE 12-06
263. AttachFailExclusive.lean GAPS 45+47 literal: equipment unattached vs aura stays/graveyard; loyalty/defense exclusive; equip_unattached, aura_from_stack, exclusive   DONE 12-06
264. BasicTypeSet.lean GAP 46 OWN CALL: layer-4 basic type set strips text abilities (printed+copied) + land types, keeps name and granted; keeps_name, loses_copied_text, keeps_granted   DONE 12-06
265. SameZoneMove.lean GAPS 48(n/a)+49 OWN CALL+50: same-zone move = same object no event unless exile/command; 8 zone ids; gy_to_gy_noop, exile_to_exile_new, same_zone_no_trigger   DONE 12-06
266. MoveConflict.lean GAPS 51+52(n/a)+53: pick one effect as written; controller = putBy (112.2); chosen_is_one_of, cast_agrees, copy_has_controller   DONE 12-06
267. CounteredDest.lean GAPS 54+55+56(n/a): countered ability ceases to exist; dungeon added to can't-leave-command list (400.4b); ability_gone, dungeon_stays   DONE 12-06
268. DayNightPrev.lean GAPS 58+59+60: previous = last completed turn, none -> skip; first_turn_skip, quiet_turn_night, busy_turn_day   DONE 12-06
269. OrphanAttacker.lean GAP 57: 506.4c wins (rulings: blocked -> damage as normal); blockable by stored 508.5 defender; orphan_blockable, orphan_no_damage   DONE 12-06
270. CastTuple.lean GAPS 61(n/a)+62+63: whole cast tuple chosen, steps validate in order; sickness = continuous||haste; lookahead_ok, lookahead_bad, haste_ok   DONE 12-06
271. TriggerTwoPass.lean GAPS 64+65(Immediate2)+66: two-pass trigger order (603.3b), keeps all; visible = public && face up; meta_last, perm_len, revealed_to_one_not   DONE 12-06
272. LoyaltyOnce.lean GAPS 67(n/a)+68+69: loyalty once/turn per permanent, fresh on new object; mana ability = static text class; second_blocked, fresh_after_blink, targeted_not_mana   DONE 12-06
273. LkiStatic.lean GAPS 70+71(design)+72: static = existence-gated (no LKI), fixed 608.2 order; gone_no_static, present_static   DONE 12-06
274. TieVerb.lean GAPS 73+74(FunctionZones)+75: tie -> nobody, part does nothing; is/has seen by ETB, becomes/gains not; tie_nobody, clear_winner, is_seen, becomes_not_seen   DONE 12-06
275. TextRoles.lean GAPS 76+77+78 OWN CALL: role-tagged tokens for text change; timestamp ties broken by text index; name_untouched, tie_by_text   DONE 12-06
276. EtbHypo.lean GAPS 79+80+81: ETB replacement loop recomputes hypothetical chars, used reps removed; enables, fuel_bound   DONE 12-06
277. CantBeatsReplace.lean REVISED for GAPS 30+84 (+82,83 n/a): impossible event -> only self-replacements (614.17c); other_repl_blocked, self_repl_applies, plain_forbidden   DONE 12-06
278. EventGrain.lean GAPS 85+86 OWN CALL+87: finest+grouped events, per-ability grain; token chooser = token creator (revised 12-06 per Gatherer ruling); batch_once, each_three, none_zero   DONE 12-06
279. DevotionSnap.lean GAPS 88+89+90: devotion reads L1-3 snapshot; 'this X' = object ref; later_irrelevant, ref_stable   DONE 12-06
280. PartyMatch.lean GAP 91: party = max matching, brute force over 4 roles; greedy_trap, one_changeling, full_party   DONE 12-06
281. TurnLog.lean GAP 92: per-turn event log cleared at turn start; reset_descend, count_two, spent_sum   DONE 12-06
282. CrimeOnce.lean GAP 93 (rulings): one crime per spell, initial targets only, at cast/activate/put; one_crime_many_targets, retarget_irrelevant, at_most_one   DONE 12-06
283. TokenDoubleDiscard.lean GAPS 94+95+96: create vs enter hooks; hidden discard unpayable; double = frozen +X incl negative (701.10c checked); later_not_doubled, negative_doubles, hidden_fails, create_printed, enter_effects   DONE 12-06
284. ExchangeFight.lean GAPS 97+98+99: two-phase exchange, can't-gain/lose blocks whole exchange (rulings); fight needs both legal; blocked_no_change, normal_swap, one_illegal_nothing   DONE 12-06
285. GoadRegen.lean GAPS 100+101+102: goad (goader,expiry) set; plural 'the' = each; regen shield one-shot, cantRegen disables; expires, two_goaders_two_reqs, shield_used, cant_regen_dies   DONE 12-06
286. RevealSearch.lean GAPS 103+104+105: reveal expiry ref; shuffle = new ids; quality search may fail, plain must find (701.23b checked); new_ids, quality_may_fail, plain_must_find, none_none   DONE 12-06
287. SearchShuffle.lean GAPS 106+107+108: partial view still whole-zone search; one search event per run; constrained shuffle keeps fixed positions; merged, fixed_stays   DONE 12-06
288. ShuffleDfc.lean GAPS 109+110+111: shuffle always an event; physDfc not copiable, name copiable (clone_takes_name); transform guard snapshot; empty_library_still_shuffles, clone_of_dfc_cant, dfc_copying_still_can, second_does_nothing   DONE 12-06
289. ClashScheme.lean GAPS 112+113+114: sorcery-back no enter; clash strict win, tie nobody; scheme event w/o move; tie_no_win, strict_win, sorcery_back_no_enter, event_without_move   DONE 12-06
290. MonstrousVote.lean GAPS 115+116+117: 2HG proliferate one per team; stored monstrous X, once; vote = keyword event; one_per_team, same_team_once, x_stored, only_once   DONE 12-06
291. Manifest.lean GAPS 118+119+120: turn-up reads printed card; one ETB per manifested card; instant/sorcery revealed, stays down; noncreature_card_cant, sorcery_stays_down, three_events   DONE 12-06
292. ExertExplore.lean GAPS 121+122 (123 still open, no proof): failed-meld token removed by SBA; exert one bit, no stacking; twice_once, next_step_untaps, exiled_token_gone   DONE 12-06
293. ExploreQueue.lean GAP 123: sequential explores, gone permanent gets no counter; reveal dependence not modelled; assignment_matters, gone_no_counter   DONE 12-06
294. AmassRing.lean GAPS 124+126: amass binds chosen Army even with 0; per-player cumulative tempt count; amass_zero_still_binds, first_ring, fourth_needs_four, cumulative   DONE 12-06
295. GameValidStack.lean + GameValidAll.lean WHOLE-GAME VALIDITY: no_invalid_game_state(_full): from a fresh game, ANY input sequence (cast/act/mana/pass with counter/copy/targets(608.2b multi)/replacements, untap, draw(614.11), attack/block(509.1a)/fight(510.1 amounts, first+double strike), SBA check, cleanup) keeps: unique ids < fresh, stack entries<->cards both ways, tokens only on bf, no pending across window, combat only bf permanents, priority seats in range. Core: GO.dz death-zone replacement (614.6) in Game.act. Note: inputs may come in ANY order (stronger than needed); NEXT: show GameFlow's legal step order is a special case.   DONE 12-06
296. GameLeaveAll.lean + GameValidAll advanceG: 800.4a in the whole-game flow: lost players' owned objects leave, control returns, their stack items/pending triggers cease; turns skip them (nextSeat). purgeAll_clean, lrun_all (FCOK+FCPrio+Settled), lrun_over, advanceG_in. GAP: player losing in the post-purge SBA window is purged at the next input   DONE 12-06
297. TargetMask.lean + effT: 608.2b partly illegal targets: every instruction (leave/tap/control/dmg/counters, counter+copy targets) on a now-illegal target dropped at resolution; mask_objs, no_illegal_target, mask_nontargets, mask_all_legal; whole-game theorems unchanged over the masked effT. Player targets too (Tgt obj|pl, 06:5x)   DONE 12-06
298. ZoneOwner.lean + core fixes (ENGINE BUGS, GAPS 245/246): token owner = creator (111.2), spell copy owner = controller (707.10), controller resets to owner on any move off battlefield/stack (400.3, Game.zctl: moveTo/moveBf/firstTo/drawL/SBA death). sba_death_owner, moveTo_owner, moveTo_bf_keeps, token_owner; all CR files rebuild 0 errors; 07:0x by construction: every hand/library/graveyard/exile/command lookup goes by owner (Game.holderOf), casting sets controller = holder, cards entering play from non-stack zones come in under their owner (zctl); holder_off, moveTo_bf_owner   DONE 12-06
299. SeatOK.lean: every object's owner and controller is a real seat (108.3/110.2) across the whole game: Seats n preserved by every primitive (zone moves via zctl/holderOf, SBA deaths, copies keep owner/ctrl, 800.4a control back to owner), EffI.seatOK (token/control name seats, kept by 608.2b masking); cplay_seats, fcrun_seats, grun_seats, lrun_seats under RulesOK (card effects) + RCtxOK (draw replacements); no core edits   DONE 12-06
300. copyWG (707.10): a copy made on resolution is owned+controlled by the copying spell/ability's controller (ctlOf of the resolving entry's source), was the original's; copy_by_copier (ZoneOwner), SeatOK copyWG_seats via ctlOf_seat   DONE 12-06
301. GameMain.lean HEADLINE: no_invalid_game_state_ever: from a Fresh game, any input sequence over lrun keeps GameOK = Inv+V6+CombatOK+PrioOK+Settled+Seats (hyp: effects name seated players)   DONE 12-06
302. 302.6 sickness bug (GAPS): firstTo/moveBf/drawL now set sick on every new object (only moveTo did); firstTo_sick, moveBf_sick (ZoneOwner); full rebuild 0 errors   DONE 12-06
303. PTStatic/PTLayered/PTLayeredEx/PTFixed/PTGame/PTSettled/PTFresh: window P/T rule = static abilities + CDAs + durations; ptL stages 7a-7d on views (abilities may read P/T), ptL_idem no hypothesis; oscillation witness; WG.pt fixed through lrun; layered_game_ok; layered_settled_ever (no SBA on recomputed board at any priority state)   DONE 12-06
304. PTDepend.lean + PTDependGame.lean GAPS 251 (613.8 inside a P/T sublayer): static-ability instances applied one at a time, dependency re-evaluated on each partial result (depI = affected-set change, schedD = 613.8b ready-first/timestamp, loops by timestamp); ptD_idem no hypothesis, ptD_nil (= ptK with no statics), dep_order witness 5/3 vs timestamp 4/2; dep_game_ok whole games under ptD. Eval fix: Fn-boxed memo (compiler eta-expanded Res-valued memo -> exponential re-evaluation)   DONE 12-06
305. DeclGate.lean GAPS 252: 508.1c/d + 509.1b/c + 101.2 in the whole-game loop: DRules (restrictions/requirements/targets per state), atkCands (each eligible creature: no attack or one target), blkCands (subsets of 509.1a pairs), gate = Req.maxOK; drun_lrun (gated run = lrun of accepted inputs) => gated_game_ok; accepted_legal, accepted_max, cant_beats_must (can't attack + must attack => never attacks), exists_ok (no deadlock if empty declaration legal)   DONE 12-06
306. CastGate.lean GAPS 253: 101.2 for casting/activating in the whole-game loop: CPerm (flash permission, cantCast, cantAct per state), rulesAt (holder's permission lifts R.sorc), cstep/crun; crun_ok + cast_game_ok (all GameOK invariants), cant_beats_flash, cant_act_nothing, flash_only_adds, flash_any_time, none_same (= lstep)   DONE 12-06
307. GAPS 254 engine bug: Rules.main fixed for the whole game; CastGate.rulesAt now sets main from the real step; sorcery_timing (no permission: main phase, own turn, empty stack); none_same = lstep in the real phase   DONE 12-06
308. GameRules.lean: ONE loop with every gate (DeclGate + CastGate + real-phase timing): rstep/rrun; rrun_ok + rules_game_ok (headline over all declaration/casting effects), refused_nothing, rstep_decl/rstep_cast (each gate's theorems carry)   DONE 12-06
309. GoadGame.lean 701.15 in the whole-game loop: goad pairs (creature, goader) per state become 508.1d requirements of the declaration gate (withGoad); goad_attacks (every goaded creature attacks a non-goader when possible with all other reqs), goad_legal (restrictions win), all_obeyed   DONE 12-06
310. BlockGame.lean 509.1b/c in the whole-game loop: menace (702.111b) and can't-block as restrictions, must-be-blocked as requirements (withBlocks); blocked_max, menace_kept, cant_block_kept, lure_menace (101.2 pair: menace wins over lure), lure_when_possible   DONE 12-06
311. DeclGate.gate now also requires the declaration to be a candidate (gate_atk/gate_blk); BlockGame.sublist_of_subsets + lure_menace_one (menace attacker with <=1 possible blocker never blocked, lure or not)   DONE 12-06
312. CastGate GAPS 255: 601.2f cost increases/reductions in force per state (CPerm.incr/red) feed the cast's cost via rulesAt (Rules.cost was the printed cost only); cost_in_force, incr_first; none_same unchanged; GameRules/Goad/Block rebuilt   DONE 12-06
313. GAPS 256 core: Rules.abG/mabG layer-6 hooks; activate/activateMana per object (GameActivate, GameValid, Keywords.activate_printed adapted); CastGate CPerm.abG/mabG: lost_cant_activate, lost_no_mana, granted_in_force; 43 dependents rebuilt 0 errors. OPEN GAPS 257: triggered abilities still by name   DONE 12-06
314. GAPS 257 core: triggered abilities looked up per object (abil : GO → List GPat in GameTrig/GameWin/GameStatic/GamePass/GameFlow/... 13 files; Rules.abil per object); CastGate CPerm.trigG layer-6 grants/losses of triggers: trig_in_force, lost_no_trigger; 83 dependents rebuilt 0 errors   DONE 12-06
315. GAPS 258: GameRules.passOK, passing in declare attackers/blockers with nothing declared = empty declaration through the gate; pass_needs_declaration, pass_or_declare (no deadlock), passOK_none   DONE 12-06
316. GAPS 259: Rules.extraP (per-player extra land drops) in landsAllowed; CastGate CPerm.extraL per state, extra_lands theorem; dependents rebuilt 0 errors   DONE 12-06
