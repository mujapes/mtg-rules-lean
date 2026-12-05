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
