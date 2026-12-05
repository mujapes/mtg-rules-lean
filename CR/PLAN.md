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
