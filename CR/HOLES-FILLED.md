# Holes: rules gaps filled with chosen behaviour, and open items (for user review)

## Open (not yet modelled)
- 613.8 dependency: DONE in Depend.lean, loops per 613.8b (loop members by timestamp, before effects waiting on the loop). Waiting-on-loop effects ordering: own judgement.
- 603.3b own-trigger order: the player's choice = the order of the waiting list (WG.pend); APNAP sort is stable, Window.own_order_kept proves each player's chosen order survives. Explicit input DONE 12-05: GameOrder.reorder (index permutation, reorder_perm, reorder_keeps).
- 616.1 chooser: affected player's pick is a parameter (`pick`), any choice allowed.

## Filled
- Zones.lean: on a zone change the new object's controller resets to its owner (110.2 default). Source: CR 110.2 + 400.7 (not a hole strictly).
- Events.lean: 0 life change and redundant tap/untap are not events. Source: CR 119.9/119.10 (0 life gain = no event), 120.8 (0 damage); 0 life LOSS not stated in CR, extended by analogy (own judgement; 12-05 22:3x re-checked all local rulings: none).
- 514.3a endless cleanup: CR 104.4b (mandatory loop = draw) + MTR 4.4 (lowest iteration count wins, all decline = draw) in Loops.lean. Tie on lowest number: earliest in turn order (own judgement, MTR silent).
- 704.5j legend rule choice THREADED 12-05: G.keep / Game.keep ranking (any choice expressible: chosen one rank 0); default = lowest id. Source: CR 704.5j.
- 514.3a DONE 12-05 (GameFlow.again + cleanupActs): cleanup with SBAs/triggers gives priority and repeats. Source: CR 514.3a.
- 302.6 + 702.20 DONE 12-05: Perm.sick (set on every new object by moveTo, cleared at controller untap), Perm.vigil; eligible_not_sick, declared_tapped needs vigil=false. Source: CR 302.6, 702.20b.
- 702.19 trample + 702.2c deathtouch amounts DONE 12-05 (GameDamage.amountsOK = Combat.legal per attacker; Flag.trample/deathtouch bits). 510.4 first/double strike DONE 12-05 (GameStrike: two damage steps via Strike.strikeSteps, priority between). Source: CR 510.1c, 702.19b, 702.2c.

## 613.1f vs 122.1b: keyword counters under "loses all abilities" (12-05) — NOT A HOLE
First filled as "counters always first"; WRONG. 613.1f puts keyword counters in layer 6 and 613.7c
timestamps each counter, so ordinary timestamp order decides (a counter placed after the loss
effect still grants). GameAbil.lean now models each counter as a timestamped layer-6 grant (ctrTs).

701.30 clash with an empty library: CR silent. Filled: reveals nothing, cannot win, any revealed card beats it (Clash.lean). Own call; check rulings.

701.60c suspected + "loses all abilities": modelled as loses-all removing menace/cant-block, flag kept. Real answer depends on timestamps (designation effect vs loses-all); check Murders at Karlov Manor release notes.
RESOLVED 12-05: WotC ruling 2024-02-02 (MKM suspect cards): "If a suspected creature loses all abilities, it will lose menace and can't block, but it won't stop being suspected." Matches Suspect.lean.

702.22j + trample attacker blocked by a bander: CR 702.22j says defending player divides "among any number of creatures blocking it". Modelled: no damage to the player (BandDmg.legalBanded). No ruling found locally; old rulings (Mirage era) said trample damage can still go to the player after lethal. CHECK judge material.
- trample attacker blocked by bander (12-05, BandTrample.lean): OWN CALL, no CR/ruling found in rulings.jsonl; legal set = 702.19b legal, chooser = defending player (702.22j). Verify vs judge material/XMage when found.
- 708.12 reveal of face-down copy = printed card (12-05, FaceDownReveal.lean): OWN CALL, no ruling found; verify.
- 713.8d melded leave: replacement matching one card moves both (12-05, MeldReplace.lean): literal reading; verify with rulings.
- 702.124e 'your commander' in conditions = any of two (12-05, YourCommander.lean): OWN CALL; verify with Commander rulings.
- 707.9f mutually dependent copy exceptions -> printed order (12-06, CopyExcOrder.lean): OWN CALL, no ruling found; verify.
- 723.3c prepare copy on phase-in: one live copy per permanent (12-06, PrepareOne.lean): OWN CALL; verify.
- 113.6 overlapping function-zone clauses -> union, explicit 'only' wins (12-06, FunctionZones.lean): OWN CALL; verify.
- 119.8: RESOLVED by CR 614.17c (only self-replacements replace an impossible event), no longer own call (12-06).
- 302.6 summoning sickness for a player with no turn yet = sick (12-06, NoTurnYet.lean): OWN CALL, no ruling found; verify.
- 305.7 Blood Moon on a copy: keeps copied name, loses copied text abilities (12-06, BasicTypeSet.lean): OWN CALL; verify with Blood Moon/Vesuva rulings.
- 400.8 same-zone moves (gy->gy etc.) = no-op, same object, no triggers (12-06, SameZoneMove.lean): OWN CALL; verify.
- 613.7a/c equal timestamps ordered by card text position (12-06, TextRoles.lean): OWN CALL; verify.
- 616.1 chooser for token creation = controller of the creating effect (12-06, EventGrain.lean): OWN CALL; verify vs Doubling Season / Primal Vigor rulings.
- 120.3c/h damage to a planeswalker removes loyalty, to a Siege battle defense; damage is still marked when the permanent is not pw/siege or is a pw with `creatureOrBattle` (12-06, GameEff.hurt). MODEL GAP: Perm has no separate creature bit, so a creature-battle would not get marked damage; add a creature bit when types land.
- 310.11a battle protector lives in CC.prot (GameValidStack); no move sets it yet, so battles cannot be attacked until the Siege-enters choice is modelled (12-06). 506.3 attack targets otherwise wired: atkTgtOK / defOf / block_by_defender.
- 800.4a a player who left still has permanents/cards in the game (objects they own should leave) and their turn still runs its steps (auto-passing, 12-06, GameValidAll.gstep): OWN SIMPLIFICATION; next: remove owned objects, skip turn entirely.
