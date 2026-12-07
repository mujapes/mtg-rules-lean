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
  - 12-06 07:1x re-checked: local XMage tests (BandingTest: no trample attacker blocked by a bander), 80k local rulings, CR 702.19d/702.22j: nothing decides it; own call stands. Needs judge material (web) later.
  - 12-06 07:1x web: no official ruling found. mtgsalvation/forums (community) claim the defending player MAY send trample damage to themselves; CR 702.22j literal text says 'among any creatures blocking it'. Kept literal CR; judges' forum post 181723 irrelevant (no banding).
- 12-06 07:1x RESOLVED by CR text: 708.12 reveal 'ignoring any continuous effects' -> copy effects (layer 1, 707.2/613.2) ignored -> printed card: FaceDownReveal.lean matches CR, not an own call. 713.8d text itself: 'applying one of those replacement effects to one of the two cards affects both cards': MeldReplace.lean matches CR.
  - 12-06 07:1x LOCAL (should have looked first: ~/mtg/rules/extra has mtr/ipg/jar/rulings_text): Gatherer ruling on 'assign as though it weren't blocked' creatures: 'If blocked by a creature with banding, the defending player decides whether or not the damage is assigned as though it weren't blocked'. By analogy the defending player MAY assign trample excess to the player. CHECKED: BandTrample.lean already does exactly this (legal set = 702.19b trample legal, defender chooses, may keep all on blockers); no code change, header to cite the ruling.
- 12-06 07:1x checked local MTR 4.4 (extra/mtr.txt ~l.1128-1146): tie on lowest iteration count still not stated; but in the one-player case others must 'announce a LOWER number' to intervene, so an equal number = agreeing = the earlier chooser keeps it. Supports 'earliest in turn order' (Loops.lean). Clash with empty library (701.30): rulings_text.txt has nothing; own call stands.
- 12-06 07:1x 616.1 token chooser REVISED per local Gatherer ruling (token doublers: 'tokens you create, you choose the order'): chooser = the player creating the tokens, not the effect's controller. EventGrain.lean header updated (doc-only gap, no def depended on it).
- 12-06 07:1x RESOLVED 702.124e (YourCommander.lean): local Gatherer ruling 'An effect that checks whether you control your commander is satisfied if you control one or both of your two commanders' + 'refers to one of them of your choice'.
- 12-06 07:1x 400.8 same-zone (SameZoneMove.lean): already follows CR 400.8/400.10 for exile/command; other zones still own call (no local ruling). 302.6 no-turn-yet = sick (NoTurnYet.lean): literal CR ('continuously since their most recent turn began' cannot hold before any turn); not really an own call.
- 12-06 07:1x 305.7 Blood Moon on a copy (BasicTypeSet.lean): CR 305.7 text itself — loses abilities from rules text AND from copiable effects; name is not an ability -> keeps copied name. CR-literal, not own call.
- 701.60c timestamp of a designation's granted abilities (layer 6, 613.7): CR gives none; ruling (Suspect, MKM) only says a suspected creature that loses all abilities loses menace and can't-block but stays suspected. Filled: grant uses the object's timestamp (613.7d), so any later loses-all removes it. Own judgement for the ordering against earlier loses-all effects: nothing found in rulings_text/mtr.
- 12-06 GAPS 284 effects naming Zone.outside as destination (EffI.leave/first/move, spell resolution dest): REFUSED (no-op; a resolving spell's dest .outside falls back to graveyard via safeZ, as .stack already did). CR 400.11b allows 'a rule or effect removes them from the game', but no current Oracle text does so ('remove from the game' was errata'd to exile; ante (407) is not modelled), so there is no defined owner-zone semantics to follow. Own call: refuse; tokens/copies would anyway cease to exist (111.8/704.5d). Consequence: Game.outside still only shrinks (OutsideRun.outside_never_grows unchanged), and Valid₅ now also states no object of the game is in zone .outside.
- 12-06 702.21a ward paid by sacrificing a token (GameValidStack.tokGone): the token ceases to exist at once instead of at the next SBA check (704.5d). Own call: no player gets priority in between and the paid ward trigger resolves doing nothing, so nothing can observe the token in the graveyard; its zone-change event is still recorded (dies triggers see it). Keeps TokensOnBf for wardPay.
- 12-07 GAPS 128 / 608.2g free casts (FreeCast.lean): (a) 701.57a discovered card not cast -> HAND (CR text + Gatherer ruling 'If you can't cast the discovered card (perhaps because there are no legal targets for the spell), you'll put it into your hand'): fcast fallback some .hand, applied when the window closes; not an own call. Generic effects with no fallback leave the object where it is (608.2g gives no destination). (b) OWN CALL (nothing found in rulings_text/mtr/jar): the cast happens in a window right after the resolving input, i.e. after that input's SBA/trigger round and after the rest of the resolving effect (e.g. discover's misses to the bottom), instead of in the middle of the resolution; no player gets priority in between (the window only accepts the free casts; any other input = 'cast nothing more'). Differences only show if an SBA in that round changes the free spell's legal targets. (c) 107.3b X = 0 and 118.9a no second alternative cost enforced as castC checks (freeChoiceOK).
