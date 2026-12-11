# Holistic plan to 100% (R115, 2026-12-10): every remaining behaviour rule, clustered by mechanism

Plan of record for the proving workers. Scope: ledger rows with class `behaviour` and status not `proved`: 1585.
Per-rule assignment: `kernel/notes/clusters.tsv` (rule, cluster, wave). One cluster per rule. Every rule has a wave.
Method: all 1585 CR texts were read section by section (tool: awk join of ledger x ~/mtg/rules/CompRules.txt,
scripts in ~/scratch/r115: map.txt = rule->cluster rules, waves.txt = wave overrides, apply.sh). Machine =
Game*/Hook*/FaceStep/TeamRun and their import closure (180 modules, same set as R114). Evidence = file:line or
the grep pattern that found nothing in those 180 modules ("absent: grep X = 0").

## 0. What the machine already gives (so a feature is a LEAF, no hub rebuild)

| extension point | where | used by clusters |
|---|---|---|
| record store `Game.ext tag` | Game.lean:159, CR/ExtStore | K13 rooms/prepared, K25, K26, K39, K43 |
| generic effect `EffI.gen h b` (Kept change + BookOnly bookkeeping) | GameValidP2.lean:353-384, BookOnly :242 | K25, K13, K18, K39 |
| `EffI.book` (any field except objs/fresh/pls/outside/ctleffs/team) | GameValidP2.lean:242,380 | K43 (writes Game.links), K27, K39 |
| `Event.ext tag args` | Events.lean (last ctor) | K25 "whenever you scry/connive/...", K27 crime/expend |
| special action `Rules.sa`/`FIn.sa` | GameValidP3.lean:312, GameValidAllP1.lean:287 | K13 rooms unlock (116.2m) |
| enters hook `finishSpell ... ent` | GameSpell.lean:114 (R52, KwSneak precedent) | K24 amplify/sunburst/devour/riot/... |
| composite effects `seq/bind/choose/look/first/bottom/draw/token/tokenOf/delay` | GameValidP2.lean:354-388 | K25 composites (adapt, amass, explore, connive, ...) |

A hub pass costs one rebuild of the edited module's cone: dependents measured on proofs/CR edges (R115):
Game 503, SBAP1 523, SBAP3 517, Layers 506, Events 509, GameTrig 453, GameEff 437, Replace 409,
GameActivate 384, GameSpell 382, GameValidP2 372, GameValidP3 362, GameTurn 341, GameValidStackP3 295,
DmgLoop 287, StackP6 282, StackP7 280, AllP1 263, AllP4 236, AllP6 188 (of 789 modules). Cones are nested,
so ONE pass that edits several of them costs about one full rebuild (~5-6 min, hub-cost.md) plus proof repair
(new constructor = one case in each exhaustive invariant match). Waves below therefore bundle by design
dependency, not by file: each wave is one combined edit, one rebuild, then leaf proving for all its clusters.

## 1. Waves (order of execution; rows = rules assigned; est = rules I expect a general theorem to discharge)

| wave | hub edit (one pass) | clusters (rows in this wave) | rows | est | running rows |
|---|---|---|---|---|---|
| W0 | NONE: ledger reclass + leaf modules on the extension points | K00 126, K25 44, K01 34, K24 19, K43 17, K02 15, K07 15, K13 15, K03 14, K06 13, K10 12, K39 12, K18 11, K05 7, K27 7, K23 5, K40 5, K04 4, K38 4, K19 3, K16 2 | 384 | 126 reclass + ~170 | 384 |
| W1 | CORE + EFFECTS: Game.lean (Qual codes, GO.parts, nameCh), Layers (layer 1 copiable values), SBAP3 (704.5x/y), GameValidP2 (EffI.arrange, EffI.copyOf, prevention-shield writeback hook), GameValidStackP3 movers (nrmP, parts split, dest by layout), StackP6/DmgLoop (shields, LKI snapshot) | K09 54, K13 48, K14 46, K11 43, K07 42, K10 35, K08 34, K27 15, K16 14, K19 13, K25 13, K06 10, K24 10 | 377 | ~250 | 761 |
| W2 | CAST PIPELINE: GameValidP3 (Rules: sorc derived from type, name/mode/hybrid choices), GameActivate (Ab.zone), GameValidAllP4 (ckTable rows, castC choice record, actBlocked split second), FC target rewrite | K22 82, K03 58, K04 46, K12 30, K23 18, K38 17, K18 7, K19 3 | 261 | ~190 | 1022 |
| W3 | TRIGGERS, TURN, COMBAT: GameTrig/AllP2 trigC (kwTrig table + game-inherent trigger table), GameTurn/AllP1 (lore + dungeon/visit TBAs, phasing-until, end turn / end combat), StackP7 (attack/block costs, reselect, enter blocking) | K21 77, K15 46, K02 31, K26 23, K29 16, K05 14, K17 11, K20 9, K25 5, K01 4 | 236 | ~180 | 1258 |
| W4 | CASUAL VARIANTS: command-zone deck objects (planar/scheme/vanguard/conspiracy/attraction) in Game.ext + face-up entry, planar-die SA, chaos/planeswalk inherent triggers (rides W3 table), commander leftovers, pregame procedure (Pregame.lean), stickers as layer effects, restart/subgame | K34 59, K37 41, K29 27, K35 24, K36 24, K33 12 | 187 | ~130 | 1445 |
| W5 | MULTIPLAYER: TeamRun shared turns (805), Grand Melee turn markers + stacks (807), range of influence on effects (801.5-16), attack options (802-804), leaving the game (800.4), player control (724) | K30 64, K31 31, K32 23, K28 13, K34 9 | 140 | ~100 | 1585 |
| W6 | CLOSE-OUT: one more combined hub pass built only from the "missing piece" notes each wave leaves on its unproved rows (pattern of R96/R100: estimate minus result = the next pass) | all rows still open | ~300 | to 100% | 1585 |

Order: W0 first (no rebuild). Hub waves by rows per rebuild: W1 377 > W2 261 > W3 236 > W4 187 > W5 140; this also
respects dependencies (W1 gives copy/parts/qualities that W2-W5 read; W3's inherent-trigger table is what W4's
planechase/archenemy/dungeon triggers plug into; W5's shared turns need W3's turn edits; W4's two-player
Planechase precedes W5's multiplayer Planechase rows 901.12b-15c/801.18/108.3a, placed in W5).
Trust gate (`make -f Makefile.cr gate`) after each hub wave, before push.

## 2. Clusters (42, incl. RECLASSIFY). Full rule lists: section 4 / clusters.tsv

Hub size: S = one field/table row with default, M = field + loop wiring, L = new constructor or object kind.
"Schema -> n" = the general theorem family and how many rows it should discharge.

### K00 RECLASSIFY (126, W0): no machine behaviour
Reasons, by kind: headings in sentence form ("There are several ways to win", 104.2/104.4, 703.4, 704.6, 113.1/113.3);
card layout and iconography (2xx frame parts 200.1-2, 201.1, 202.1, 205.1/3b/3r, 207.x, 107.4/9/10/13, 702.87b,
702.172b, 702.184b, 709.1, 710.1/1a, 711.1/3, 712.1-4, 713.1/2/2a-g/3 (the seven meld pairs are card names),
716.1-2, 719.1-2, 720.1-2, 721.1-2, 722.1/3, 723.1-2); subtype spelling (301.3, 302.3, 303.3, 304.3, 306.3, 307.3,
308.2, 300.1); substitute cards 714.x (physical stand-ins); seating / option selection before play (800.5,
806.2-3, 807.2-3, 808.2-3, 809.2-3, 810.3, 811.2-3, 900.1-2, 800.1); shortcut etiquette 733.1/1a/2/2a-c/3/5
(the loop's inputs are already atomic; no shortcut object exists); ante deck text 407.3; deck construction 113.6n,
207.5; "standard English" 701.1, Un-set 701.45a; written-form/definition-only rows (601.1a, 602.1, 603.1, 604.1,
609.1, 609.6, 610.1, 611.1, 700.1, 700.15, 706.3/3a, 707.1, 708.1, 101.2a, 102.2, 106.2, 108.6, 113.2, 117.2, 405.6,
400.1, 403.1, 406.1, 406.5). Action: set class to `none`/`heading` with this reason in the ledger note (no Lean).

### K01 LoopMeta (38: W0 34, W3 4): golden rules, priority, TBA/SBA framing, illegal input
Files: GameValidAllP4 fcstep (:570), Window sbaFix (Window.lean:30), GameValidAllP2 advStepX (:85).
Exists: fcstep returns `s` unchanged on every refused input (fcstep :601 `then s else`), SBAs to a fixpoint before
priority (Window.sbaFix), emptyPoolsK on step change (AllP3:285, 703.4q). Missing: added-step phase creation (500.10),
"after upkeep" cast gate (503.2), main-phase ordinal (505.1b), day/night check ordering (703.4c) -> W3.
Schemas: (a) `fcstep_refused_id`: an illegal input leaves the state equal (734.1/734.2, 101.1, 117.1b) -> ~6;
(b) `sba_before_priority`: every state where a player receives priority is an sbaFix fixpoint (704.2-704.4, 704.7-8,
117.3, 117.2b/c/e, 703.3) -> ~10; (c) step-order lemmas on advStepX (501.1, 505.2, 511.1, 513.2, 500.12) -> ~6;
(d) APNAP choice order on FIn.order/picks (101.4a-e) -> 5. 733.1b/733.4/733.6 (mandatory-loop draw) likely stay
partial: the loop has no loop detector (grep 'loop.*draw\|733' = 0) -> candidate for RECLASSIFY if W6 cannot model it.

### K02 Combat (46: W0 15, W3 31)
Files: GameValidStackP7 (CMove :104, prune :120, absorb :367, fightAsg :187, blkDecl/evTable :277), Combat.lean, AttackTgt.
Exists: declaration events (Events.lean attacks/blocks/...), Game.blkd (509.1h), joinAtk (508.4), evTable, banding moves.
Missing (absent: grep '508\.1g\|atkCost' = 0, '508\.7\|reselect' = 0, '509\.4\b' = 0): attack/block costs (508.1g-j,
509.1d-f), reselecting the attacked target (508.7-7e), putting a creature onto the battlefield blocking (509.4-4b,
506.3e), trample over planeswalkers (702.19e), banding assignment by the band's controller (702.22j/k, GAPS 372).
Design (W3): `CMove.atkCost`/`blkCost` paid through the existing cost payer (Gm.cast payS) as part of .attackAt/.block,
`EffI.joinBlk` mirroring joinAtk (Game.ext row, absorbed like joinAtk), retarget effect writing the attack map.
Schemas: declaration-triggers collected (508.1m/2/2a/2b/3, 509.1i/2a/3e/3f, 510.3a) -> 10 (W0); costs all-or-nothing
-> 6; reselect keeps attacking status, no new attack event -> 5; enter-blocking -> 4; damage assignment -> 6.

### K03 CastActivate (72: W0 14, W2 58)
Files: GameValidP3 Rules (:329), GameValidAllP4 castC/actBlocked (:502,:613), GameActivate (Ab :31, loyOK, handAct :245).
Exists: loyalty costs (loyOK/loyG), mana abilities + triggered mana (Rules.mab, mtrig), sorcery-timed Ab.sorc,
modes/targets (Rules.modes, ntg, tinst), gyc/lcast permissions. Missing: `Rules.sorc` is free card data, not derived
from the card type (R95 note; 301.1/302.1/303.1/306.1); opponent-made choices during casting (601.7, 602.3);
"as though it had flash" choice lookahead (601.3a-d, 601.6a); mode-chooser other than controller (700.2e);
pawprint modes (700.2i, absent: grep 'pawprint' = 0); per-type timing windows "only before blockers" (506.8a-g).
Design (W2): `Rules.sorc` replaced by `sorcOf o := !o.p.hasType instant && !flash` with old field as an override
(default keeps old behaviour); cast-time chooser seat `chooserOf` in the castC choice record; timing predicate on TurnPos.
Schemas: type-derived timing -> 8; choice made by named player -> 6; flash-lookahead -> 5; mode legality (700.2a-d/h/i) -> 7;
loyalty/mana-ability leaf (W0) -> 14.

### K04 ManaCosts (50: W0 4, W2 46)
Files: GameValidAllP4 castC (phyN/phyC/redCC lines 613-620), Casting.lean Cost, KwCompleatedLoop.
Exists (R113): pools CS.pools, Move.apply .mana, payS, emptyPoolsK; Phyrexian life payment (phyN/phyOK); cost reductions
cred/credC/credA (GameValidP3); X via costX. Missing: hybrid payment choice (107.4e, 118.13a-c), mana riders and
restricted mana (106.6), hybrid/Phyrexian/generic/snow symbols ADDED to a pool (106.8-106.11), X in other zones / in
delayed triggers / ETB (107.3g/m/n), unpayable cost propagation (118.6/6a), any-type spending (118.14, 609.4b).
Design: one `Sym` kind on mana production (colour or hybrid pair or Phyrexian or generic) resolved by a payer choice row
(Game.ext) when added/paid; X carried in Game.ext keyed by spell id (already: Game.spent pattern). Schemas: symbol->mana
(106.8-11) -> 5; hybrid either-way payment -> 6; X value propagation -> 10; unpayable -> 3; MV formulas 202.3x -> 6.

### K05 Triggers (21: W0 7, W3 14)
Files: GameValidAllP2 trigC (:120), tchPrune (:281), EffI.delay. Exists: Rules.abil per-object GPat (GameTrig.lean:14),
delayed triggers DT, tif intervening-if, tonce/tmore. Missing: state triggers (603.8, absent: grep '603\.8\b' = 0);
delayed-trigger source/controller derived, not free args (603.7d-g, R95); leaves-battlefield look-back for Auras (603.6e,
400.7e/f). Design (W3, with K21): trigC reads one more source list, `Rules.gtrig` (see K21/K26). Schemas: next-priority
placement (603.3) and reflexive (603.12/12a) -> 7 (W0); state trigger fires once per state change -> 2; delayed source -> 5.

### K06 Resolution (23: W0 13, W1 10)
Files: GameValidStackP4 (sxoRun), GameMain bind (:84). Missing: "until" returns (610.3-3d: return when the exiling
object leaves; absent: grep '610\.3a' in machine = 0), LKI reads during resolution (608.2i-k), 608.3e (permanent spell
can't enter -> graveyard), 610.5. Design (W1): `EffI.until (e) (watch : Event → Bool)` = e + a delayed trigger whose
effect is the inverse move (reuses EffI.delay + bind; constructor only if delay cannot carry the moved id).
Schemas: piles/choice order leaf (700.3x, 609.4, 118.12a "unless" via choose) -> 13; until-return -> 5; LKI -> 3.

### K07 LayersChars (57: W0 15, W1 42)
Files: Layers.lean chars (:43), Game.lean kwP6/colNow (:295-302), teffs/ceffs/pteffs/kweffs fields.
Exists: layers 2,4,5,6,7a-b as timestamp lists; printed loyalty/defense loyP/defP. Missing: layer 7c doubling (701.10a-c,
701.11; absent: grep 'double' only in damage files), dependency (613.8a/8c, only `anyDep` def off-machine), CDAs in all
zones (113.6a, 604.3a), base P/T reads (208.4x), timestamps on zone entry (613.7d, R114: reborn has no clock).
Design (W1): Perm.ts set by entO on every zone entry (one line in GameValidStackP3 entO) + `pteffs` gains a "modify by f"
entry (7c function, default none); dependency order computed by `order` in Layers with a depends-on relation.
Schemas: characteristic = fold of timestamp-ordered effects (one theorem per layer) -> ~25; 7c doubling -> 6; CDA -> 4.

### K08 TextNames (34, W1)
Files: Game.lean txt (:131), CR/TransformLoop wordNow (off machine). Missing: name-choice input (201.4-4g, 709.4a, 710.5,
712.16, 713.9, 716.5, 721.5, 723.5; absent: grep 'nameCh' = 0), interchangeable names (201.3), text exchange / full text
(612.5/6, 701.12h). Design: `Game.nameCh : Nat × Nat → Nat` (player, key) -> chosen name, an input like faceCh (Game.lean
:155); legality = name of a face per GO.nrm/GO.alt. Schemas: chosen name is a printed face name -> 13; same-name relation
(201.2a/2c/3/3a/4g) -> 6; text-change effects -> 10.

### K09 ReplacePrevent (54, W1)
Files: GameValidStackP6 RCtx (:351 pick/reps/drawR), Replace.lean Rep (:18 tag/tier), DmgLoop/DmgResult (shield counters),
GoadRegen.lean (OFF machine). Exists: replacement choice by affected player (616.1 pick), tiers, shield counters (DmgResult:118).
Missing: prevention shields with an amount that depletes (615.7/8/10/11; Game fields Game.lean:93-159 have none),
source choice (609.7/7a/7c), regeneration as a destroy-replacement shield (701.19, 614.8; absent in machine: grep 'regenerat' = 0),
"can't" events (614.17-17c, 119.7/8), draw replacements in a sequence (121.6b/c, 614.11a/b), excess damage (120.4a, 120.10).
Design: shields as Game.ext rows (source filter, amount, duration) read by a leaf `reps`; ONE hub hook: the damage pipeline
writes back the used amount (`Rep.after : ε → Game → Game`, default id) and destroy consults regen shields. Schemas:
shield consumption -> 12; one-time application 615.12a/614.5 -> 3; can't-happen -> 6; draw-sequence -> 6; regen -> 5; damage order 120.4 -> 6.

### K10 ZonesHidden (47: W0 12, W1 35)
Files: GameValidP2 EffI.first/move/bottom, GameValidStackP3 moveStackObj (:234). Exists: 400.7 new ids, rvl (reveal),
dpile/dlook (face-down exile), rnd (random order). Missing: library arrangement on top (scry/search/shuffle/Nth from top;
absent: grep 'arrange\|toTop' = 0), new object on exile->exile and command->command (400.8-10), graveyard order choice (404.3).
Design (W1): `EffI.arrange (pl) (ids) (pos : top|bottom|nth k)` with the order read from Game.picks; serves K10 and
K25 scry/surveil/fateseal/clash. Schemas: arrangement keeps the multiset of the zone -> 10; search/shuffle (701.23-24) -> 14;
reveal/discard/mill leaf -> 12.

### K11 CopyTokens (43, W1)
Exists: spell copies (copyWG GameValidStackP3:382, GameCopy 707.10, copy flag 704.5e), token from profile (tokenOf).
Missing: copy effects on permanents / copiable values (layer 1; absent: grep '613\.2\|layer 1' = 0), copy exceptions
(707.9x), predefined tokens (111.10), token name/subtype on create (111.4), cast-a-copy (707.12, 112.1b/2a).
Design: `GO.cv : Option Perm` copiable-values override applied first in chars (layer 1) + `EffI.copyOf (t src) (exc : Perm → Perm)`.
Schemas: copy = source copiable values then exc -> ~20; copied choices not copied (707.6) -> 2; token table -> 4; cast copy -> 4.

### K12 FaceDown (30, W2)
Exists: Game.down/dkwp, Rules.fdProf/fdKps/mayUp/upCost, FIn.up, castC fd. Missing: manifest/cloak of instant/sorcery reveal
(701.40g/58g), DFC can't be turned face down (712.13), X in morph cost (702.37f/168e), 708.10-12. Design: upOK gains a
"is permanent card" gate and an `fdForbid` check on DFC/meld (GO.lay). Schemas: face-up procedure legality -> 14; hidden info -> 8.

### K13 CardFaces (63: W0 15, W1 48)
Exists (R96): GO.nrm/alt/lay (Game.lean:36-39), faceCh (:155), FaceStep fcstepF. Missing (unblock-plan B1a-e): normal set when
leaving the battlefield (nrmP in moveBf), Adventure/Omen destination (716.3d, 721.3d), transform restrictions (701.27g/28g,
712.12a), rooms (absent: grep 'unlock' = 0), prepared designation. Design: W0 leaf = rooms via Rules.sa unlock + ext row + ent
hook (709.5x, 116.2m) and prepared via ext (723.3a-c); W1 = nrmP in the movers + layout-aware dest. Schemas: characteristic
set by zone/face (712.6x, 716.4, 719.4, 721.2x) -> 20; transform once per resolution -> 6; room locks -> 12.

### K14 MeldMerge (46, W1)
Absent: grep 'merged' = 0; meld only as layout code (Game.lean:39). Design: `GO.parts : List GO` (component cards; [] = one card),
topmost part gives characteristics (731.2a), leaving the battlefield splits parts into cards (713.8, 731.3) in the mover, mutate
cast target (702.140) through castC. Schemas: one permanent / n cards on leaving -> 12; characteristics of top / combined -> 10;
mutate resolution -> 6; meld effect -> 5.

### K15 CounterKinds (46, W3): Sagas, Classes, levelers, station, Cases, space sculptor
Exists: Perm.sagaFinal/lore/chapterPending (SBAP1.lean:68-70), SBA 704.5s (SBAP3.lean:21), Desig.classLevel/solved/sector.
Missing: lore-counter TBA at precombat main (505.4, 703.4f/g; absent: grep '703\.4f\|lore counter' = 0), read ahead choice,
counter-threshold abilities (level/station "N+"). Design: one TBA entry in the turn advance (GameTurn/AllP1) + threshold
statics as layer-6 kweffs reading ctrs. Schemas: chapter triggers once per counter crossing -> 15; threshold ability -> 15.

### K16 Battles (16: W0 2, W1 14)
Exists: defense counters, Siege, FIn.protect, SBA for battle defense 0 incl. non-Siege (SBAP3.lean:25, cited
"704.5v ... 122.1g"; its content is CR 704.5w/310.8, so those two are W0 leaf); SBAP3.lean:26 cites 704.5w for "Siege with no
opponent" (numbering drift: that is a partial 704.5x). Missing: 704.5x in full and 704.5y (absent: grep '704\.5x\|704\.5y' = 0),
protector change rules (310.9f/g). Design: SBAP3
protector-validity SBA reading the protector map. Schemas: 704.5x/y -> 2; protector designation -> 8.

### K17 Dungeons (11, W3)
Absent: grep 'dungeon' = 0 ("venture" appears only in comments). Design: dungeon = command-zone GO + venture marker in
Game.ext; room abilities as game-inherent triggers (K26 table); 704.5t SBA. Schemas: venture moves marker along arrows -> 6.

### K18 Attach (18: W0 11, W2 7)
Exists: EffI.attach/attachP/putOnto, enchK, 704.5m/n/p. Missing: equip variants (702.6c-e), aura swap, reconfigure (Ab card data).
Schemas: attach legality -> 11 (W0); equip restriction -> 7.

### K19 DamageKw (19: W0 3, W1 13, W2 3)
Exists: deathtouch dt, lifelink/infect/wither in primD (DmgLoop:51), protection protFrom. Missing: damage-source LKI (srcOf
DmgResult.lean:189 gives a blank Perm off-battlefield; R114), split second gate (actBlocked has no stack-object check).
Design: `Game.lki` snapshot via Game.ext written by every battlefield-leave mover, read by srcOf. Schemas: LKI damage
keywords (702.2e, 15c, 80b, 90d) -> 6; zone-independent keywords -> 4; protection variants -> 4; split second -> 3.

### K20 Phasing (9, W3)
Exists: Game.out, phStep (GameValidAllP1.lean:106). Missing: phase-out "until" (610.4-4d), aura phasing attached (702.26i).

### K21 TriggerKw (77, W3)
Exists: Rules.abil card-data triggers; Exalted imported but not run (R114). Absent: grep 'kwTrig\|trTable' = 0.
Design: ONE table `kwTrig : Flag → Option (GPat × (Nat → EffI))` read by trigC from Perm.kw/kwp (same shape as ckTable
GameValidAllP4.lean:424 and evTable GameValidStackP7.lean:277). Schemas: `kw_trig_fires` (keyword on o and its event =>
the keyword's trigger is collected, once per instance: "each triggers separately") -> ~60; parameter evaluation (KX) -> 8;
linked pair (champion/soulbond/haunt) -> 9.

### K22 CostKw (82, W2)
Exists: ckTable opt/alt/red (R100, GameValidAllP4:424), altp/addp/spent, xsac/xexi/xret, lcast/lcastT, exSA (plot/foretell),
gyc. Missing: rows for madness, suspend, rebound, splice, offering, convoke/delve/improvise on the record, escalate, replicate/
conspire copies, prowl/surge/spectacle gates, sneak, mayhem, warp, web-slinging, teamwork, gift, bargain, freerunning.
Design: extend CKind with `copyN` (replicate/conspire/casualty/squad/offspring: copies per payment) and `gate` (game condition);
rebound/suspend/madness = lcast rows + Rules.sa. Schemas: `opt_offered/alt_offered/red_applied` reused -> ~45; paid ->
linked effect (`if kicked/bargained/gifted`) -> ~15; copies per payment -> 8; cast-from-exile permission -> 10.

### K23 ActivatedKw (23: W0 5, W2 18)
Exists: handAct (GameActivate.lean:245, hand only). Absent: activation from graveyard/command (grep 'gyAct\|fromGy' = 0).
Design: `Ab.zone : Zone := .battlefield` used by activate/handAct. Schemas: ability functions only in its zone -> 12; ninjutsu
swap -> 3; craft/boast -> 5.

### K24 EntryMods (29: W0 19, W1 10)
W0 via finishSpell ent hook (GameSpell.lean:114): amplify, sunburst, bloodthirst, devour, tribute, riot, escape counters,
113.6h/i, 122.6a. W1: ETB replacement ordering 614.12a-c, 614.13-13b, 614.17d, 616.1b-d (needs RCtx tier classes for
control/copy/back-face). Schemas: `ent_frame` instances -> 16; ETB choice before entering -> 6; 616.1 tier order -> 4.

### K25 KwActions (62: W0 44, W1 13, W3 5)
W0 leaf: adapt, bolster, monstrosity (Desig.monstrous), proliferate, amass, explore, connive, learn, vote, Ring (Desig.ringBearer
+ emblem), time travel, discover, bends/blight events, assimilate, double life/counters/mana, exchange life/control/values,
fight; each = composite EffI + Event.ext. W1: scry/surveil/fateseal/clash (EffI.arrange). W3: exert/detain gates (untap step,
attack/block/activate gates). Schemas: action = composite run (one theorem per action) -> ~45; "whenever you X" via Event.ext -> 9;
zero-amount no event (701.22b, 25c) -> 2.

### K26 PlayerDesig (23, W3): monarch, initiative, city's blessing, speed, rad, enduring story
Absent: grep 'monarch' finds only the comment SBAP1.lean:35. Design: designations as Game.ext rows (or pctr kinds,
Game.lean:128) + `Rules.gtrig : Game → List (Event → Bool × EffI)` game-inherent triggers read by trigC (same edit as K21).
Schemas: one-holder invariant -> 4; inherent trigger fires -> 8; leave-game hand-over -> 3 (with W5 K32).

### K27 Qualities (22: W0 7, W1 15)
Exists: Qual.hits codes 0-7 (Game.lean:313-323). Missing codes: historic, outlaw, modified, worthy, party, devotion count,
basic/basic land type, colour pair. Design (W1, Game.lean): widen Qual.hits (q % 32) + KX.count reads it. W0: event-log
qualities from evs.drop tst (dies, activated this turn, descended, crime, expend, dilemma). Schemas: quality = predicate on
current characteristics -> 15 (counts only where an effect/gate reads it, per GAPS lesson); event-log -> 7.

### K28 PlayerControl (13, W5)
Absent: grep 'controls another player' = 0. Design: `Game.ctlPl : Nat → Nat` (default id) read by every FIn acceptance
check (holder seat -> deciding seat). Schemas: input of p accepted from ctlPl p -> 8; resources/concede limits -> 5.

### K29 EndTurnRestart (43: W3 16, W4 27)
Absent: grep 'endTurn' = 0, 'subgame' = 0, 'restart' only Priority.lean. Design: W3 `FIn`-free loop effect: resolving effect
sets FC flag `endReq (turn|combat)`; fcstep exiles the stack, drops waiting triggers, SBA, jumps to cleanup/end of combat
(725.1a-f, 725.2a-g, 500.5a). W4: restart = loop reset to Pregame start with the controller as starting player; subgame =
nested FC with its own zones, results mapped back (730). Schemas: end-turn sequence -> 15; restart -> 8; subgame -> 15.

### K30 TeamsSharedTurns (64, W5)
Exists: Game.team/tshare/emp (Game.lean:156-158), lifeV team totals (:467), TeamRun.lean. Absent: shared team turns
(grep '805\.4' = 0), Grand Melee markers/stacks. Design: TurnPos.active becomes a team (active players = team members) under
`team = some _ ∧ shared`; priority per team (805.5); Grand Melee = list of turn markers each with own stack (largest piece,
807.4-5, 22 rows). Schemas: team active/priority -> 20; 2HG life/poison (810.9-10) -> 14; Grand Melee -> 20.

### K31 RangeAttackOpts (31, W5)
Exists: Range.lean and AttackTgt (801.3 attack targets) in machine. Missing: range filter on effects/choices/triggers
(801.5-16), attack left/right & multiple players (802-803), deploy (804 is K30). Design: `inRange g p q` filter applied in
EffI.run targets and trigC. Schemas: effect outside range does nothing -> 12; win/draw scoping -> 4; attack options -> 8.

### K32 LeaveGame (23, W5)
Exists: inGame/alive (GameValidAllP6.lean:304), liveP (GameEff.lean:105), loseRun. Missing: control return and object removal
(800.4a-n beyond 800.4b), token-create liveP (800.4d, R114), turn continues (800.4j). Design: one `leaveG` sweep run when a
player loses. Schemas: owned objects leave -> 8; control effects end -> 4; choices pass to next player -> 4.

### K33 Commander (12, W4)
Exists: Commander.lean (tax 903.8, 704.6c) in machine, GO.cmdr (Game.lean:38). Missing: 704.6d zone choice, partner refs,
903.11 outside cards. Schemas: commander zone-change choice -> 4; "your commander" refs -> 4.

### K34 PlanechaseArchenemy (68: W4 59, W5 9)
Absent: grep 'planar' = 0; scheme only CT.scheme (SBAP2.lean:60). Design: planar/scheme deck = Game.ext ordered list of
command-zone objects with a face-up entry; planar die special action via Rules.sa (116.2i); chaos/planeswalking/scheme TBA
via the W3 gtrig table and the W3 TBA list (505.3, 703.4e); SBAs 704.6e/f in SBAP3 (only needs a flag on GO).
Schemas: planeswalk sequence -> 10; die roll outcome -> 5; set in motion/abandon -> 8; face-up control/ownership -> 12.

### K35 VanguardConspiracy (24, W4), K36 Pregame (24, W4)
Exists: Pregame.lean (London mulligan, start state) in machine; Game.outside (companion 400.11). Design: Pregame gains a
procedure list (sideboard, companion reveal, conspiracy, opening-hand actions 103.6) and variant start values (life/hand
modifiers 103.4-5, 313.6-7). Schemas: start state values -> 12; opening-hand actions -> 6; hidden agenda reveal -> 6.

### K37 StickersAttractions (41, W4)
Absent: grep 'sticker\|Attraction' = 0. Design: stickers = Game.ext rows (object, sticker id, kind) giving layer effects
(name/ability/P-T) with timestamps; attraction deck = ext list + visit TBA (W3 list) + die roll (dieO). Schemas: sticker
placement rules -> 10; sticker effects in layers -> 10; attraction open/visit -> 8.

### K38 Targets (21: W0 4, W2 17)
Absent: grep '115\.7' = 0. Design: effect "change targets" rewrites FC.chs / WG.etg entries with the 115.7 legality check
(needs an FC-level effect request like sxo/tfq: `Game.retgt` request list applied by the loop after the effect). Schemas:
change/choose-new targets -> 9; target-count reads 115.9a-c -> 3; copy new targets 707.10c-e -> 3.

### K39 DiceCoins (12, W0), K40 SBACounters (5, W0), K43 Linked (17, W0)
K39: dieO/coinO/nRand/dstore (Game.lean:120-122,146), Event.roll; leaf via EffI.look/book (706.2b reroll order may stay partial,
GAPS 375). K40: 122.3/704.5q and 122.4/704.5r and 704.5h are in SBAP3 (:16-48) already; 122.8/9 need LKI (K19). K43: Game.links
ledger (Game.lean:123) has no loop writer (grep 'links :=' = 0): EffI.book writes it (BookOnly allows it, GameValidP2.lean:242).

## 3. Sanity check
- Totals: 1585 rows = W0 384 + W1 377 + W2 261 + W3 236 + W4 187 + W5 140 (clusters.tsv, 1585 lines, no duplicates).
- Bundle tags (`needs` starting with B, 851 rows by my parse): 46 sit on rows reclassified here (B1 16, B2 13, B1f 10, BK 4,
  BA 2, B4 1); 13 more name a different mechanism than the one that serves the row (e.g. 901.10x B3 -> leaving the game,
  801.17/18 B2 -> restart/planechase, 723.3d B1e -> copy, 713.9 B1f -> name choice). 59 wrong tags in all.
- Placements I am not sure of: 107.1/1a/1c/2 (number domain; may be type-level and so RECLASSIFY); 733.1b/733.4/733.6 (no loop
  detector); 700.5-700.16 (count only where a loop gate reads the quality); 702.95 soulbond and 702.154 enlist (need K02 attack
  costs); 712.4/713.3 and 716.2/719.2/721.2/723.2 (RECLASSIFY vs faces); 806-811 seating rows (RECLASSIFY); 611.2e; 122.8/122.9.
- Estimates use the R96 discount (count a rule only if the loop DOES something with it); est column sums to ~1020 proved
  + 126 reclassified after W5; W6 exists for the rest.

## 4. Rule lists per cluster and wave
- **K00-RECLASSIFY** W0 (126): 101.2a 102.2 104.2 104.4 106.2 107.4 107.9 107.10 107.13 108.6 113.1 113.2 113.3 113.6n 117.2 200.1 200.2 201.1 201.2 202.1 205.1 205.3b 205.3r 207.1 207.2 207.3 207.4 207.5 300.1 301.3 301.4 302.3 303.3 304.3 306.3 307.3 308.2 400.1 403.1 405.6 406.1 406.5 407.3 601.1a 602.1 603.1 604.1 609.1 609.6 610.1 611.1 700.1 700.15 701.1 701.45a 702.1 702.87b 702.172b 702.184b 703.1 703.4 704.6 706.3 706.3a 707.1 708.1 709.1 710.1 710.1a 710.3 711.1 711.3 712.1 712.2 712.3 712.4 713.1 713.2 713.2a 713.2b 713.2c 713.2d 713.2e 713.2f 713.2g 713.3 714.1 714.2 714.3 714.4 714.5 716.1 716.2 719.1 719.2 720.1 720.2 721.1 721.2 722.1 722.3 723.1 723.2 733.1 733.1a 733.2 733.2a 733.2b 733.2c 733.3 733.5 800.1 800.5 806.2 806.3 807.2 807.3 808.2 808.3 809.2 809.3 810.3 811.2 811.3 900.1 900.2
- **K01-LoopMeta** W0 (34): 101.1 101.4a 101.4b 101.4c 101.4d 101.4e 117.1b 117.2b 117.2c 117.2e 117.3 405.6a 405.6b 500.5b 500.12 501.1 505.2 505.6b 511.1 513.2 609.3 609.5 703.3 703.4q 704.2 704.3 704.4 704.7 704.8 733.1b 733.4 733.6 734.1 734.2; W3 (4): 500.10 503.2 505.1b 703.4c
- **K02-Combat** W0 (15): 120.2a 302.4a 302.5 508.1m 508.2 508.2a 508.2b 508.3 509.1i 509.2a 509.3e 509.3f 510.3a 702.19g 702.22m; W3 (31): 506.3d 506.3e 506.4a 506.4d 506.7 508.1g 508.1i 508.1j 508.4e 508.5 508.7 508.7a 508.7b 508.7c 509.1d 509.1e 509.1f 509.4 509.4a 509.4b 510.1b 510.1d 510.1e 511.3 702.19a 702.19e 702.22b 702.22i 702.22j 702.22k 703.4m
- **K03-CastActivate** W0 (14): 107.7 109.4a 113.5 209.2 304.1 306.5d 602.5a 602.5d 605.1 605.1a 605.1b 605.4 605.5a 606.1; W2 (58): 107.18 110.2b 113.6b 113.6c 113.6d 113.6e 113.6f 113.6g 113.6j 116.2d 116.2e 300.2 300.2b 301.1 302.1 303.1 304.5 305.2a 306.1 307.5 308.1 400.7g 400.7h 400.7i 506.8a 506.8b 506.8c 506.8d 506.8e 506.8f 506.8g 601.2i 601.3a 601.3b 601.3c 601.3d 601.4 601.6a 601.7 601.7a 601.7b 602.1b 602.1c 602.1e 602.3 602.3a 602.3b 602.4 611.3d 700.2a 700.2b 700.2c 700.2d 700.2e 700.2h 700.2i 701.2a 701.5a
- **K04-ManaCosts** W0 (4): 107.1 107.1a 107.1c 107.2; W2 (46): 106.3 106.6 106.7 106.8 106.9 106.10 106.11 106.13 107.3c 107.3d 107.3e 107.3f 107.3g 107.3h 107.3i 107.3j 107.3k 107.3m 107.3n 107.3p 107.4e 118.2 118.4 118.6 118.6a 118.7d 118.7f 118.8b 118.8c 118.9d 118.11 118.13 118.13a 118.13b 118.13c 118.14 202.1b 202.2d 202.3 202.3b 202.3e 202.3f 202.3g 202.4 609.4b 702.1a
- **K05-Triggers** W0 (7): 603.1b 603.3 603.7a 603.12 603.12a 608.2p 610.2; W3 (14): 113.6k 122.7 400.7e 400.7f 603.1a 603.6e 603.7d 603.7e 603.7f 603.7g 603.7h 603.8 603.11 608.3g
- **K06-Resolution** W0 (13): 118.12a 121.3a 608.1 608.2e 608.2f 609.2 609.4 609.4a 700.3 700.3a 700.3b 700.3c 700.3d; W1 (10): 608.2i 608.2j 608.2k 608.3e 610.3 610.3a 610.3b 610.3c 610.3d 610.5
- **K07-LayersChars** W0 (15): 105.3 110.5c 113.6a 122.1a 202.2f 210.1 306.5 306.5a 310.4a 400.7a 603.6b 611.2c 611.3c 613.10 613.11; W1 (42): 110.3 110.4 113.2c 113.10a 113.10c 113.11 113.12 122.1j 202.2e 205.3c 208.2 208.2a 208.2b 208.3a 208.4 208.4a 208.4b 208.5 302.4c 305.5 305.7 400.7b 604.2 604.3a 604.7 611.2e 611.2f 613.3 613.4c 613.7d 613.7n 613.8a 613.8c 701.10a 701.10b 701.10c 701.11a 701.11b 701.11c 702.73a 702.100c 702.114a
- **K08-TextNames** W1 (34): 201.2a 201.2c 201.3 201.3a 201.4 201.4a 201.4b 201.4c 201.4d 201.4e 201.4f 201.4g 201.5 201.5a 201.5b 201.5c 205.3e 612.1 612.2a 612.3 612.4 612.5 612.6 612.7 612.8 612.10 701.12h 709.4a 710.5 712.16 713.9 716.5 721.5 723.5
- **K09-ReplacePrevent** W1 (54): 106.6a 106.12b 119.7 119.8 119.10 120.4a 120.4b 120.4d 120.7 120.10 121.2a 121.6b 121.6c 121.7 400.7c 609.7 609.7a 609.7c 614.3 614.8 614.9 614.10b 614.11a 614.11b 614.15 614.16 614.17 614.17b 614.17c 615.1 615.1a 615.2 615.3 615.5 615.7 615.8 615.9 615.10 615.11 615.12a 615.13 616.1g 701.7b 701.8b 701.8c 701.10g 701.19a 701.19b 701.19c 701.55c 702.64a 702.64b 702.64c 702.89a
- **K10-ZonesHidden** W0 (12): 111.8 122.2 307.4 400.4 400.6 402.2 403.2 405.4 701.9b 701.13a 701.17d 701.20a; W1 (35): 108.3b 121.8 121.9 400.7d 400.7k 400.8 400.9 400.10 400.11b 401.5 401.6 401.7 404.2 404.3 406.3b 407.2 407.4 603.2f 701.9c 701.18c 701.20d 701.23c 701.23d 701.23e 701.23f 701.23g 701.23h 701.23i 701.23j 701.24b 701.24c 701.24d 701.24e 701.24f 701.24g
- **K11-CopyTokens** W1 (43): 111.4 111.10 111.11 112.1a 112.1b 112.2a 200.3 607.1d 607.5 613.2 613.2a 613.2c 700.2g 702.103c 702.128b 702.165b 702.165c 702.165d 707.2a 707.2c 707.4 707.6 707.7 707.8 707.8a 707.9 707.9b 707.9c 707.9d 707.9e 707.9f 707.9g 707.10b 707.10f 707.11 707.12 707.12a 707.13 707.14 708.10 709.3c 719.3c 723.3d
- **K12-FaceDown** W2 (30): 303.4k 601.3f 614.1e 701.40b 701.40c 701.40d 701.40g 701.58b 701.58c 701.58d 701.58g 701.62b 702.37a 702.37b 702.37f 702.168a 702.168b 702.168c 702.168d 702.168e 708.3 708.5 708.6 708.7 708.11 708.12 712.12 712.12a 712.13 712.14
- **K13-CardFaces** W0 (15): 116.2m 709.5 709.5a 709.5b 709.5c 709.5d 709.5e 709.5f 709.5g 709.5h 709.5i 709.5j 723.3a 723.3b 723.3c; W1 (48): 202.3a 202.3c 202.3d 607.1b 701.27f 701.27g 701.27i 701.27j 701.28b 701.28f 701.28g 701.28h 701.53b 702.102b 702.102c 702.102d 702.127a 702.145e 702.160a 709.4c 710.1b 710.1c 710.2 710.4 712.6 712.6a 712.6b 712.6c 712.6d 712.7 712.8a 712.8c 712.10 712.11 712.11b 716.2a 716.2c 716.3d 716.4 719.3a 719.4 719.5 721.2a 721.2c 721.3d 723.2a 723.2c 732.1a
- **K14-MeldMerge** W1 (46): 608.3d 701.42a 701.42b 701.42c 702.140a 702.140b 702.140c 702.140d 702.140e 702.140f 713.1a 713.1b 713.1c 713.5 713.5a 713.5b 713.5c 713.6 713.7 713.8 713.8a 713.8b 713.8c 713.8d 713.8e 731.1 731.2 731.2a 731.2b 731.2c 731.2d 731.2e 731.2f 731.2g 731.2h 731.2i 731.2j 731.3 731.3a 731.3b 731.3c 731.3d 731.3e 903.3b 903.3c 903.9c
- **K15-CounterKinds** W3 (46): 107.8 107.8a 107.8b 107.15 107.16 303.5 303.6 505.4 702.87c 702.155a 702.155b 702.155c 702.158a 702.184c 703.4f 703.4g 704.5s 704.5u 711.2 711.2a 711.4 711.6 711.7 715.1a 715.2 715.2a 715.2b 715.2c 715.2d 715.2e 715.3 715.3a 715.3b 715.3c 715.4 717.2 717.2c 717.3 720.3 720.3a 720.3c 722.2 722.2a 722.2b 722.2c 722.4
- **K16-Battles** W0 (2): 310.8 704.5w; W1 (14): 310.9 310.9c 310.9e 310.9f 310.9g 310.10 310.12 310.12a 310.12b 506.3g 506.4e 508.1b 704.5x 704.5y
- **K17-Dungeons** W3 (11): 309.2 309.2b 309.2c 309.2d 309.4 309.6 701.49a 701.49b 701.49c 701.49d 704.5t
- **K18-Attach** W0 (11): 301.5 301.5a 301.5f 301.6 303.4b 303.4i 303.4m 604.4 701.3d 702.5a 702.5d; W2 (7): 301.7 702.6c 702.6d 702.6e 702.65a 702.65b 702.151a
- **K19-DamageKw** W0 (3): 702.1d 702.8b 702.16i; W1 (13): 702.2d 702.2e 702.14d 702.15c 702.15d 702.15e 702.16k 702.16n 702.16p 702.80b 702.80c 702.90d 702.90e; W2 (3): 702.61a 702.61b 702.61c
- **K20-Phasing** W3 (9): 502.1 610.4 610.4a 610.4b 610.4c 610.4d 702.26e 702.26i 702.26p
- **K21-TriggerKw** W3 (77): 702.21b 702.23a 702.23b 702.24a 702.24b 702.25a 702.30a 702.32a 702.39a 702.40a 702.40b 702.43a 702.43b 702.45a 702.50a 702.50b 702.55a 702.55b 702.55c 702.58b 702.59a 702.60b 702.63b 702.63c 702.68a 702.69a 702.69b 702.70a 702.72a 702.72b 702.72c 702.75a 702.79a 702.83a 702.83b 702.86a 702.91a 702.92a 702.93a 702.94a 702.94b 702.95a 702.95b 702.95c 702.95d 702.95e 702.99a 702.99b 702.99c 702.100a 702.100b 702.101a 702.105a 702.108a 702.110a 702.110b 702.112a 702.112c 702.116a 702.121a 702.122e 702.123a 702.134a 702.134c 702.135a 702.144a 702.147a 702.149a 702.149c 702.154a 702.154b 702.154c 702.154d 702.165a 702.182a 702.189b 702.192a
- **K22-CostKw** W2 (82): 116.2f 116.2h 116.2k 701.59c 702.33g 702.35a 702.35b 702.35c 702.42a 702.42b 702.47a 702.47b 702.47c 702.47d 702.47e 702.48a 702.48b 702.48c 702.51c 702.51d 702.56a 702.56b 702.62a 702.62c 702.62d 702.66b 702.66c 702.74a 702.76a 702.78a 702.78b 702.88a 702.88b 702.88c 702.96a 702.96c 702.103a 702.103b 702.103d 702.103e 702.103f 702.103g 702.109a 702.113a 702.113b 702.117a 702.119b 702.120a 702.126a 702.126b 702.126c 702.137a 702.143c 702.143e 702.152a 702.153b 702.157b 702.166a 702.166c 702.166d 702.170b 702.170e 702.170f 702.173a 702.174b 702.174e 702.174f 702.174h 702.174i 702.174k 702.174m 702.175b 702.185b 702.185c 702.187a 702.187b 702.187c 702.188a 702.190a 702.194a 702.194b 702.194c
- **K23-ActivatedKw** W0 (5): 702.29b 702.29e 702.29f 702.53b 702.77b; W2 (18): 702.29c 702.29d 702.49a 702.49b 702.49c 702.57a 702.57b 702.84a 702.97a 702.122d 702.128a 702.129a 702.141a 702.142a 702.142b 702.167a 702.167b 702.167c
- **K24-EntryMods** W0 (19): 113.6h 113.6i 122.6a 702.38a 702.38b 702.44a 702.44b 702.44c 702.54a 702.54b 702.54c 702.82a 702.82b 702.82c 702.104a 702.104b 702.136a 702.136b 702.138c; W1 (10): 614.12a 614.12b 614.12c 614.13 614.13a 614.13b 614.17d 616.1b 616.1c 616.1d
- **K25-KwActions** W0 (44): 701.10d 701.10e 701.10f 701.12a 701.12b 701.12c 701.12d 701.12e 701.12f 701.12g 701.14a 701.34a 701.37a 701.37c 701.38a 701.38b 701.38c 701.38d 701.39a 701.44a 701.44b 701.44c 701.44d 701.46a 701.47a 701.47b 701.47c 701.48a 701.50c 701.50d 701.50f 701.54a 701.54b 701.54c 701.54d 701.54e 701.56a 701.57c 701.65b 701.66b 701.67c 701.68d 701.72b 701.72c; W1 (13): 701.22a 701.22b 701.22c 701.22d 701.25a 701.25b 701.25c 701.25d 701.29a 701.30a 701.30b 701.30c 701.30d; W3 (5): 701.35a 701.43a 701.43b 701.43c 701.43d
- **K26-PlayerDesig** W3 (23): 122.1i 702.131a 702.131b 702.131d 702.178b 702.179b 702.179e 702.179f 702.195a 702.195b 702.195c 726.1 726.2 726.3 726.4 726.5 727.1 727.2 727.3 727.4 727.5 729.1 729.1a
- **K27-Qualities** W0 (7): 700.4 700.7 700.10 700.11 700.13 700.14 700.17; W1 (15): 105.5 305.6 305.8 700.5 700.5a 700.6 700.8 700.8a 700.8b 700.8c 700.8d 700.9 700.12 700.12a 700.16
- **K28-PlayerControl** W5 (13): 724.1 724.1a 724.1b 724.2 724.3 724.4 724.5 724.5a 724.5b 724.6 724.7 724.8 724.9
- **K29-EndTurnRestart** W3 (16): 500.5a 725.1 725.1a 725.1b 725.1c 725.1d 725.1e 725.1f 725.2 725.2a 725.2b 725.2c 725.2d 725.2e 725.2f 725.2g; W4 (27): 104.6 728.1 728.1a 728.2 728.3 728.4 728.5 728.5a 728.6 728.7 730.1 730.1a 730.1b 730.2 730.2a 730.2b 730.2c 730.3 730.4 730.4a 730.4b 730.5 730.5a 730.5b 730.5c 730.6 801.17
- **K30-TeamsSharedTurns** W5 (64): 102.3 102.4 103.1a 103.5d 103.6c 103.8b 104.4g 104.4h 117.6 119.4a 121.2d 502.2a 506.2b 701.34b 804.1 804.2 805.1 805.2 805.4 805.4a 805.4b 805.4c 805.4d 805.5 805.5a 805.5b 805.6 805.6a 805.7 805.8 805.9 805.10 805.10c 805.10d 805.10e 805.10f 807.1 807.4 807.4a 807.4b 807.4c 807.4d 807.4g 807.4i 807.4j 807.5 807.5a 807.5b 809.1 809.5c 809.6 810.2 810.6 810.9c 810.9d 810.9e 810.9f 810.9g 810.9h 810.10a 810.10b 810.10c 810.10d 811.1
- **K31-RangeAttackOpts** W5 (31): 104.3h 104.4e 104.4f 506.2a 507.1 508.5a 508.7d 508.7e 703.4h 801.2c 801.5 801.5b 801.5c 801.7 801.7a 801.8 801.9 801.10 801.11 801.12 801.13 801.13a 801.13b 801.14 801.15 801.16 802.2a 802.3a 802.4 802.4b 802.5
- **K32-LeaveGame** W5 (23): 104.3f 104.5 405.6h 702.26n 702.106e 702.143f 800.4c 800.4d 800.4f 800.4g 800.4h 800.4i 800.4j 800.4m 800.4n 800.4p 807.4e 807.4f 807.4h 901.10 901.10a 901.10b 901.14b
- **K33-Commander** W4 (12): 103.2c 103.4d 702.49d 702.124e 702.139d 704.6d 903.3d 903.3e 903.4f 903.11 903.11a 903.12h
- **K34-PlanechaseArchenemy** W4 (59): 103.1b 103.4e 103.7 107.11 107.12 109.2d 109.4d 109.4f 116.2i 205.4h 311.4 311.5 311.6 311.7 312.4 312.5 312.6 312.7 314.4 314.5 314.6 314.7 505.3 613.7h 701.31a 701.31b 701.31c 701.31d 701.32a 701.32b 701.32c 701.33a 701.33b 703.4e 704.6e 704.6f 706.7 901.4 901.6 901.7 901.7a 901.8 901.9 901.9a 901.9b 901.9c 901.9d 901.11 901.11a 901.11b 901.11c 904.4 904.7 904.8 904.9 904.10 904.11 904.13b 904.13c; W5 (9): 108.3a 801.18 901.12b 901.12c 901.12d 901.13 901.14 901.15b 901.15c
- **K35-VanguardConspiracy** W4 (24): 103.2e 103.5a 109.4e 109.4g 116.2j 119.1b 313.4 313.5 313.6 313.7 315.5b 315.6 315.7 613.7i 613.7j 702.106a 702.106c 702.106d 702.106f 902.5b 902.6 902.7 905.4a 905.5
- **K36-Pregame** W4 (24): 103.1c 103.2 103.2a 103.2b 103.3a 103.4a 103.5b 103.5c 103.6 103.6a 103.6b 116.2g 119.1a 401.1 702.139a 702.139b 702.139c 800.6 800.7 805.3 805.3a 805.3b 808.4 809.4
- **K37-StickersAttractions** W4 (41): 103.2d 107.17 123.1 123.2c 123.3 123.3a 123.3b 123.3c 123.3d 123.4 123.5 123.5a 123.5b 123.5c 123.6 123.6a 123.6b 123.6c 123.6d 123.6e 123.7 123.7a 123.8 123.8a 123.9 400.7m 505.5 612.9 613.7k 701.51a 701.51b 701.51c 702.33h 702.159b 718.1 718.2 718.3 718.4 718.5 718.6 718.6a
- **K38-Targets** W0 (4): 115.2 115.4 115.6 115.10a; W2 (17): 115.7 115.7a 115.7b 115.7c 115.7d 115.7e 115.7f 115.8 115.9 115.9a 115.9b 115.9c 700.2f 702.96b 707.10c 707.10d 707.10e
- **K39-DiceCoins** W0 (12): 705.2 705.3 706.2 706.2a 706.2b 706.3b 706.3c 706.4 706.5 706.6 706.8 706.8c
- **K40-SBACounters** W0 (5): 122.3 122.4 122.8 122.9 704.5h
- **K43-Linked** W0 (17): 406.6 607.1a 607.1c 607.2b 607.2c 607.2e 607.2f 607.2g 607.2h 607.2i 607.2j 607.2k 607.2m 607.2n 607.2p 607.2q 614.14

## W1 engine edit: verified pieces (W1 worker, 2026-12-10)
Inventory from clusters.tsv wave 1 (449 rows) + ledger notes, each claim grepped against the machine
(Game*/SBAP*/DmgLoop/DmgResult/Replace/Layers/Events/Hook*/FaceStep/TeamRun).

DROPPED, already on the machine (rows go to leaf proofs, no hub edit):
- name choice (K08 201.4x, 709.4a ... 723.5): `EffI.choose pl k imp d n feas opts` + `Game.picks` is a chosen value with
  a feasibility gate; no `Game.nameCh` needed.
- search / shuffle (K10 701.23x/701.24x): `EffI.first q z` (search-to-zone), `EffI.bottom pl q` with `Game.rnd` (ZoneAll.wholeLib).
- prevention/replacement read from the game (K09 609.7, 615.1/1a/2, 702.64): `RCtx.reps : Game → Perm → List (Rep Prim)` +
  616.1 `replace` with `pick` in the combat-damage path (GameValidStackP7 dmg fold, primRD). Missing is only the write-back.
- "until" return (K06 610.3x): `EffI.delay` with `DOpt.ref` (603.7c object it refers to) + `EffI.bind` (new id).
- text-changing store `Game.txt`, face choice `Game.faceCh`, face set on the stack (moveStackObj applies entO/nrmP).
- normal set when going stack -> other zone: present (entO in moveStackObj). Missing only on battlefield -> zone (moveBf).

IMPLEMENTED in the one W1 hub pass:
| piece | hub file | rows it unlocks |
|---|---|---|
| H1 timestamp on zone entry (ts := new id) in moveBf, firstTo, moveStackObj | GameMove, GameCards, GameValidStackP3 | 613.7d, 400.7 (K07) |
| H2 leaving the battlefield: normal characteristics (nrmP) and copy undone (GO.cvo restored, 400.7/707) | Game (GO.cvo), GameMove | K13 712.6a/719.4/716.x off-battlefield rows; K11 copy rows (copy = leaf EffI.gen writing copiable values with wear, cvo saved) |
| H3 last known information: Game.lki written by moveBf, read by srcOf when the source is gone | Game, GameMove, DmgResult | K19 702.2e 702.15c 702.80b 702.90d (+e rows) |
| H4 replacement/prevention write-back: Game.repW (ext-only) applied after the 616.1 loop in primRD, trace = Replace.replTrace | Game, Replace, DmgLoop | K09 shield depletion 615.7/615.8/615.10/615.11, 702.64b, 615.5 |
| H5 regeneration shield: Game.regen read by the effect destroy (destroyZ) | Game, GameValidP3 | K09 701.19a 614.8 701.8c 702.89a (effect destroy) |
| H6 EffI.arrange (library reorder to top/bottom in a chosen order, no zone change) | GameValidP2/P3 + invariant cases | K10 401.7, K25 701.22a 701.25a 701.29a 701.30a |

NOT DONE in this pass (reason):
- GO.parts (meld/merge, split halves): splitting one object into n cards on leaving changes `fresh + 1` in every mover
  theorem; needs its own pass (K14 46, K13 709.5x).
- 704.5x/704.5y: the protector map is `CS.prot` (combat state), SBAs run on `Game`; needs prot moved into Game (K16).
- Qual codes (K27): Qual.hits uses all 8 residues of q % 8; widening re-encodes every existing quality theorem.
- prevention/replacement for non-combat (effect) damage: EffI.run `.prims` has no RCtx; needs reps stored in Game.
- SBA-destruction regeneration (704.5g): SB.step is per-object on the bf view; regen there needs a game write.

W1 result (2026-12-11): hub pass H1-H6 built in one rebuild loop, full trusted gate ok (809 targets, 399 s), audit-imports 0; leaf modules CovW1_K07 (613.7d), CovW1_K13 (712.6a 710.2
719.4; 710.4 partial), CovW1_K09 (701.19a 614.8 701.8c 615.7; 701.19c partial), CovW1_K25 (701.22a 701.29a),
CovW1_K11 (613.2a 613.2c 707.2a 707.2c 707.4 707.8 707.9 707.9b 707.9c 701.54b), CovW1_K10 (701.23d), CovW1_K16 (704.5v
re-credit). Every other wave-1 row carries a "W1 open: ..." reason in ledger.tsv naming the missing piece (W6 input).
Existing theorems that needed a new hypothesis (no regeneration shields in the game, `hr`): DestroyLoop.destroy_shield/
destroy_moves/destroy_finality, ExileInstead.destroy_exiled/shield_first/finality_after/replZ_destroy; restated with the
write-back: DmgLoop.rd_prevented, ReplaceNull.nonnull_same. LKI (H3) is kept and read by srcOf, but no W1 row credits it:
effect damage (EffI.prims) applies no source keyword results, so 702.2e/15c/80b/90d need that piece first (W6).

## W1b (2026-12-11): second combined hub pass + leaves
Built in one rebuild: B1 GO.partOf (components of melded/merged permanents in zone .phased; the SBA
round moves each to the zone its permanent went to, SB.G.partDest read from the permanent's zone
event); B3 regeneration in the SBA round (SB.G.turn, Gm.regenSBA, measure Gm.m counts shields and
pending components); B6 Qual.hits code 0 with q/8 >= 1 = Qual.x (no existing code re-encoded).
Leaves CovW1b_K06/K08/K10/K11/K14/K25/K27. Ledger 1066 -> 1129. Full trusted gate ok (816 targets, 481 s), audit 0.
Not built, with the obstacle hit:
- B2 effect damage keywords: EffI.run .prims folds GameEff.prim; switching to DmgLoop.primD needs a
  primD version of 37 prim_X/runPrims_X invariant lemmas in 19 modules.
- B4 ETB replacement ordering: entry hooks are fixed functions in entO/entS (15 modules unfold entO;
  entO_ctrl/id/attached feed Seats/Ctl/Valid); a control-changing 616.1b replacement needs a hypothesis
  in each.
- B5 protector: CS.prot is combat state (CardTypesP3 states apply0 .protect = identity on the game);
  an SBA reassignment has no weight in Gm.m/SB.w.
- B1 limits: mutate resolution (finishSpell ent hook frame EntOnly forbids moving the spell into the
  component zone); components move one SBA round after the permanent (713.8a-e, 731.3a-e same-event
  rules open); token status of a merged permanent (EffI.gen Kept fixes token).
- K07 52 rows not folded: P/T is GameLayers.refresh over WG.pt (7b only); 7c/dependency/CDA need a
  layer store read by WG.pt and an Layers.order dependency relation.

## W1c obstacles (2026-12-11): tally of the open wave-1 rows by obstacle note
At the start (365 rows: 341 open + 24 partial; ledger.tsv joined with clusters.tsv wave 1, classified by
the note text with awk, first match wins; B-numbers = this brief's items):
| obstacle | rows |
|---|---|
| O other specific (W6) | 54 |
| B1 layer 7 store + 613.8 | 53 |
| P split halves / card parts | 34 |
| B3 components / meld-merge | 25 |
| B2 effect damage path | 24 |
| K copy/token data | 23 |
| E expressible, not written | 20 |
| R restate/credit on machine | 19 |
| B5 entry replacement / control on entry | 19 |
| B4 battle protector on Game | 14 |
| N card-name domain | 13 |
| T transform/face actions | 11 |
| Y can't-event list | 10 |
| Q quality codes | 9 |
| V missing event kind | 8 |
| C cast path / mana (W2) | 8 |
| D draw replacement sequence | 7 |
| X text-change readers | 5 |
| B6 mutate resolution | 5 |
| I keyword instance counts | 3 |
| L linked abilities | 1 |

## W1c (2026-12-11): third combined pass (engine pieces B1-B6) + leaves; ledger 1129 -> 1166
Built (one hub rebuild for the hub items; the rest are leaves over existing extension points):
- B1 K07 layer-7 store: CR/LayerStore (ext tag 41 rows [obj, kind set/modify/switch, a, b, ts, end]);
  `ptStore base sab` = PTDepend.ptD (7a-7d, counters in 7c, 613.6 locking, 613.8 dependency re-evaluated)
  over the live rows + Game.pteffs, read from the current game; idempotent for every sab (a legal WG.pt,
  `wgStore`); effects modE/setE/switchE/doubleE/tripleE are EffI.gen rows; "until end of turn" ends at
  the cleanup by the Game.cleanups stamp (no cleanup edit). Leaf CovW1c_K07.
- B2 effect damage through the keyword-aware path: CR/EffDmg. NO invariant lemma needed a new version:
  `dmgKE`/`dmgPlKE`/`primE`/`dmgRE` are composites of look/seq/gen/prims whose run IS DmgLoop.primD /
  primRD (dmgKE_eq, dmgPlKE_eq, primE_eq, dmgRE_eq); source read anywhere, else Game.lki (srcK);
  replacement/prevention `rs : Game -> reps` read from the game, write-back via wbG. Leaf CovW1c_K19.
- B3 components in the same step: CovW1c_K14b.leaveParts (permanent + every component in ONE effect,
  leaveParts_all: none left in the component zone). NOT changed: moveBf itself and the SBA path (a
  permanent destroyed by an SBA still sends its components one round later); a moveBf rewrite touches
  47 modules / 54 unfold sites with exact fresh+1 / single-event statements, and the SBA same-round
  version needs the dying permanent's dz/regeneration in the SB view (G has Perm only).
- B4 battle protector: GameValidStackP7.protNow (designated protector while valid, else the controller's
  choice now) read by defOf (attack legality, defending player, blkDef). Restructure instead of a
  measure change: reassignment is a function of the game, so no SBA round and no Gm.m term; the
  graveyard case stays SB.dies/hasOpp. Leaf CovW1c_K16.
- B5 control-changing entry replacement: Game.entC + Game.entCtl in moveStackObj (616.1b first; entO/entS
  keep ctrl); SeatOKP2.leaveStack_seats generalised (entry controller = usual or an existing object's
  controller, so Seats needs no players-length invariant). Leaf CovW1c_K24.
- B6 mutate: no hook widening needed on the loop's path: the spell's effect marks the stack object as a
  component (GO.partOf, EffI.gen) and takes the target's characteristics (on top), destination .phased;
  moveStackObj keeps partOf. Leaf CovW1c_K14.
- Leaves for expressible rows: CovW1c_K25 (surveil, explore incl. LKI, shuffle keeping found cards out,
  scry 0).
Existing theorems given a new hypothesis (no control-changing entry replacement, g.entC = none):
CardTypesP2.resolve_sick_ctrl, SpellResolveLoop.perm_under_controller, SplitR101a2.enters_typed +
creature/enchantment/planeswalker/battle_resolves; AttackTargets.battle_attackable (protOK). Restated:
AttackTargets.own_battle, CardTypesP1.battle_protector_not_attacker (protNow), CounterLoop.moveStack_obj,
CovR96a/CovR96b off-stack records, SpellChars.entered, KwEntHook/HookResolveP3/KwGraft/KwUnleash/
KwVanishing entry records (entCtl).
Stated approximations (W1c): protNow picks the first appropriate player in seat order (the controller's choice is not an input) and does not check 704.5x's "no creature is attacking it" condition; LayerStore gives Game.pteffs rows timestamp 0 (they apply before the store's own 7b rows); value theorems of CovW1c_K07 assume no static P/T abilities (sab = none, so ptD = ptK); mergeP keeps id, controller, damage, counters, tapped, attachment, timestamp, designations and takes every other field from the top card (abilities of the lower cards are not unioned by mergeP).
Rows proved per cluster: K07 9, K19 8, K16 6, K25 5, K09 3, K10 3, K14 2, K24 1 (= 37; CovW1c_K10 added after the first gate: shuffle_anyway, shuffle_one_top, surveil_extra).
Open wave-1 rows after W1c (328; table counted at 331 before the 3 CovW1c_K10 rows, all three from "E expressible"), by obstacle (W1c notes first, else the old classifier):
| obstacle | rows |
|---|---|
| O other specific (W6) | 54 |
| B1 layers beyond the P/T store (colour/type/ability layers, CDAs, rekeying, readers) | 52 |
| P split halves / card parts | 34 |
| K copy/token data | 23 |
| B3 meld/merge: order choice, face-down/flip/DFC components, commander, replacement on all components | 22 |
| B5 entry: other entry replacements (copy/face/choices/zone changes inside entry) | 18 |
| R restate/credit on machine | 17 |
| E expressible, not written | 16 |
| N card-name domain | 13 |
| T transform/face actions | 11 |
| Y can't-event list | 10 |
| Q quality codes | 9 |
| V missing event kind | 8 |
| C cast path / mana (W2) | 8 |
| D draw replacement sequence | 7 |
| B2 damage: redirection, simultaneity, life-gain replacement, leaves not written | 7 |
| X text-change readers | 5 |
| B6 mutate: cast-side, target-dependent destination, event, rekeying | 5 |
| B1 layer 7 store + 613.8 | 4 |
| I keyword instance counts | 3 |
| B4 battles: remaining combat/definitional rows | 3 |
| L linked abilities | 1 |
| B3 components / meld-merge | 1 |

## W2 engine edit: verified pieces (W2 worker, 2026-12-11): cast pipeline, 301 wave-2 rows
Inventory: every wave-2 row's full CR text read (clusters.tsv wave 2 joined with CompRules), each "missing"
claim grepped against the machine. Pieces grouped by the shared change; three hub rebuilds (W2, W2b, W2c:
the brief asked for one; W2b/W2c were added after W2 went green because the remaining verified pieces were
cheap enough to build the same session rather than leave to W6; disclosed).

DROPPED, already on the machine (rows proved as leaves on it, no hub edit):
- cost keywords as card data: Rules.alts/altOK (alternative costs with game conditions: spectacle, freerunning),
  Rules.adds + FC.kicks + effMX (optional additional costs and the abilities linked to them: kicker, bargain,
  gift promise, teamwork, collect evidence, 607.2i), ckTable alt kinds (overload, awaken, bestow, evoke, dash,
  blitz, ...), Rules.xsac/xexi/xret (cast cost parts: offering's sacrifice), Rules.cred/credC/credA (118.7
  reductions), FreeCast (cast without paying the mana cost: suspend's and rebound's casts), exSA (plot, foretell).
- modes: choiceOK (mode exists, target count per mode, targets legal) = 700.2a/700.2c.
- the hand activation path (R30 handAct, discard-this-card): cycling/typecycling/transmute/reinforce rows.
- face-up special action FIn.up with Rules.mayUp/upCost (manifest, cloak, morph, disguise procedures).
- EffI.choose (608.2d) = "unless" (118.12a).

BUILT:
| piece | hub file | rows it unlocks |
|---|---|---|
| W2 G1 ONE mode/cost coupling gate `Rules.mOK nm md alt adds` + split second `ssOn` in the cast input's last check `castGate` | GameValidP3 (Rules), GameValidAllP4 (castC) | 700.2h/2d/2i, 107.18, 702.33g, 702.42a, 702.120a, 702.96b, 702.113b, 702.166d, 702.174m, 702.194c, 702.61a (cast side), K22c variants 702.96a/113a/103a |
| W2 G2 split second in `actBlocked` (.cast and non-mana .act moves) | GameValidAllP4 | 702.61a/b/c |
| W2 G3 type-derived timing in castC: `Rules.tyTime`, `flashO`, cost-conditional flash `flashIf` (`sorcW`) | GameValidP3, GameValidAllP4 | 300.2, 300.2b, 301.1, 302.1, 303.1, 304.1, 306.1, 308.1, 601.3c, 702.48a |
| W2 G4 exile special actions: timing kinds `Rules.exSAk` (`saTime`: plot own turn + empty stack, suspend = could begin to cast, foretell own turn) | GameValidP3, GameValidAllP4 | 116.2f, 116.2k, 702.170b |
| W2 G6 115.7 target overlay: `tgtC` reads ext 52 rows [spell, position, kind, id] (`retgtL`) | GameValidAllP4 | 115.7, 115.7a-f, 115.8, 700.2f |
| W2 G8 X/mode row at cast: ext 55 [spell id, X, mode] via `xR` (castExt) | GameValidAllP4 | none yet (readers and persistence to resolution not written: 107.3e/m/n, 202.3e) |
| W2 G9 `upOK` refuses a face-down instant/sorcery card | GameValidAllP3 | 701.40g, 701.58g |
| W2b per-card timing windows `Rules.castWhen nm pos g` (castGate) and `Rules.actWhen o k pos g` (actBlocked) | GameValidP3, GameValidAllP4 | 506.8a/b/c/g, 702.142a/b |
| W2c graveyard / hand-keeping activation `Ab.zk` (`findHG`, `zoneOK`, `selfCost`) | GameActivate (+ GameValidStackP2/P4, TeamRun, KwHandAct, AbilityWords) | 113.6b, 113.6j, 702.84a, 702.97a, 702.128a, 702.129a, 702.141a, 702.49a, 702.57a |
| W2c unpayable mana cost `Rules.noMC` (castGate, with the alternative/free/face-down exception) | GameValidP3, GameValidAllP4 | 118.6, 118.6a, 202.1b |
| W2c exile special action results `saK`: suspend gives no later cast permission, foretell exiles face down (Game.dpile/dlook) | GameValidAllP4 (+ Lib.fcstep_rel hsa, 8 users) | 116.2h |

Existing theorems given a new hypothesis or restated (all re-proved in the same rebuilds):
- split second / ability windows (W2 G2, W2b): ActLimit.blocked_iff, unlimited_free, loy_first (+ `ssOn g = false`,
  `R.actWhen o k pos g = true`), ActLimit.blocked_same_obj (+ the same two as equalities between the states),
  CovR93.loyalty_iff_symbol, no_symbol_not_loyalty (+ both).
- exile special action kinds (W2 G4, W2c saK): SpecialTiming.restricted_main/restricted_empty/unrestricted_any_time
  (+ `R.exSAk .. k = 0`; the accepted result is `saK .. (saG ..)`), KwExileSA.sa_not_own_turn (+ "kind is not 2":
  suspend may be taken on any turn), KwExileSA.sa_plot_timing (+ kind 0), KwExileSA.saRes restated (saTime, saK);
  Lib.fcstep_rel's hypothesis hsa now quantifies over the kind (saK); its 8 users (AnnRunP2, CtlRunP4,
  OutsideRunP3, DelsRunP3, EtgRunP3, PTFixed, TeamRun, WinDataFixed) take one more argument, proofs unchanged;
  HookKeepP7 (one `show`).
- 115.7 overlay (W2 G6): GameValidAllP6.tgtC_chosen (+ no ext 52 row names the spell).
- graveyard / hand-keeping activation (W2c): KwHandAct.hand_run, hand_needs_disc, hand_perm_cost_refused (+ `a.zk = 0`),
  KwHandAct.hand_not_held (+ no graveyard card with that id owned by the player), AbilityWords.act_controller_is_activator
  restated (the card is found in the hand OR the graveyard: findHG); handAct_cases now has `selfCost a ...` for
  `discSelf ...` (users: GameValidStackP2 selfCost_parts, GameValidStackP4 selfCost_back, TeamRun selfCost_tk new;
  the others unchanged).
- the cast gate's extra conjunct shifted two positional proofs (KwR100b.cast_records, TargetRule, FreeCast.castC_checks:
  statements unchanged).

NOT BUILT (with the obstacle hit or the reason):
- symbol kinds in mana production and hybrid payment (106.8-106.11, 107.4e, 118.13x; 21 rows with pool effects):
  MAb.out and Cost carry no symbols; activateMana/payS feed ~30 Keeps/invariant lemmas (activateMana_keeps 1.64M
  heartbeats); not attempted this session (W6 hub item: `Sym` kind on production + payer choice row).
- X readers (107.3c/e/m/n, 202.3e): the [spell, X, mode] row is written at cast (ext 55), but no lemma shows ext rows
  survive fcAct (cast move + rounds) to resolution; without it a reader theorem would assume its conclusion.
- per-instance keyword payments ("any number of times": replicate, squad): costChoiceOK requires adds.Nodup.
- choices by another player (601.7x, 602.3x, 700.2e): FIn inputs have no chooser seat.
- 506.8d-f: step beginnings are not in Game.evs (begT gives the begin event to trigger collection only).
- splice (702.47a-e): Rules.adds is keyed by the cast card's name; costs offered by other cards in hand need adds
  read from the game.
- bestowed status (702.103b/d-g), "as turned face up" hook in upG (614.1e, 708.11, 702.37b, 303.4k).

Leaves: CovW2_K22, K22b, K22c, K22d, K22e, K03, K03b, K03c, K12, K12b, K23, K38, K06, W1, W1b-W1e (warm-up), CovW2b_K03,
CovW2c_K23, CovW2c_K04, CovW2c_K22. Stated approximations: the `.m (.cast)` move keeps the free card-data timing
(Rules.sorc); type-derived timing (tyTime) is on the castC input. Paid/unpaid text variants are two modes of the
card (odd = paid) coupled by Rules.mOK. 506.8 windows read the step code only (not which combat).

W2 result (2026-12-11): ledger behaviour proved 1166 -> 1280 (+114: 107 wave-2 rows and 7 warm-up wave-1 rows: 701.54e,
615.10, 702.14d, 702.16i, 701.23g, 310.9c, 113.6h). Wave-2 rows proved per cluster: K22 30, K03 25, K23 15, K12 13, K38 12, K04 7, K19 3, K06 1, K43 1.
Wave-2 rows left (194, each with a "W2 open"/"W2b obstacle"/"W2c open" note in ledger.tsv): missing piece named in
the note 129, expressible on the machine but no statement written 45, trigger part (W3) 12, definitional / holds by
construction 8. Warm-up (wave-1 "expressible"/"restate" rows, 33): 7 proved (CovW2_W1, W1b, W1c, W1d, W1e); the other 26
keep their W1/W1b/W1c notes (not attempted: time went to the three hub passes and the wave-2 leaves).

## W3 engine edit: verified pieces (W3 worker, 2026-12-11): triggers, turn, combat — 298 wave-3 rows + warm-up
Inventory: every wave-3 row's CR text read (clusters.tsv wave 3 joined with CompRules, joined lines), each
"missing" claim grepped against the machine (e.g. `grep endTurn|725.1` = 0, `atkCost|508.1g` = 0, `reselect|508.7` = 0,
`joinBlk|509.4` = 0; Perm.chapterPending is reset but never set by the loop; no EffI case phases a permanent;
Rules.wcost has no game argument; Event.ctr carries no counter kind; effects cannot read their entry's targets:
TargetMask only masks). Two hub rebuilds (W3, W3b), each green on the fast path; trusted sliced gate over 860
targets passed after W3b (04:15).

DROPPED, already on the machine (rows proved as leaves): triggered keywords as card data were possible (Rules.abil),
but only the table makes them follow LIVE keywords; the venture state (DungeonLoop, ext 24: 701.49a-c, 309.4); gpass
resolution (608.1); fcstep_settled (704.2, 704.3); the combat damage legality (fightAsg/CR.legal: 120.2a, 302.4a,
510.1d/e, 702.19a); airbend's event (701.65b); ext rows for designations (monarch, initiative, city's blessing).

BUILT:
| piece | hub file | rows it unlocks |
|---|---|---|
| W3 T1 triggered-keyword table `Game.kwT : List KT` (flag, zone, condition on GV view + object + parameter + event) read by the collector from LIVE kwP6, once per instance, controller trigCtl (108.4a), keys kwKey (odd, above cascKey) | Game, GameTrig (ktFires/tabFires in fires) | K21 43 rows, K15 chapters, K25/K43 |
| W3 T2 game-inherent trigger table `Game.gT` (no source, (controller, subject) per event), keys gtKey | Game, GameTrig (gtFires) | 726.2, 727.2 (part), 729.1, 122.1i |
| W3 T3 step-begin events logged in Game.evs (begT) | GameValidAllP1 | 506.8d-f, 503.2, 505.1b, 500.12; battle cry/melee/training "this combat" |
| W3 T4 lore-counter turn-based action at the precombat main (loreG, loreEvs, kwChapter) | GameValidAllP1 (entW0, entW) | 505.4, 703.4f, 715.3c, 715.2b/2c, 715.3, 107.15, 715.2 |
| W3 T5 "until" phase-outs not phased in by the untap step (ext 61 in comingIn) | Phasing | 610.4a (part) |
| W3b T6 entry hook keeps lore (entS) | Game | 715.3a/b, 702.155b (resolving Sagas; partial) |
| W3b T7 creatures put onto the battlefield blocking (Game.joinBlk, absorbB) | Game, GameValidStackP7/P8 | 509.4, 509.4a/b, 506.3e |
| W3b T8 reselecting what an attacker attacks (Game.reatk, absorbR, not during the check) | Game, GameValidStackP7/P8 | 508.7, 508.7a-c |
| W3b T9 trigger view GV carries player counters and the turn tag | Game | 729.1 rad |
| W3c T10 effect-level phasing: requests Game.phq carried out by the loop right after the effect (GameValidStackP4.phApply/phOne in sxoRun; phase out only from the battlefield, in only if phased out directly; phasedOut events) | Game, GameValidStackP4 (+P5/SeatOKP2 lemmas) | 610.4, 610.4b/c |
| W3d T11 the resolving ability's entry and its still-legal targets (Game.cur, written by effT0 via curSet before the effect; spells unchanged) | Game, GameValidStackP6 (+ relation lemma files) | 702.134a/c, 702.55a-c, 702.43a, 702.165a (part) |
Leaf-level "pieces" written on existing extension points: ActEv completion events (scry/surveil/explore/shuffle/blight/
earthbend/manifest dread/amass/connive), APNAP choice sequences (CovW3_K01), rad counters, monarch/initiative holders.

Existing theorems given a new hypothesis or restated (re-proved in the same rebuilds): KwR110b.fires_ctrl (+ `isKT w.ab
= false`: table triggers are controlled by trigCtl/the inherent row); CastGate.lost_no_trigger (RHS + tabFires);
TrigOnce.fires_eq, PhasedReaders.fires_split, Cascade.casc_in_fires, GameValidStackP2.fires_not_spell (shape with
tabFires); PhasingLoop.entW_other (more = loreEvs); TurnBasedLoop.untap_step/cleanup_acts (proof only); entS_frame (+
lore); CardTypesP2.NewObjE (lore excluded like tapped/plus); CovR95c.joins_unblocked (+ no joinBlk entry pending);
HookResolveP12.check_dfd (proof: reselection not taken in the check); CovW1_K25.scry_shape/scry_same_objects (scry ends
with its event); CovW1c_K25 surveil/explore theorems now about surveilCore/exploreCore (the event-logging actions are
surveilE/exploreE); KwEarthbend earth_* about earthbendCore; KwIncubate dread_* about dreadCore; KwSearchLoop.shuffleE and
KwActCounters.blightE log events (blightE takes the player). W3c: sxoRun_ind/sxoRun_pres take the h0 step with phApply,
Airbend.sxoRun_clears restated (tfApply (phApply ..)). W3d: GameValidStackP6.one_legal_resolves and
AuraResolve.resolves_if_legal restated (the effect runs on curSet .. for an ability, on the state itself for a spell).

NOT BUILT (designed; the obstacle met):
- ending the turn / the combat phase (725.1-725.2g, 500.5a; 16 rows): needs an FC-level step (exile the stack, drop
  the waiting list, the window, position to the end step / end of combat with stepDone so the normal advance enters
  cleanup / main2). fcstep is unfolded by 25 proofs in 14 modules and used in 34 simp sets; the TMove .check
  alternative breaks every check/window identity theorem (HookResolve*, TargetEvents, GameValidStackP4). Not attempted.
- (built as W3c) effect-level phasing; left: 610.4d (the second effects are delayed triggers, not simultaneous one-shot
  effects) and the "phased in by another effect" history of 610.4a.
- SBA reading the stack (704.5s/715.4 chapter pending, 704.5t/309.6 dungeon room pending) and state checks (603.8,
  ascend/storied statics 702.131b/d, 702.195a-c, 704.5u): Gm.applies/step see only Game.
- (built as W3d for abilities) effects reading their own entry; left: spells (the sneak/HookResolve chain states the spell
  resolution on the exact pre-effect state), delayed-trigger controllers (603.7d-g: the entry does not carry its
  controller), provoke's "block if able" requirement (702.39a).
- in-resolution payment (702.24a/b, 30a, 101a, 59a) and attack/block costs (508.1g-j, 509.1d-f, 701.43d, 702.154a-d):
  pools are in CS, EffI.run is Game -> Game; the declarations have no cost step.
- static ability grants of keywords/types (levelers, Classes, station, max speed: 14 rows): layer-6 entries come only
  from resolved effects (Game.kweffs) or designations.
- N copies per resolution (storm, gravestorm, demonstrate, epic, cipher, paradigm): effCC copies at most one spell.

Leaves: KwTrigGen, KwTrigRes, ActEv, CovW3_K21, K21b-h, K15, K15b, K26, K26b, K26c, K27, K02, K02b, K02c, K05, K20, K20b, K01,
K01b-d, K06, K25, K25b, W1a-e, W2a-c. HOLES W3-1..7.

W3 result (2026-12-11): ledger behaviour proved 1280 -> 1426 (+146: 130 wave-3 rows, 10 wave-1 and 6 wave-2 rows, 12 of them warm-up rows).
Wave-3 rows proved per cluster: K21 49, K02 24, K01 12, K26 12, K15 10, K25 8, K20 6, K17 4, K06 2, K05 1, K27 1, K43 1 (see ledger).
Wave-3 rows left (168), each with a "W3" note naming the missing piece or "definitional". Warm-up: 12 of 103 proved
(event-logging actions, proliferate, amass, discover, 611.2c, 602.4, 615.11) plus 4 other wave-1/2 rows (701.25c, 506.8d-f); the other 91 keep their W1/W2 notes (not
re-attempted: time went to the two hub passes and the wave-3 leaves).
