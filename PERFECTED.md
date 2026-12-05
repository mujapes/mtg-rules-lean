# Perfected rules with Lean backing (2026-12-05)
Each line: hole # — reworded rule — proof file (claims proved there).

- 2 — Dependency "what it applies to" is judged on the 613.6-locked set — Lock
- 12 — (open) loop draw: 104.4b vs 104.4f readings differ for uninvolved players; pick needed — LoopDraw
- 16 — Losing on draw counts real draw attempts (704.5b); 104.3c defers to it — Draw
- 17 — A simultaneous loss beats 104.2a's win — WinLose
- 20 — Negative-value exception covers every positive multiplication (and sets) — Negative
- 29 — One "lethal/excess damage" definition (120.4a, incl. deathtouch) used by 120.10 too — Excess
- 30 — DECIDED: An event a player can't perform can't be replaced (symmetric gain/lose) — LifeAsym
- 43 — On the battlefield only creatures have P/T; elsewhere P/T iff printed — PT
- 44 — A player with no turn yet: their creatures are summoning sick — Undef
- 45 — DECIDED: keep 303.4i (Aura never enters); asymmetry documented only — AttachEnter
- 49 — DECIDED: same-zone move is a no-op except exile/command (new object), per 400.8 — SameZone
- 57 — A creature attacking nothing may be blocked by its declared defending player — Consist
- 58 — No previous turn: day/night doesn't change — Undef
- 62 — Casting: choose the whole choice tuple, then validate each step against it — CastOrder
- 65 — State triggers are checked after every atomic event — StateTrig
- 71 — Card text compiles to an effect language (atomic actions with success, then, if-you-do); 608.2c replaced — Effect
- 73 — A tie picks nothing; that part of the effect does nothing — Ties
- 75 — Enter-time effects carry an explicit timing flag (as-enters / after), not the English verb — Verb
- 78 — Same-timestamp effects apply in text order; granted after printed — Layers
- 216 — Menace is checked on the whole block declaration — Menace
- 220/228 — Always reapply continuous effects before checking triggers (one rule in 603) — Recompute
- 222/243 — "Immediate" actions: after each event, before SBAs, APNAP order, one at a time — Immediate
- 223 — Reconfigure's "not a creature" is a layer-4 effect timestamped at attach — Reconfig
- 224 — Copied-from-printed abilities count as printed for backup — Backup
- 226/238/239 — Sourceless abilities: every source query answers "no match"; one rule in 113.8 — Sourceless
- 230 — SBA choices made in APNAP order, each seeing earlier choices — SbaChoice
- 231 — SBA loop terminates (measure) — Sba
- 232 — A roll is final after the whole instruction (incl. ignore); triggers see kept rolls — Roll
- 233 — Copy exceptions: 707.9f literal = A-then-B order; state an order explicitly — CopyExc
- 234 — Revealing a face-down permanent shows the printed card — FaceDown
- 236 — A replacement matching either melded card applies to both — Meld
- 240 — A merged permanent can transform iff some component can — Merge
- 241/242 — Loop = exact state repetition; plus a step cap for non-repeating endless play — Loop
- 244 — Effects depending on a loop member use the timestamp fallback — Depend

Formal pieces without a hole: Turn, Stack, Replace, Block, BlockReq (509.1c), Damage (510.1c), Strike (510.4), Protect (702.16).
