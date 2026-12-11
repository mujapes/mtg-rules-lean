# What our Lean proofs rely on, and what will grow (12-05 16:3x)

Measured: every CR file run separately with `-Dprofiler=true` (prof/run.sh), 96 s wall for 2729 lines, 23 files.

## Dependencies actually used
- Imports: only Lean's prelude **Init** + our own CR.* files. No Std, no Lean.* (Meta),
  no Mathlib, no Lake.
- Tactics: simp (304 uses), exact, unfold, rfl, rw, split (68), omega (62), cases,
  rcases/obtain, simp_all (29), induction, decide (18), by_cases. One termination_by.
  Never: grind, bv_decide, native_decide, aesop.
- List library from Init (mergeSort lemmas, filter/map/any/flatMap lemmas).

## Where the time goes (sum over all files)
| part | seconds | share | grows with |
|---|---|---|---|
| import (loading Init .oleans) | 58.6 | ~55% | number of files (constant per file, 1-6 s depending on load) |
| simp (+ simp tactic, congr thms) | 27.1 | ~25% | goal size × hypotheses × simp set: SUPERLINEAR (see below) |
| elaboration | 11.4 | ~11% | lines, roughly linear |
| kernel type checking | 6.2 | ~6% | proof term size, linear-ish |
| code generation (LCNF) | 5.1 | ~5% | number of defs, linear; not needed to check proofs |
| typeclass inference | 3.5 | 3% | linear |
| omega | 2.6 | 2% | number of facts in context; superlinear per call but small now |

Heaviest files: Replace (simp 10 s), SBA (simp 5.4 s), Game (simp 2.6 s).

## Superlinear risks as the rule set grows
1. **simp/simp_all on big records.** SBA.Perm grew to ~20 fields today; each `{o with ..}`
   and each extra disjunct in `dies` widens every goal. simp_all rewrites every
   hypothesis with every other: ~hyps² × term size. SBA's simp time already rose as
   704.5 rules were added. Full CR characteristics (613 layers, ~40 fields) will make
   this the dominant cost.
2. **split/cases on growing inductives and match chains.** Event and keyword types gain
   constructors; each split multiplies goals by constructor count; nested splits multiply.
3. **Import** is linear in file count, but it is already the largest single cost.
4. omega with many hypotheses in scope (simp_all leaves them): exponential worst case in
   Presburger, fine today (2.6 s).

## What to slim, in order (prediction)
1. Import cost: load Init once — check many files in ONE lean process (one umbrella
   module or a server-style checker), and/or slim Init's .olean set (slim-lean stage 2:
   Init/Grind, BVDecide, Std-style syntax we never use). Biggest, easiest win.
2. simp discipline (our side, no Lean change): opaque predicates with interface lemmas
   (as Game.lean does with SB.dies), `simp only [..]` instead of bare simp/simp_all in
   large-record files. Keeps per-proof cost flat as records grow.
3. Skip code generation when only checking proofs (~5%).
4. Lean internals (libleanshared size, Grind/Server removal) barely affect check time:
   fallback v2 showed no size change; time is elaboration, not library size.

## Measured 16:4x: one-process check
All 26 files concatenated, prelude loaded once: **19.9 s** vs 96 s file-by-file (5x). `make one`.
Needed: no duplicate names across files (Attack -> namespace CR.Atk; Block qualifies Decl.legal).
New files must be added to ORDER in the Makefile.

Code generation off (`noncomputable section` around the combined file, proofs only): warm runs 17.0 s -> 16.1 s (~6%), as predicted. Machine noise is large (one cold run 40 s); compare alternating runs. Now in `make one`.

## Per-declaration watch (`make slow`, 16:4x)
Top costs: structure declarations with many fields (GO 2.6 s, Un.P 2.4 s, WG 2.0 s, CS 1.8 s: auto-generated eqns/instances grow with field count), then counter/measure proofs in SBA/Game (~1-1.9 s each: simp over wide records), Untap phase_twice 2.5 s (split chains). Replace is spread (~1 s x5), no hotspot. Predicted growth: structure size + split chains; watch these with `make slow`.

## 12-05 17:4x check (user: practical speed-ups, prevent super-linear slow-down as rules grow)
`make one` 39 files 25 s. `make slow` top (prof/slow-1745.txt): no single hotspot; ~1-2.7 s items are
(a) structure/inductive declarations (Obj 2.4, CS 2.1, P 1.7, Event 1.7, GO 1.6, WG 1.5, Perm 1.0)
— cost grows with field/constructor count (auto eqns, projections, deriving instances);
(b) measure/permutation proofs (sched_perm 2.7, M_lt 1.4, dmg_comm 1.3) — simp over wide records.
Super-linear risks: every new Perm field slows every simp touching Perm (records x proofs);
every new Event/keyword constructor multiplies `split`/`cases` goals.
Practical plan (in order):
1. DONE one process (5x).
2. Keyword flags as ONE bitmask field (`kw : Nat`, bit k = keyword k, lemmas via testBit) instead
   of a Bool field per keyword (sick/vigil/haste just added 3): record stops growing; same layout
   the ARM64 engine uses (bit ops). Biggest guard against growth.
3. Drop `deriving Repr` (and DecidableEq where unused) on big records: declaration cost.
4. Interface lemmas + `simp only [..]` in Game* proofs; no bare simp_all over GO/Perm.
5. Track growth: keep dated `make slow` outputs in prof/; flag any item > 3 s or total > 2x.
6. Two parallel one-process chunks (legacy CR vs Game*), each loads Init once: ~2x on 8 cores.
7. Later: slim Init .olean set (import cost).
Sim note 17:4x: sim/Flow.lean 50 games x 300 moves, 0 rule violations (J1-J5); 3 games stayed in
turn 1 (J6) = random stack actions keep resetting pass rounds — liveness of the random policy,
not a rules bug (check by lowering the action rate).
* 17:5x DONE step 2: Perm.sick/vigil/haste -> Perm.kw bitmask (Flag.* bit numbers as plain defs so
  simp keeps testBit form; setF/clrF via |||/^^^; untap_idem via by_cases testBit + Nat.testBit_xor).
  make one 39 files: 25 s -> 18 s (noise ±, but no growth). New keywords = new Flag.* def only.
* 18:0x step 3 TESTED, REVERTED: dropping deriving Repr everywhere, A/B 3x alternating one-process: old 19.2/18.1/20.5 s, new 17.3/22.4/21.7 s -> no measurable gain (noise ±3 s). Declaration cost is not from Repr. Kept Repr.
* 18:1x growth check: make one wall 18 s (17:5x) -> 35 s clean (18:1x) after +6 files. make slow
  top-25 sum FELL 37.5 -> 22.9 s, max item 1.8 s (CS struct), no new hotspot. One-process run:
  real 28.3 s, user 39.8 s (elaboration runs in parallel threads), 3865 lines. So: no super-linear
  item; the wall-time swing is phone load + linear growth. From now log `time` (real+user) and line
  count with each make one, so the trend is per-line, not per-wall-clock.
