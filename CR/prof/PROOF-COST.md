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
