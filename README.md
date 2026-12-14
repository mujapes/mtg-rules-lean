# mtg-rules-lean

A formalization of the Magic: The Gathering Comprehensive Rules in Lean 4, built rule
by rule with theorems quantified over all game states (not worked examples).

- `CR/` — the rules-first rebuild (current work). Each file cites rule numbers:
  priority (117), SBA window + APNAP triggers (117.5/704.3/603.3), events, triggers (603),
  replacement (614-616), zones (400), resolution (608), layers + dependency (613),
  turn structure (500-514), untap/cleanup, attackers/blockers (508-509), combat damage and
  first/double strike (510), casting/costs (601-602, 118), state-based actions (704.5),
  loops (104.4b + MTR 4.4).
- `CR/HOLES-FILLED.md` — places where the CR is silent and how they are filled
  (judge material first: rulings, MTR; own judgement last, marked as such).
- `CR/PLAN.md` — order and status.
- `legacy/` — earlier exploratory proofs (hole models, rewordings); `HOLES.md`,
  `PERFECTED.md`, `REWORDS.md` document them.

The executable game consumes one input at a time. `CR/RunRelation.lean`
relates those transitions to finite traces and proves that every prefix of an
input stream preserves the game invariants. The SBA and replacement loops have
their own termination proofs in `CR/Termination.lean`. A finite cutoff in
announcement processing does not certify a mandatory-loop draw.

Checked with Lean 4.36.0: `LEAN_PATH=<lean>/lib/lean:. lean CR/<File>.lean`
(build imported modules to `.olean` first with `lean -o CR/X.olean CR/X.lean`).

Code and verification inputs pushed to branches other than `staging` trigger a
clean stock Lean build and trust audit. For staging, use the kernel-enabled fast
path for local checks and dispatch **trusted gate** on `staging` after about three
gameplay batches, after toolchain or proof-checking changes, and before promoting
the result. The dispatch runs the full clean build and trust audit. Enable
`profile_proofs` when you also want the heartbeat profiler.

Magic: The Gathering is a trademark of Wizards of the Coast. Unofficial fan work,
not affiliated with or endorsed by Wizards of the Coast.
