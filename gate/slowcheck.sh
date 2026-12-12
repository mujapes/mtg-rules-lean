#!/bin/bash
# Slow-proof gate (unit 18: heartbeats, not wall time). Profile modules with synchronous
# elaboration and Lean's heartbeat profiler (-Dtrace.profiler.useHeartbeats=true: every trace node
# is measured in heartbeats = small allocations of the elaborating thread, not seconds), and FAIL if
# any declaration item costs more than SLOW_HB heartbeats, unless it is on the allow-list.
# Heartbeats do not depend on phone load, so there is no flake guard / re-run any more, and
# modules run in parallel (J from pick-j.sh, re-chosen per slice of 40).
# Usage: slowcheck.sh [MODULE...]   (no module = every module in Makefile.cr)
# Env: SLOW_HB (default 8000000 profiler heartbeats ~ "2 s on a quiet phone", see
#      kernel/notes/slow-proof-gate.md), ALLOW (default kernel/bin/slowcheck.allow),
#      OUT (default ~/.cache/slowcheck) for raw traces, J (default: pick-j.sh per slice),
#      LEAN (default ~/dl/lean2/bin/lean).
# Allow-list lines: MODULE<TAB>ERE  (matched against "decl-text | dominant-step-text"); # comments.
set -u
B=$(cd "$(dirname "$0")" && pwd); R=$(dirname "$B")   # gate layout: repo root = parent of gate/
TH=${SLOW_HB:-8000000}; AL=${ALLOW:-$B/slowcheck.allow}; O=${OUT:-$HOME/.cache/slowcheck}; mkdir -p "$O"
LEAN=${LEAN:-lean}
cd "$R"; export LEAN_PATH=$PWD
# one M: profile M; prints "BUILD-FAIL M", "SLOW M hb: item" or "allowed M hb: item" lines
if [ "${1:-}" = --one ]; then M=$2; t=$O/$M.txt
  if ! "$LEAN" -DElab.async=false -Dtrace.profiler=true -Dtrace.profiler.useHeartbeats=true \
      -Dtrace.profiler.threshold=${TRACE_HB:-500000} "CR/$M.lean" -o "$O/$M.scratch.olean" > "$t" 2>&1; then
    rm -f "$O/$M.scratch.olean"; printf "BUILD-FAIL %s (see %s)\ndone %s\n" "$M" "$t" "$M"; exit 0; fi
  rm -f "$O/$M.scratch.olean"
  bash "$B/decls.sh" "$M" "$t" | awk -F'\t' -v t="$TH" -v m="$M" -v al="$AL" '
    BEGIN { while ((getline l < al) > 0) if (l !~ /^#/ && split(l, a, "\t") == 2 && a[1] == m) re[++n] = a[2] }
    $2+0 > t+0 { line = $3 " | " $5; ok = 0; for (i = 1; i <= n; i++) if (line ~ re[i]) ok = 1
      printf "%s %s %d hb: %s\n", (ok ? "allowed" : "SLOW"), m, $2, substr(line, 1, 160) }
    END { print "done " m }'
  exit 0
fi
MODS="$*"; [ -n "$MODS" ] || MODS=$(sed 's#CR/##' gate/modules.txt)
res=$(mktemp "$O/.result.XXXXXX"); n=0   # R35: per-run result file (two runs at once used to share $O/.result and miscount: "-1 failing")
set -- $MODS
while [ $# -gt 0 ]; do
  sl=("${@:1:40}"); shift $(( $# < 40 ? $# : 40 ))
  j=${J:-$(nproc)}
  n=$((n + ${#sl[@]}))
  printf '%s\n' "${sl[@]}" | xargs -P "$j" -n 1 bash "$B/slowcheck.sh" --one >> "$res"
done
ndone=$(grep -c "^done " "$res"); grep -v "^allowed\|^done " "$res"; grep "^allowed" "$res"
[ "$ndone" -eq "$n" ] || echo "MISSING or DUPLICATE results: $ndone done lines for $n modules"
miss=$(( n > ndone ? n - ndone : ndone - n )); fail=$(( $(grep -c -v "^allowed\|^done " "$res") + miss )); allowed=$(grep -c '^allowed' "$res")
echo "slowcheck: $n modules, threshold $TH heartbeats, $allowed allowed, $fail failing"
[ "$fail" -eq 0 ]
