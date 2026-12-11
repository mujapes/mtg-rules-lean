#!/usr/bin/env bash
# Trusted gate on CI: writes gate.mk (one rule per CR module, from its `import CR.X` lines), core.txt
# (modules imported by another module) and leaves.txt. Every rule runs stock `lean` with the kernel
# check ON (no -Ddebug.skipKernelTC, no interface cutoff, no phone-built .olean).
set -euo pipefail
cd "$(dirname "$0")/.."
: > gate.mk; : > imported.tmp; : > all.tmp
find CR -name '*.lean' | LC_ALL=C sort | while read -r f; do
  m=${f%.lean}
  echo "$m" >> all.tmp
  deps=""
  for i in $(grep -E '^import ' "$f" | awk '{for(k=2;k<=NF;k++) print $k}'); do
    p=$(echo "$i" | tr . /)
    if [ -f "$p.lean" ]; then deps="$deps $p.olean"; echo "$p" >> imported.tmp; fi
  done
  printf '%s.olean: %s.lean%s\n\t@bash gate/one.sh %s\n' "$m" "$m" "$deps" "$m" >> gate.mk
done
LC_ALL=C sort -u imported.tmp > core.txt
LC_ALL=C sort all.tmp | LC_ALL=C comm -23 - core.txt > leaves.txt
rm -f imported.tmp all.tmp
echo "modules $(wc -l < gate.mk | awk '{print $1/2}') core $(wc -l < core.txt) leaves $(wc -l < leaves.txt)"
