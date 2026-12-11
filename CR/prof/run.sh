#!/bin/sh
# profile each CR file (oleans must exist): writes prof/<File>.prof
B=$HOME/dl/lean/lean-4.36.0-linux_aarch64
cd "$(dirname "$0")/.."
export LEAN_PATH=$B/lib/lean:$(cd .. && pwd)
for f in *.lean; do
  m=${f%.lean}
  s=$(date +%s.%N)
  nice $B/bin/lean -Dprofiler=true -Dprofiler.threshold=1 "$f" > prof/$m.prof 2>&1
  e=$(date +%s.%N)
  echo "$m $(echo "$e - $s" | bc) $(wc -l < $f)" >> prof/times.txt
done
echo done >> prof/times.txt
