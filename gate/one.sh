#!/usr/bin/env bash
# build one module from source, kernel check on; record the verdict
m=$1; mkdir -p gate-out
s=$(date +%s)
if LEAN_PATH=$PWD lean "$m.lean" -o "$m.olean" -i "$m.ilean" > "gate-out/$(echo "$m" | tr / _).log" 2>&1; then
  echo "ok $m $(( $(date +%s) - s ))" >> gate-out/verdicts.txt
else
  echo "FAIL $m $(( $(date +%s) - s ))" >> gate-out/verdicts.txt
  echo "::error file=$m.lean::$m failed"; head -40 "gate-out/$(echo "$m" | tr / _).log"; exit 1
fi
