#!/bin/bash
# Summarise lean -Dtrace.profiler output: per top-level declaration, its time and the
# deepest trace node that still holds >= 50% of it (the dominant tactic/step).
# Usage: decls.sh MODULE TRACE.txt   Output: module secs decl | dominant_secs dominant_text
awk -v M="$1" '
function flush() { if (name != "") printf "%s\t%.2f\t%s\t%.2f\t%s\n", M, tot, name, bt, btxt }
/^\[/ { flush(); match($0, /\[[0-9.]+\]/); tot = substr($0, RSTART+1, RLENGTH-2)+0;
        name=$0; sub(/.*(proof of|✅️|❌️) */, "", name); bt=tot; btxt="(self)"; bd=0; next }
/^ +\[/ && name != "" { match($0, /\[[0-9.]+\]/); if (RSTART==0) next; t = substr($0, RSTART+1, RLENGTH-2)+0;
        match($0, /^ */); d = RLENGTH;
        if (t >= 0.5*tot && d >= bd) { bd=d; bt=t; s=$0; sub(/^ +/, "", s); btxt=substr(s,1,140) } }
END { flush() }' "$2"
