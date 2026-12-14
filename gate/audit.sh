#!/usr/bin/env bash
# gate/audit.sh: trust audit on the runner (kernel/audit/run.sh, repo-root layout). Inputs in gate/audit/:
# Audit.lean, mods.txt and dropmods.txt. Rule claims come from the root ledger.
# Output: out/audit.tsv and out/report.md.
set -e
A=gate/audit; mkdir -p out
awk -F '\t' '
  NR > 1 && ($3 ~ /^proved/ || $3 == "partial") {
    count = split($4, names, /[[:space:]]*;[[:space:]]*/)
    for (i = 1; i <= count; i++) if (names[i] != "") print names[i]
  }
' LEDGER.tsv | sort -u > out/names.txt
while read m; do f=$(echo "$m" | tr . /).olean; if [ -f "$f" ]; then echo "$m"; else echo "MISSING $m" >&2; fi; done < $A/mods.txt > out/mods.txt
LEAN_PATH=. lean --run $A/Audit.lean out/mods.txt out/names.txt out/raw.tsv 2> out/aud.err || { cat out/aud.err; exit 1; }
cat out/aud.err
awk -F'\t' 'BEGIN{OFS="\t"} NR==FNR{d[$1]=1; next}
  $3=="unknown" && $2=="-" { split($1,a,"."); m=a[1]; t=substr($1,length(m)+2);
    cmd="grep -lE \"(theorem|lemma) ([A-Za-z0-9_.]*\\.)?" t "( |$)\" CR/" m ".lean 2>/dev/null"; f=""; cmd | getline f; close(cmd)
    if (f!="" && (m in d)) { $3="island"; $6="(module conflicts with the loop environment)" } }
  {print}' $A/dropmods.txt out/raw.tsv > out/audit.tsv
{ echo "## trust audit"; awk -F'\t' '{c[$3]++} END{for(k in c) printf "%s=%d ", k, c[k]; print ""}' out/audit.tsv; } > out/report.md
cat out/report.md
