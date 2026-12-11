#!/usr/bin/env bash
# gate/shard.sh I N: the leaves whose index mod N = I (0-based)
awk -v i="$1" -v n="$2" '(NR-1)%n==i {print $0".olean"}' leaves.txt
