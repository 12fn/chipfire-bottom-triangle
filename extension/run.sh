#!/bin/bash
# heavy checks n=1..33, light n=34..40 ; at most 4 processes
cd "$(dirname "$0")"
mkdir -p out
( for n in $(seq 1 33); do echo "$n 1"; done; for n in $(seq 34 40); do echo "$n 0"; done ) | nice xargs -P 4 -L 1 sh -c './stats $0 $1 > out/stats_$0.txt'
cat $(ls out/stats_*.txt | sort -t_ -k2 -n) > stats.out
