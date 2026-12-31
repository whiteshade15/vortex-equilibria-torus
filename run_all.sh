#!/bin/bash
# Reproduces every fixed-torus theorem (about 5 min on 4 cores). Needs g++, python3, numpy, scipy, python-flint.
# Exits with an error unless every run ends with VERDICT ... COMPLET.
set -e; cd "$(dirname "$0")"; W=${1:-/tmp/vt}; mkdir -p "$W"
g++ -O2 -march=native -o "$W/enum" enumerate.cpp
python3 table.py 0 1 1 rat 9 "$W/sq.bin"; python3 table.py 0 0 1 hex 10 "$W/hex.bin"; python3 table.py 1 10 10 rat 9 "$W/as.bin"
for a in sq hex as; do echo "== N=3 $a"; "$W/enum" "$W/$a.bin" 3 seeds_N3_$a.txt 4 0 1; done
for a in sq hex; do echo "== N=4 $a"; P=()
  for p in 0 1 2 3; do "$W/enum" "$W/$a.bin" 4 seeds_N4_$a.txt 2 $p 4 > "$W/r$p" & P+=($!); done
  for q in "${P[@]}"; do wait $q || { echo "ECHEC / FAILED"; exit 1; }; done; cat "$W"/r?; done
echo "ALL COMPLETE"
