#!/usr/bin/env bash
# Decide every move of the given SGF records and kernel-check every proof produced.
#
# Usage (from the repository root):  bash scripts/verify-all.sh OUTDIR examples/*.sgf
#
# Each move is decided in its own `gocert` process, from the last move to the first, so
# that a move that is too large (search-tree limit, or the process being killed for lack
# of memory) does not prevent the others. Results:
#   OUTDIR/decide.log   one line per move (verdict, certificate size, search time)
#   OUTDIR/check.log    one line per proof file (kernel time, peak memory, axioms)
set -u
out=${1:?usage: bash scripts/verify-all.sh OUTDIR FILE.sgf...}
shift
mkdir -p "$out"
: > "$out/decide.log"
for sgf in "$@"; do
  # number of turns in the record (the first line of gocert's output reports it)
  turns=$(.lake/build/bin/gocert "$sgf" --move 999999 --out "$out" 2>/dev/null | sed -n 's/.*, \([0-9]*\) turns,.*/\1/p' | head -1)
  echo "== $sgf ($turns turns)" >> "$out/decide.log"
  for ((k = turns; k >= 1; k--)); do
    if ! .lake/build/bin/gocert "$sgf" --move "$k" --out "$out" 2>&1 | grep '^move' >> "$out/decide.log"; then
      echo "move $k: gocert did not finish (killed?)" >> "$out/decide.log"
    fi
  done
done
python3 scripts/check-proofs.py "$out"/*.lean > "$out/check.log" 2>&1
echo "check-proofs exit status $?" >> "$out/check.log"
