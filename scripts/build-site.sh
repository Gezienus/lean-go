#!/usr/bin/env bash
# Build the static page in docs/ (served by GitHub Pages): decide the moves of the example
# records, kernel-check every proof, and write docs/data.js.
#
# Usage (from the repository root, after `lake build`):  bash scripts/build-site.sh
#
# In the 4×4 game only moves 6–13 are decided; moves 1–5 need more memory than 15 GB.
# Takes about 15 minutes on 16 cores; at most three proofs are checked at a time
# (each check needs up to about 3 GB).
set -u
out=docs/proofs
rm -rf "$out"
mkdir -p "$out"
run() {  # record, move list
  .lake/build/bin/gocert "examples/$1.sgf" --move "$2" --out "$out" 2>&1 | grep '^move' >> "$out/decide.log"
}
run tiny2x2 1-5
run open2x2_komi1 1
run game3x3 1-7
run setup4x4 1-4
for k in 13 12 11 10 9 8 7 6; do run game4x4 "$k"; done
ls "$out"/*.lean | xargs -P 3 -n 1 python3 scripts/check-proofs.py | sort -k5 > "$out/check.log"
status=${PIPESTATUS[1]}
python3 scripts/site-data.py
grep -c '^OK' "$out/check.log" | sed 's/$/ proofs checked OK/'
grep '^FAILED' "$out/check.log"
exit "$status"
