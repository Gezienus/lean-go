#!/usr/bin/env bash
# Check generated proof files with Lean's kernel and report time and peak memory per file.
# A file passes only if Lean reports no error and the theorem depends on no axioms other
# than propext and Quot.sound (so no sorry, no native_decide / Lean.ofReduceBool, and no
# Classical.choice).
# Usage: bash scripts/check-proofs.sh out/*.lean      (run from the repository root)
# Exit status is non-zero if any file fails.
fail=0
for f in "$@"; do
  log=$(mktemp)
  /usr/bin/time -f "%e %M" -o "$log.time" lake env lean "$f" > "$log" 2>&1
  status=$?
  read -r secs kb < <(tail -1 "$log.time")
  axioms=$(grep -o "depends on axioms: \[.*\]" "$log" | head -1)
  if [ $status -eq 0 ] && ! grep -q "error" "$log" && [ "$axioms" = "depends on axioms: [propext, Quot.sound]" ]; then
    result=OK
  else
    result=FAILED; fail=1
  fi
  printf '%-7s %7.1fs %6d MB  %s  %s\n' "$result" "$secs" "$((kb / 1024))" "$f" "${axioms#depends on }"
  if [ "$result" = FAILED ]; then
    [ $status -ne 0 ] && echo "  lean exited with status $status"
    grep -m 5 "error" "$log" | sed 's/^/  /'
  fi
  rm -f "$log" "$log.time"
done
exit $fail
