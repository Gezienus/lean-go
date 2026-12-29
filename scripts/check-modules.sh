#!/usr/bin/env bash
# Check a proof written with `gocert --modules`: compile its modules level by level,
# the modules of one level in parallel, and report the axioms of the final theorem.
#
# Usage (from the repository root):  bash scripts/check-modules.sh OUTDIR MODULE [JOBS]
#   e.g.  bash scripts/check-modules.sh out Proof_game4x4_m9
# OUTDIR is the --out directory given to gocert; compiled modules go to OUTDIR/.olean.
# The proof passes if every module compiles and the axioms are exactly
# [propext, Quot.sound].
set -u
root=${1:?usage: bash scripts/check-modules.sh OUTDIR MODULE [JOBS]}
mod=${2:?usage: bash scripts/check-modules.sh OUTDIR MODULE [JOBS]}
# default: as many parallel jobs as cores, but at most one per ~1.5 GB of available memory
avail_kb=$(awk '/MemAvailable/ {print $2}' /proc/meminfo 2>/dev/null || echo 4194304)
mem_jobs=$(( avail_kb / 1572864 )); [ "$mem_jobs" -ge 1 ] || mem_jobs=1
jobs=${3:-$(( mem_jobs < $(nproc) ? mem_jobs : $(nproc) ))}
build="$root/.olean"
levels="$root/$mod/levels.txt"
[ -f "$levels" ] || { echo "no $levels"; exit 2; }
logdir=$(mktemp -d)
# never use compiled modules from an earlier run
[ -n "$mod" ] && rm -rf "${build:?}/${mod:?}"

compile() {  # module name -> compile it, log to $logdir/<module>.log
  local m=$1 rel=${1//.//}
  mkdir -p "$(dirname "$build/$rel")"
  if lake env sh -c "LEAN_PATH=\"\$LEAN_PATH:$build\" lean -R '$root' -o '$build/$rel.olean' '$root/$rel.lean'" \
      > "$logdir/$m.log" 2>&1; then
    echo "  ok      $m"
  else
    echo "  FAILED  $m"; return 1
  fi
}
export -f compile
export root build logdir

start=$(date +%s.%N)
fail=0
for lvl in $(cut -d' ' -f1 "$levels" | sort -n | uniq); do
  awk -v l="$lvl" '$1 == l { print $2 }' "$levels" |
    xargs -P "$jobs" -I{} bash -c 'compile {}' || fail=1
  [ $fail -eq 0 ] || break
done
end=$(date +%s.%N)

axioms=$(grep -ho "depends on axioms: \[.*\]" "$logdir/$mod.Main.log" 2>/dev/null | head -1)
if [ $fail -eq 0 ] && [ "$axioms" = "depends on axioms: [propext, Quot.sound]" ]; then
  result=OK
else
  result=FAILED
  cat "$logdir"/*.log | grep -m 10 error
fi
printf '%-7s %7.1fs (wall, %s jobs)  %s  %s\n' "$result" "$(echo "$end - $start" | bc)" "$jobs" "$mod" "${axioms#depends on }"
rm -rf "$logdir"
[ "$result" = OK ]
