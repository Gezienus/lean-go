#!/usr/bin/env python3
"""Decide every move of the given SGF records and kernel-check every proof produced.

    python3 scripts/verify-all.py OUTDIR examples/*.sgf      (from the repository root)

Each move is decided in its own `gocert` process, from the last move to the first, so
that a move that is too large (search-tree limit, or the process being killed for lack
of memory) does not prevent the others. Results:
  OUTDIR/decide.log   one line per move (verdict, certificate size, search time)
  OUTDIR/check.log    one line per proof file (kernel time, peak memory, axioms)
"""

import glob
import os
import re
import subprocess
import sys

GOCERT = os.path.join(".lake", "build", "bin", "gocert.exe" if os.name == "nt" else "gocert")


def gocert(sgf, move, out):
    """Run gocert on one move; return its exit status and its output."""
    res = subprocess.run([GOCERT, sgf, "--move", str(move), "--out", out],
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return res.returncode, res.stdout.decode("utf-8", "replace")


def main():
    if len(sys.argv) < 3:
        sys.exit("usage: python3 scripts/verify-all.py OUTDIR FILE.sgf...")
    if not os.path.isfile(GOCERT):
        sys.exit(f"{GOCERT} not found: run `lake build` first, from the repository root")
    out = sys.argv[1]
    # the Windows command line does not expand patterns such as examples/*.sgf
    records = [f for arg in sys.argv[2:] for f in (sorted(glob.glob(arg)) or [arg])]
    os.makedirs(out, exist_ok=True)
    with open(os.path.join(out, "decide.log"), "w", encoding="utf-8") as log:
        for sgf in records:
            # number of turns in the record (the first line of gocert's output reports it)
            m = re.search(r", (\d+) turns,", gocert(sgf, 999999, out)[1])
            turns = int(m.group(1)) if m else 0
            print(f"== {sgf} ({turns} turns)", file=log, flush=True)
            for k in range(turns, 0, -1):
                lines = [l for l in gocert(sgf, k, out)[1].splitlines() if l.startswith("move")]
                for line in lines or [f"move {k}: gocert did not finish (killed?)"]:
                    print(line, file=log, flush=True)
    proofs = sorted(glob.glob(os.path.join(glob.escape(out), "*.lean")))
    with open(os.path.join(out, "check.log"), "w", encoding="utf-8") as log:
        status = 1
        if proofs:
            status = subprocess.run([sys.executable, os.path.join("scripts", "check-proofs.py")]
                                    + proofs, stdout=log, stderr=subprocess.STDOUT).returncode
        print(f"check-proofs exit status {status}", file=log)
    sys.exit(status)


if __name__ == "__main__":
    main()
