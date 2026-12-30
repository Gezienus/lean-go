#!/usr/bin/env python3
"""Build the static page in docs/ (served by GitHub Pages): decide the moves of the example
records, kernel-check every proof, and write docs/data.js.

    python3 scripts/build-site.py      (from the repository root, after `lake build`)

In the 4×4 game only moves 6–13 are decided; moves 1–5 need more memory than 15 GB.
Takes about 15 minutes on 16 cores; at most three proofs are checked at a time
(each check needs up to about 3 GB).
"""

import glob
import os
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor

GOCERT = os.path.join(".lake", "build", "bin", "gocert.exe" if os.name == "nt" else "gocert")
OUT = "docs/proofs"
RUNS = [  # (record, moves), one gocert process each
    ("tiny2x2", "1-5"),
    ("open2x2_komi1", "1"),
    ("game3x3", "1-7"),
    ("setup4x4", "1-4"),
] + [("game4x4", str(k)) for k in range(13, 5, -1)]


def check(path):
    """Kernel-check one proof; return whether it passed and the report."""
    res = subprocess.run([sys.executable, os.path.join("scripts", "check-proofs.py"), path],
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return res.returncode == 0, res.stdout.decode("utf-8", "replace")


def main():
    if not os.path.isfile(GOCERT):
        sys.exit(f"{GOCERT} not found: run `lake build` first, from the repository root")
    shutil.rmtree(OUT, ignore_errors=True)
    os.makedirs(OUT)
    with open(f"{OUT}/decide.log", "w", encoding="utf-8") as log:
        for record, moves in RUNS:
            res = subprocess.run([GOCERT, f"examples/{record}.sgf", "--move", moves, "--out", OUT],
                                 stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            for line in res.stdout.decode("utf-8", "replace").splitlines():
                if line.startswith("move"):
                    print(line, file=log, flush=True)
    proofs = sorted(os.path.basename(f) for f in glob.glob(f"{OUT}/*.lean"))
    with ThreadPoolExecutor(3) as pool:
        results = list(pool.map(check, [f"{OUT}/{f}" for f in proofs]))
    with open(f"{OUT}/check.log", "w", encoding="utf-8") as log:
        log.writelines(report for _, report in results)
    site = subprocess.run([sys.executable, os.path.join("scripts", "site-data.py")]).returncode
    print(f"{sum(ok for ok, _ in results)} of {len(results)} proofs checked OK")
    for ok, report in results:
        if not ok:
            print(report, end="")
    sys.exit(0 if results and all(ok for ok, _ in results) and site == 0 else 1)


if __name__ == "__main__":
    main()
