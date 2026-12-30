#!/usr/bin/env python3
"""Check a proof written with `gocert --modules`: compile its modules level by level,
the modules of one level in parallel, and report the axioms of the final theorem.

    python3 scripts/check-modules.py OUTDIR MODULE [JOBS]      (from the repository root)
    e.g.  python3 scripts/check-modules.py out Proof_game4x4_m9

OUTDIR is the --out directory given to gocert; compiled modules go to OUTDIR/.olean.
The proof passes if every module compiles and the axioms are exactly
[propext, Quot.sound].
"""

import os
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

AXIOMS = "axioms: [propext, Quot.sound]"


def default_jobs():
    """As many parallel jobs as cores, but at most one per ~1.5 GB of available memory."""
    avail_kb = 4 * 1024 * 1024  # assumed where /proc/meminfo does not exist (not Linux)
    try:
        with open("/proc/meminfo") as f:
            m = re.search(r"MemAvailable:\s*(\d+)", f.read())
            avail_kb = int(m.group(1)) if m else avail_kb
    except OSError:
        pass
    return max(1, min(avail_kb // 1572864, os.cpu_count() or 1))


def compile_module(root, build, module):
    """Compile one module; return whether it succeeded and Lean's output."""
    rel = os.path.join(*module.split("."))
    olean = os.path.join(build, rel + ".olean")
    os.makedirs(os.path.dirname(olean), exist_ok=True)
    # `lake env` adds the project's own directories to LEAN_PATH
    env = dict(os.environ, LEAN_PATH=build)
    res = subprocess.run(["lake", "env", "lean", "-R", root, "-o", olean,
                          os.path.join(root, rel + ".lean")],
                         env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    ok = res.returncode == 0
    print(f"  {'ok     ' if ok else 'FAILED '} {module}", flush=True)
    return ok, res.stdout.decode("utf-8", "replace")


def main():
    # Lean's messages may contain symbols that the output's encoding lacks (on Windows)
    sys.stdout.reconfigure(errors="backslashreplace")
    if len(sys.argv) not in (3, 4):
        sys.exit("usage: python3 scripts/check-modules.py OUTDIR MODULE [JOBS]")
    root, mod = sys.argv[1:3]
    jobs = int(sys.argv[3]) if len(sys.argv) == 4 else default_jobs()
    build = os.path.abspath(os.path.join(root, ".olean"))
    levels = {}  # level -> its modules
    try:
        with open(os.path.join(root, mod, "levels.txt"), encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    level, module = line.split()
                    levels.setdefault(int(level), []).append(module)
    except FileNotFoundError as e:
        sys.exit(f"no {e.filename}")
    # never use compiled modules from an earlier run
    shutil.rmtree(os.path.join(build, mod), ignore_errors=True)

    start = time.monotonic()
    ok, logs = True, {}
    with ThreadPoolExecutor(jobs) as pool:
        for level in sorted(levels):
            results = pool.map(lambda m: compile_module(root, build, m), levels[level])
            for module, (good, out) in zip(levels[level], results):
                ok = ok and good
                logs[module] = out
            if not ok:
                break
    secs = time.monotonic() - start

    m = re.search(r"depends on (axioms: \[.*\])", logs.get(mod + ".Main", ""))
    axioms = m.group(1) if m else ""
    ok = ok and axioms == AXIOMS
    if not ok:
        for line in [l for out in logs.values() for l in out.splitlines() if "error" in l][:10]:
            print(line)
    print(f"{'OK' if ok else 'FAILED':<7} {secs:7.1f}s (wall, {jobs} jobs)  {mod}  {axioms}")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
