#!/usr/bin/env python3
"""Check generated proof files with Lean's kernel; report time and peak memory per file.

    python3 scripts/check-proofs.py out/*.lean      (from the repository root)

A file passes only if Lean reports no error and the theorem depends on no axioms other
than propext and Quot.sound (so no sorry, no native_decide / Lean.ofReduceBool, and no
Classical.choice). The exit status is non-zero if any file fails.

Uses only the Python standard library. The peak memory is not measured on Windows.
"""

import glob
import os
import re
import subprocess
import sys
import time

AXIOMS = "axioms: [propext, Quot.sound]"


def run_lean(path):
    """Run Lean on `path`; return its exit status, output, seconds and peak memory in MB."""
    t0 = time.monotonic()
    proc = subprocess.Popen(["lake", "env", "lean", path], stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    out = proc.stdout.read().decode("utf-8", "replace")
    if hasattr(os, "wait4"):  # Linux, macOS
        _, status, usage = os.wait4(proc.pid, 0)
        proc.returncode = os.waitstatus_to_exitcode(status)
        # ru_maxrss is in bytes on macOS and in kB on Linux
        mb = usage.ru_maxrss // (1024 * 1024 if sys.platform == "darwin" else 1024)
    else:
        proc.wait()
        mb = None
    return proc.returncode, out, time.monotonic() - t0, mb


def check(path):
    """Check one proof file, print the result, and return whether it passed."""
    status, out, secs, mb = run_lean(path)
    m = re.search(r"depends on (axioms: \[.*\])", out)
    axioms = m.group(1) if m else ""
    ok = status == 0 and "error" not in out and axioms == AXIOMS
    # scripts/site-data.py reads these lines
    memory = "     - MB" if mb is None else f"{mb:6d} MB"
    print(f"{'OK' if ok else 'FAILED':<7} {secs:7.1f}s {memory}  {path}  {axioms}", flush=True)
    if not ok:
        if status != 0:
            print(f"  lean exited with status {status}")
        for line in [l for l in out.splitlines() if "error" in l][:5]:
            print("  " + line)
    return ok


def main():
    # Lean's messages may contain symbols that the output's encoding lacks (on Windows)
    sys.stdout.reconfigure(errors="backslashreplace")
    if len(sys.argv) < 2:
        sys.exit("usage: python3 scripts/check-proofs.py FILE.lean...")
    # the Windows command line does not expand patterns such as out/*.lean
    files = [f for arg in sys.argv[1:] for f in (sorted(glob.glob(arg)) or [arg])]
    try:
        results = [check(f) for f in files]
    except FileNotFoundError:
        sys.exit("`lake` not found: install Lean first (https://lean-lang.org)")
    sys.exit(0 if all(results) else 1)


if __name__ == "__main__":
    main()
