#!/usr/bin/env python3
"""Test the programs the way a visitor uses them, on Linux, macOS and Windows.

    python3 scripts/test.py      (from the repository root, after `lake build`)

1. gocert decides move 11 of the 4×4 example and plain Lean accepts the proof.
2. check-proofs.py accepts that proof and rejects two broken ones.
3. The viewer answers the requests its page sends: a move, a move of a record with
   foreign characters, a check, a search that takes too long, and a search that is
   stopped by a newer one.

Does not test how the viewer's page looks or reacts to clicks. Exits with status 1 at
the first failure. Writes to out/test/ and out/viewer/.
"""

import json
import os
import shutil
import subprocess
import sys
import threading
import time
import urllib.request

OUT = "out/test"
PORT = 8799
LIMIT = 10  # seconds the viewer gives gocert in this test


def expect(ok, what, detail=""):
    print(f"{'ok    ' if ok else 'FAILED'}  {what}", flush=True)
    if not ok:
        print(ascii(detail))
        sys.exit(1)


def run(*cmd):
    res = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return res.returncode, res.stdout.decode("utf-8", "replace")


def read(path):
    with open(path, encoding="utf-8") as f:
        return f.read()


def write(path, text):
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(text)


def test_gocert():
    status, out = run("lake", "exe", "gocert", "examples/game4x4.sgf", "--move", "11", "--out", OUT)
    expect(status == 0 and "WINNING for Black" in out, "gocert decides move 11 of game4x4", out)
    status, out = run("lake", "env", "lean", f"{OUT}/game4x4_m11.lean")
    expect(status == 0 and "depends on axioms: [propext, Quot.sound]" in out,
           "Lean accepts the proof", out)


def test_check_proofs():
    def check(path):
        return run(sys.executable, "scripts/check-proofs.py", path)

    status, out = check(f"{OUT}/game4x4_m11.lean")
    expect(status == 0 and out.startswith("OK"), "check-proofs.py accepts the proof", out)
    proof = read("docs/proofs/tiny2x2_m1.lean")
    for name, old, new in [("an unfinished proof", "(by decide +kernel)", "sorry"),
                           ("a wrong certificate", ".theirs", ".mine 0")]:
        expect(old in proof, f"{old} occurs in the example proof")
        write(f"{OUT}/broken.lean", proof.replace(old, new))
        status, out = check(f"{OUT}/broken.lean")
        expect(status == 1 and out.startswith("FAILED"), f"check-proofs.py rejects {name}", out)


def post(path, request):
    req = urllib.request.Request(f"http://127.0.0.1:{PORT}{path}", json.dumps(request).encode())
    with urllib.request.urlopen(req, timeout=300) as r:
        return json.load(r)


def test_viewer():
    viewer = subprocess.Popen([sys.executable, "viewer/goviewer.py", "--port", str(PORT),
                               "--limit", str(LIMIT)])
    try:
        page = ""
        for _ in range(60):
            try:
                with urllib.request.urlopen(f"http://127.0.0.1:{PORT}/", timeout=10) as r:
                    page = r.read().decode("utf-8")
                break
            except OSError:
                time.sleep(0.5)
        expect(viewer.poll() is None and "<html" in page, "the viewer serves its page", page[:200])

        small, big = read("examples/tiny2x2.sgf"), read("examples/game4x4.sgf")
        res = post("/api/analyze", {"sgf": small, "move": 1})
        expect(res["status"] == "ok" and res["winning"] and res["proof"],
               "the viewer decides a move", res)
        res = post("/api/check", {"proof": res["proof"]})
        expect(res["status"] == "ok", "the viewer checks its proof", res)
        res = post("/api/analyze", {"sgf": small.replace("(;", "(;C[囲碁 é]", 1), "move": 1})
        expect(res["status"] == "ok", "a record with foreign characters", res)
        res = post("/api/analyze", {"sgf": big, "move": 5})
        expect(res["status"] == "timeout", "a long search is given up", res)

        old = []
        thread = threading.Thread(
            target=lambda: old.append(post("/api/analyze", {"sgf": big, "move": 5})))
        thread.start()
        time.sleep(2)
        res = post("/api/analyze", {"sgf": small, "move": 2})
        thread.join()
        expect(res["status"] == "ok" and old and old[0]["status"] == "stopped",
               "a newer move stops the search", (res, old))
    finally:
        viewer.kill()
        viewer.wait()


def main():
    sys.stdout.reconfigure(errors="backslashreplace")
    shutil.rmtree(OUT, ignore_errors=True)
    os.makedirs(OUT)
    test_gocert()
    test_check_proofs()
    test_viewer()
    print("all tests passed")


if __name__ == "__main__":
    main()
