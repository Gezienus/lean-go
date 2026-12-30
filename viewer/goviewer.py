#!/usr/bin/env python3
"""goviewer: an SGF viewer and self-play board with gocert commentary.

    python3 viewer/goviewer.py [GAME.sgf] [--port 8765] [--limit 60]

Serves a page on http://127.0.0.1:PORT/ (local connections only). The page shows the
board, lets you step through a game record and play moves of your own. In commentary
mode every move you play is sent to `gocert`, which decides whether the move is winning
and writes a Lean proof; if `gocert` has no result within the time limit (default one
minute) the page says so. A proof can then be checked with Lean's kernel from the page.

Only one `gocert` runs at a time: a new request stops the previous one, so that quick
play does not start many searches that each take a large share of the memory.

Uses only the Python standard library. Run `lake build` first, so that
`.lake/build/bin/gocert` exists.
"""

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import threading
import time
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(HERE)
GOCERT = os.path.join(REPO, ".lake", "build", "bin",
                      "gocert.exe" if os.name == "nt" else "gocert")
WORKDIR = os.path.join(REPO, "out", "viewer")  # SGF lines and proofs written for the page

# the analysis that is running (at most one), guarded by `lock`
lock = threading.Lock()
current = {"proc": None, "id": 0}


def run_gocert(sgf, move, limit):
    """Decide move `move` of the record `sgf` with gocert, giving up after `limit` s."""
    os.makedirs(WORKDIR, exist_ok=True)
    # one file per line of play, named by its content, so proofs of different lines
    # never overwrite each other
    base = "v" + hashlib.sha1(sgf.encode()).hexdigest()[:12]
    path = os.path.join(WORKDIR, base + ".sgf")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.write(sgf)
    cmd = [GOCERT, path, "--move", str(move), "--out", WORKDIR]
    with lock:
        old = current["proc"]
        if old is not None and old.poll() is None:
            old.superseded = True  # its request reports "stopped"
            old.kill()
        proc = subprocess.Popen(cmd, cwd=REPO, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        proc.superseded = False
        current["proc"] = proc
        current["id"] += 1
        my_id = current["id"]
    t0 = time.monotonic()
    try:
        out, _ = proc.communicate(timeout=limit)
    except subprocess.TimeoutExpired:
        proc.kill()
        proc.communicate()
        return {"status": "timeout", "seconds": limit}
    finally:
        with lock:
            if current["id"] == my_id:
                current["proc"] = None
    secs = round(time.monotonic() - t0, 1)
    out = out.decode("utf-8", "replace")
    lines = [l for l in out.splitlines() if l.startswith("move ")]
    if proc.superseded or proc.returncode < 0:
        # killed by us (a newer request) or by the system (e.g. out of memory);
        # on Windows a killed process has no negative status
        return {"status": "stopped", "seconds": secs, "output": out}
    if not lines:
        return {"status": "error", "seconds": secs, "output": out}
    line = lines[0]
    m = re.search(r": (WINNING|not winning) for (Black|White)", line)
    if not m:
        # gocert's own diagnostics: illegal move, game over, search limit, ...
        return {"status": "error", "seconds": secs, "output": line}
    proof = line.split(" -> ", 1)[1].strip() if " -> " in line else None
    stats = re.search(r"\[(.*)\]", line)
    return {"status": "ok", "seconds": secs, "winning": m.group(1) == "WINNING",
            "player": m.group(2), "line": line, "stats": stats.group(1) if stats else "",
            "proof": proof}  # absolute: gocert was given an absolute --out


def check_proof(proof):
    """Kernel-check a proof file written by run_gocert (no time limit)."""
    path = os.path.realpath(os.path.join(REPO, proof))
    if not (path.startswith(os.path.realpath(WORKDIR) + os.sep) and path.endswith(".lean")
            and os.path.isfile(path)):
        return {"status": "error", "output": "not a proof file written by the viewer"}
    res = subprocess.run([sys.executable, os.path.join(REPO, "scripts", "check-proofs.py"), path],
                         cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = res.stdout.decode("utf-8", "replace").strip()
    return {"status": "ok" if res.returncode == 0 else "failed", "output": out}


class Handler(BaseHTTPRequestHandler):
    server_version = "goviewer"

    def log_message(self, fmt, *args):  # keep the terminal quiet
        pass

    def send(self, code, body, ctype):
        data = body.encode() if isinstance(body, str) else body
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(data)

    def send_json(self, obj):
        self.send(200, json.dumps(obj), "application/json")

    def do_GET(self):
        if self.path in ("/", "/index.html"):
            with open(os.path.join(HERE, "index.html"), "rb") as f:
                self.send(200, f.read(), "text/html; charset=utf-8")
        elif self.path == "/api/config":
            self.send_json({"sgf": self.server.initial_sgf, "name": self.server.initial_name,
                            "limit": self.server.limit,
                            "gocert": os.path.isfile(GOCERT)})
        else:
            self.send(404, "not found", "text/plain")

    def do_POST(self):
        length = int(self.headers.get("Content-Length", 0))
        try:
            req = json.loads(self.rfile.read(length) or b"{}")
        except json.JSONDecodeError:
            return self.send(400, "bad JSON", "text/plain")
        if self.path == "/api/analyze":
            self.send_json(run_gocert(str(req["sgf"]), int(req["move"]), self.server.limit))
        elif self.path == "/api/check":
            self.send_json(check_proof(str(req["proof"])))
        else:
            self.send(404, "not found", "text/plain")


def main():
    ap = argparse.ArgumentParser(description="SGF viewer with gocert commentary")
    ap.add_argument("sgf", nargs="?", help="game record to open")
    ap.add_argument("--port", type=int, default=8765)
    ap.add_argument("--limit", type=float, default=60,
                    help="seconds gocert may take per move (default 60)")
    args = ap.parse_args()
    if not os.path.isfile(GOCERT):
        print(f"warning: {GOCERT} not found; run `lake build` in {REPO}")
    server = ThreadingHTTPServer(("127.0.0.1", args.port), Handler)
    server.limit = args.limit
    server.initial_sgf = ""
    server.initial_name = ""
    if args.sgf:
        with open(args.sgf, encoding="utf-8", errors="replace") as f:
            server.initial_sgf = f.read()
        server.initial_name = os.path.basename(args.sgf)
    print(f"goviewer: open http://127.0.0.1:{args.port}/  (Ctrl-C to stop)")
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        with lock:
            if current["proc"] is not None and current["proc"].poll() is None:
                current["proc"].kill()


if __name__ == "__main__":
    main()
