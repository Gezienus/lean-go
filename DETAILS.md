# lean-go: details

The [README](README.md) has the short version.

`lean-go` contains

1. a **specification of the game of Go in Lean 4** (`LeanGo/Spec.lean`: Tromp-Taylor
   rules, board size a parameter, komi a parameter), written to be read by humans;
2. a fast **implementation** on bitboards, **proved** to agree with the specification
   (`LeanGo/Bridge/`); and
3. a program, **`gocert`**, that reads an SGF game record and, for a chosen move (or every
   move), decides whether that move is *winning* and writes a **Lean proof** of the verdict,
   stated in terms of the specification and checked by Lean's kernel.

"Winning" means: after the move, the player who made it can force a strict win, whatever
the opponent does, given everything that happened before in the game (superko history).

Small boards only in practice (see [Limits](#limits)); 2×2, 3×3 and late-middle-game 4×4
positions work well.

**The page** `docs/index.html` lets you step through the example games in a browser, with the
verdict on every decided move, its proof, and the result of Lean's kernel check. The page is
static (built by `scripts/build-site.py`): the verdicts were computed in advance, and all
proofs it shows are in `docs/proofs/`, with the kernel's report in `docs/proofs/check.log`.

## Quick start

```
lake build                                   # library, gocert, tests, benchmarks
lake exe gotests                             # cross-check the bitboards (1.4 M cases)
lake exe gocert examples/game4x4.sgf --move 11
python3 scripts/check-proofs.py out/game4x4_m11.lean   # kernel-check the proof
```

Output:

```
examples/game4x4.sgf: 4×4, komi 0, 13 turns, Black first
move 11 (Black A3): WINNING for Black  [certificate 4823 nodes, depth 18; search tree 478391 nodes, 926 ms] -> out/game4x4_m11.lean
OK         10.8s   1530 MB  out/game4x4_m11.lean  axioms: [propext, Quot.sound]
```

To decide every move of some records and check all proofs in one go:
`python3 scripts/verify-all.py OUTDIR examples/*.sgf` (writes `OUTDIR/decide.log` and
`OUTDIR/check.log`).

Options:

* `--move LIST`: the moves to decide, 1-based, e.g. `7`, `6-13`, `3,5,7`; default: every move;
* `--komi X`: override the record's `KM` (half points allowed);
* `--out DIR`: where to write proofs (default `out`);
* `--chunk N`: at most about `N` certificate nodes per theorem (default 8000; see below);
* `--reuse auto|always|never`: reuse certificates across transpositions (default `auto`);
* `--modules`: write the proof as a directory of Lean modules, one per chunk, which
  `python3 scripts/check-modules.py OUTDIR MODULE` compiles in parallel (see below);
* `--verbose`: print search progress.

`python3 scripts/check-proofs.py FILES` checks proofs with Lean's kernel and reports time, peak
memory and axioms; a file passes only if there is no error and the axioms are exactly
`[propext, Quot.sound]`.

## The viewer: play with gocert's commentary

```
python3 viewer/goviewer.py [GAME.sgf] [--port 8765] [--limit 60]
```

then open <http://127.0.0.1:8765/> in a browser. The page shows the board and the move
list. You can step through a record (buttons, arrow keys, or click a move), open and save
SGF files, start a new game (size and komi), and play moves for both sides by clicking
the board (or *Pass*). The page refuses illegal moves (occupied point, superko, a move
after two passes). A move played in the middle of a record starts a new line and drops
the turns after it, unless it is the record's next move.

With *gocert commentary* on (the default), every move you play is sent to `gocert`.
The commentary panel then says whether the move is winning or not winning for the player
who made it, gives the certificate size and the path of the proof file, and has a button
that checks the proof with Lean's kernel (`scripts/check-proofs.py`; no time limit).
If `gocert` has no result after one minute (`--limit`), it is stopped and the panel says
*Could not prove result within 1 minute.* The move list keeps the verdict of every move
that was decided. Moves you only step to are not sent automatically; use *Ask gocert
about this move*.

Only one `gocert` runs at a time: playing a new move stops the search for the previous
one (its entry says *stopped*), because each search may use most of the free memory.
Files for the viewer go to `out/viewer/` in the repository (an SGF of each line of play and
its proofs); the panel shows each proof's full path.

The server needs Python 3 and the built project (`lake build`), and listens on 127.0.0.1 only; from another machine use
an SSH tunnel (`ssh -L 8765:127.0.0.1:8765 HOST`). The page's moves are not trusted
in any way: `gocert` re-reads the line as an SGF record, and the Lean proof is about the
specification.

## The rules

Tromp-Taylor rules:

* area scoring: a player's score is her stones plus the empty points that reach only her
  colour; komi (a parameter, in half points internally) is added to White;
* a move colours an empty point, then clears opponent stones without liberties, then
  clears own stones without liberties — so **suicide is legal**;
* **positional superko**: a move may not recreate any earlier board;
* two consecutive passes end the game; no dead-stone removal (dead stones must be
  captured);
* a draw (possible with integer komi) is **not** a win.

## What a generated proof says

A generated file, e.g. `out/game3x3_m3.lean`, states its theorem in the terms of the
specification:

```lean
def komi2 : Int := 0                                     -- komi in half points
def fromState : Spec.State 3 := Spec.State.start (Spec.Board.empty) .black
def moves : List (Spec.Move 3) := [(.place ⟨1, 1⟩), (.place ⟨2, 0⟩)]   -- ⟨row, column⟩
def move : Spec.Move 3 := (.place ⟨2, 1⟩)                -- the move in question (B1)
…
theorem move_wins : Spec.MoveWins komi2 fromState moves move :=
  Bridge.moveWins_of_check (P := mover) (holes := []) (fuel := 13) (c := cert)
    allForces_nil (by decide) (by decide +kernel)

#print axioms GoProof.move_wins
-- 'GoProof.move_wins' depends on axioms: [propext, Quot.sound]
```

`Spec.MoveWins` is defined in `LeanGo/Spec.lean`, together with everything it uses:

```lean
inductive Forces (P : Color) (goal : Board n → Prop) : State n → Prop
  | over {s} : s.Over → goal s.board → Forces P goal s
  | mine {s s' m} : s.toMove = P → Turn s m s' → Forces P goal s' → Forces P goal s
  | theirs {s} : ¬ s.Over → s.toMove ≠ P →
      (∀ m s', Turn s m s' → Forces P goal s') → Forces P goal s

def CanWin (komi2 : Int) (P : Color) (s : State n) : Prop :=
  Forces P (fun b => Wins komi2 b P) s

def MoveWins (komi2 : Int) (fromState : State n) (moves : List (Move n)) (m : Move n) : Prop :=
  ∃ s s', Replay fromState moves s ∧ Turn s m s' ∧ CanWin komi2 s.toMove s'

def MoveNotWinning … := ∃ s s', Replay fromState moves s ∧ Turn s m s' ∧
    Forces s.toMove.opp (fun b => ¬ Wins komi2 b s.toMove) s'
```

So "not winning" means the opponent has a strategy that prevents the mover from winning
(a tie counts as not winning). In particular the mover cannot make sure to win
(`MoveNotWinning.not_canWin` in `LeanGo/SpecFacts.lean`, by `Spec.Forces.meet`: two
opposing strategies cannot both succeed).

### Reading the verdicts

* *Winning* is about perfect play from the position right after the move, with the full
  history of the game so far (which matters for superko). It says nothing about how the
  recorded game actually went on: in `examples/setup4x4.sgf`, Black's move 2 is winning,
  but Black's later pass throws the win away, and that pass is proved "not winning".
* *Not winning* means the mover cannot force a strict win. That is not the same as
  losing: with an integer komi the best the mover can force may be a draw.
* A move after which the game is already over (the second pass) is winning exactly if
  the final board is a win for the mover.

## What you have to trust

* **Read:** `LeanGo/Spec.lean`, about 200 lines. It defines points, adjacency, boards,
  reaching, clearing, moves, turns (with positional superko), game records, score,
  winner, `Forces`, `MoveWins` and `MoveNotWinning`, following the ten Tromp-Taylor rules
  one by one; nothing in it is shaped by computation (no bitmasks, no fuel, no search
  bounds). Every generated theorem is a statement about these definitions.
  `LeanGo/SpecFacts.lean` proves some sanity facts about them (the result of a turn is
  determined; a move is not both winning and not winning).
* **Checked by Lean, no need to trust:** everything else in `LeanGo/` that is used by a
  proof — the bitboard implementation (`Bitboard.lean`, `BitGame.lean`), `Fast.lean` (a
  kernel-friendly version, each function *proved equal* to `Bitboard.lean`), `Cert.lean`
  (the certificate checker and its soundness theorem), `Bridge/` (the proof that the
  bitboard implementation agrees with the specification), and the generated proof files.
  Proofs use `decide +kernel`, i.e. the kernel itself runs the checker; no
  `native_decide`, no extra axioms (`#print axioms` shows only `propext` and
  `Quot.sound`; in particular no `Classical.choice`, also in `Bridge/`).
  (`Fast.lean` and `Cert.lean` attach `@[implemented_by]` to a few functions written with
  `List.rec`, which the compiler cannot translate. That only changes which code runs
  inside compiled programs such as `gocert`'s own pre-check; the kernel ignores it.)
* **Not trusted at all:** the solver (`Solver.lean`), the SGF reader (`Sgf.lean`) and the
  emitter. A solver bug can only make a proof fail to check. The SGF reader decides which
  moves appear in the statement, so compare `fromState`, `moves` and `move` in a proof file
  with the record (the file header also lists the moves in Go notation).
  `Tests.lean` (`lake exe gotests`) still compares the bitboard operations with a naive
  coordinate-based implementation on 1.4 million random cases; since `Bridge/` proves
  them correct, this is now only a test of the test.

## How it works

* **Specification** (`Spec.lean`): the rules as relations (`Cleared b c b'`,
  `AfterMove b c p b'`, `Turn s m s'`, `HasScore b c k`), so that nothing needs to be
  computable; reaching is an inductive definition (a path), a score is the length of a
  list without repetitions of the points that count.
* **Bitboards** (`Bitboard.lean`, `BitGame.lean`): boards are pairs of bitmasks (`Nat`),
  so that Lean's kernel, which has native (GMP) arithmetic on natural numbers, can compute
  with them. Reaching grows a set round by round, with at most `n · n` rounds (fuel).
* **Bridge** (`Bridge/`): point `⟨row, column⟩` is bit `row · n + column`. `Bits.lean`
  proves what the shifts and masks compute (the neighbours of a set), `Grow.lean` that
  `n · n` rounds always suffice and that the result is exactly the set of points with a
  path, `Board.lean` that clearing, moves and scoring on well-formed bitboards are those
  of the specification, and `Game.lean` that turns, game records and strategies carry
  over. Its last two theorems, `moveWins_of_check` and `moveNotWinning_of_check`, are what
  every generated proof applies.
* **Certificates** (`Cert.lean`): a strategy tree — at the winner's turns one move, at
  the loser's turns one subtree per legal move. `check` verifies a tree by computation;
  `check_sound` proves that a tree that passes really gives `Forces`.
* **Fast kernel evaluation** (`Fast.lean`): the checker runs on versions of the bitboard
  functions written with the kernel's native operations (`Nat.land`, `Nat.beq`, …) and
  explicit recursors (`Nat.rec`, `List.rec`), which the kernel evaluates several times
  faster than ordinary definitions; each is proved equal to its `Bitboard.lean` counterpart.
* **Solver** (`Solver.lean`): proof-number search on exact game states (superko history
  included), with 64-bit boards; the certificate is read off the search tree, choosing the
  smallest proof at the winner's turns. With `--reuse`, a certificate found for a
  position is reused when the same position (board, player, passes) is reached by another
  move order — after re-checking it with the trusted checker against the new history, so
  the answer stays exact. This shrinks the search tree a lot (about 9× on the hardest
  example) at the price of larger certificates, which a final minimisation pass partly
  undoes. `auto` (the default) first tries without reuse and switches to reuse only when
  the search tree exceeds 5 million nodes.
* **Split proofs** (`Cert.hole`, `Emit.lean`): the kernel's memory grows with the size of
  the computation in one theorem (about 140 kB per certificate node on 4×4) and is freed
  after each theorem. Large certificates are therefore cut into chunks: each chunk is a
  lemma `hole_k : Forces … state_k` about the state reached by a path of moves, and the tree
  above it contains `Cert.hole`, which the checker accepts only for states whose lemma is
  supplied. A 79 000-node certificate that ran out of memory (11 GB) as one theorem checks
  in 3 GB as 16 theorems. With `--modules`, every chunk is its own module (importing the
  chunks it uses), so independent chunks are checked in parallel by
  `scripts/check-modules.py`, which runs as many jobs as cores and memory allow (about
  1.5 GB per job). Note that a module imported from a compiled `.olean` file is not
  re-checked by Lean; the script compiles every module itself, from scratch, in one run.

## Limits

Because of positional superko, the outcome of a position can depend on the whole history,
so positions reached by different move orders are different states and a certificate is
a *tree*. Its size grows quickly towards the start of the game, and so do search memory
(about 200 bytes per search node) and kernel time (about 2 ms per certificate node on
4×4). See [Results](#results) for where the frontier currently is: in the 4×4 example
game, moves 6–13 are decided and proved, moves 1–5 are out of reach on a 15 GB machine.

## Results

All numbers below are from one run of the bash scripts that `scripts/verify-all.py` and
`scripts/check-proofs.py` have replaced (machine: 16 cores, 15 GB RAM); **every proof
passed**, with axioms exactly `[propext, Quot.sound]`. That run predates the specification (proofs were then stated
about the bitboard rules); the search and the kernel's computation are unchanged, and
spot checks after the change give the same costs (3×3 opening B2: 3.0 s, 0.9 GB;
`setup4x4` moves 1–4: at most 8.2 s, 1.6 GB). The proofs in `docs/proofs/`
come from a later run with the specification (December 2026), on the same machine: all 25
pass (`docs/proofs/check.log`).

### Agreement with known values

* 2×2: Black's first move wins at komi 0 (`tiny2x2`, move 1) and does not win at komi 1
  (`open2x2_komi1`): the value of 2×2 is Black + 1.
* 3×3: the centre opening B2 wins at komi 8.5 (`gocert examples/open3x3.sgf --komi 8.5`,
  certificate 6653 nodes, kernel 12.7 s): Black takes the whole board, the known value
  Black + 9.

### Small boards

| record | moves | result |
|---|---|---|
| `tiny2x2` (2×2, komi 0) | 1–5 | all decided and proved, each < 1 s |
| `open2x2_komi1` | 1 | A2 not winning (komi 1) |
| `game3x3` (3×3, komi 0) | 1–7 | all decided and proved; the opening B2 needs a 2625-node certificate (search 0.2 s, kernel 3.7 s) |
| `setup4x4` (4×4 with setup stones, komi 0.5, White first) | 1–4 | all decided and proved (kernel ≤ 10 s each); Black's move 2 is winning, Black's final pass is not |

### A 4×4 game (`examples/game4x4.sgf`, komi 0, 13 turns)

| move | turn | verdict | certificate (nodes / theorems) | search | kernel check |
|---|---|---|---|---|---|
| 13 | Black pass | winning | 1 / 1 | 0 s | 0.3 s |
| 12 | White pass | not winning | 2 / 1 | 0 s | 0.3 s |
| 11 | Black A3 | winning | 4 823 / 1 | 1 s (0.5 M nodes) | 9.9 s, 1.5 GB |
| 10 | White A1 | not winning | 1 883 / 1 | 1 s (0.6 M nodes) | 5.3 s, 1.0 GB |
| 9 | Black D1 | winning | 78 955 / 16 | 64 s (21 M nodes) | 177 s, 3.0 GB (82 s with `--modules`, 7 jobs) |
| 8 | White B1 | not winning | 4 905 / 1 | 5 s (1.9 M nodes) | 11.7 s, 1.6 GB |
| 7 | Black A2 | winning | 44 441 / 8 | 31 s (9.1 M nodes) | 100 s, 2.6 GB |
| 6 | White C1 | not winning | 80 347 / 14 | 230 s (14.9 M nodes, with reuse) | 174 s, 3.2 GB |
| 5–1 | | not decided | | search tree exceeded the memory-based limit (33–42 M nodes), with and without reuse | |

Roughly, every move further from the end multiplies the search by about 7 and the
certificate by about 2–10.

## Repository layout

| file | role |
|---|---|
| `LeanGo/Spec.lean` | the rules: the specification, the only file to read |
| `LeanGo/SpecFacts.lean` | sanity facts about the specification (determinism, `Forces.meet`) |
| `LeanGo/Bitboard.lean` | the rules on bitboards (implementation) |
| `LeanGo/BitGame.lean` | `Forces`, `MoveWins`, `MoveNotWinning` on bitboards |
| `LeanGo/Fast.lean` | kernel-friendly implementation, proved equal to `Bitboard.lean` |
| `LeanGo/Bridge/` | proof that the bitboard implementation agrees with the specification |
| `LeanGo/Cert.lean` | certificates, checker, soundness |
| `LeanGo/Solver.lean` | proof-number search (untrusted) |
| `LeanGo/Sgf.lean` | SGF reader (untrusted) |
| `LeanGo/Emit.lean` | writes proof files |
| `Main.lean` | the `gocert` program |
| `Tests.lean` | bitboard cross-checks against a naive implementation (`lake exe gotests`) |
| `Bench.lean` | micro-benchmarks of compiled primitives (`lake exe gobench`) |
| `scripts/check-proofs.py` | kernel-check proof files (time, memory, axioms) |
| `scripts/check-modules.py` | kernel-check a proof written with `--modules`, in parallel |
| `scripts/verify-all.py` | decide every move of some records and check all proofs |
| `viewer/` | SGF viewer and self-play board with gocert commentary (`goviewer.py`, `index.html`) |
| `examples/` | small SGF records |
| `docs/` | the static page (`index.html`, `data.js`) and its proofs (`proofs/`), for GitHub Pages |
| `scripts/test.py` | test `gocert`, `check-proofs.py` and the viewer; GitHub runs it on Linux, macOS and Windows after every push (`.github/workflows/test.yml`) |
| `scripts/build-site.py` | decide the example moves, check the proofs, write `docs/data.js` (with `scripts/site-data.py`) |
