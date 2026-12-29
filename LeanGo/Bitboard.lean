import LeanGo.Spec

/-!
# Go on bitboards: the implementation of the rules

The rules are specified in `Spec.lean`. This file implements them for computation:
it is what Lean's kernel evaluates when it checks a proof produced by `gocert`.
`Bridge/` proves that it agrees with the specification, so nothing here needs to be
trusted or read in order to understand what a generated theorem says.

## Representation

A point is a number `i < n * n`; point `i` is in row `i / n` and column `i % n`
(the point `⟨i / n, i % n⟩` of the specification).
A *set of points* is a natural number used as a bitmask: point `i` is in the set
iff bit `i` is set. A board is a pair of such sets, one per colour.

Bitmasks are used because Lean's kernel computes with natural numbers natively
(using GMP), which makes kernel-checked proofs about game trees feasible. The
recursions `grow` and `count` take a *fuel* argument, a bound on the number of rounds,
because the kernel evaluates structural recursion on a number efficiently; the bounds
used are always large enough (proved in `Bridge/`).
`Tests.lean` also cross-checks every primitive against a naive implementation written
with lists and explicit coordinates.
-/

namespace Go

/-! ## Boards, moves -/

/-- A board: the set of points with a black stone and the set with a white stone.
A well-formed board has disjoint sets inside the grid; `play` preserves this. -/
structure Board where
  black : Nat
  white : Nat
deriving DecidableEq, Repr, Inhabited, Hashable

def Board.empty : Board := ⟨0, 0⟩

def Board.stones (b : Board) : Color → Nat
  | .black => b.black
  | .white => b.white

/-- A turn: pass, or put a stone on point `i`. -/
inductive Move where
  | pass
  | play (i : Nat)
deriving DecidableEq, Repr, Inhabited

/-- The parameters of the game: board size and komi.
Komi is given in *half points* so that e.g. a komi of 5.5 is `komi2 := 11`. -/
structure Rules where
  size : Nat
  komi2 : Int
deriving Repr, Inhabited

/-! ## Sets of points as bitmasks -/

section Bitmasks
variable (n : Nat)

/-- The set of all `n * n` points. -/
def full : Nat := 2 ^ (n * n) - 1

/-- The singleton set `{i}`. -/
def single (i : Nat) : Nat := 2 ^ i

/-- Membership: is point `i` in the set `S`? -/
def mem (i S : Nat) : Bool := S.testBit i

/-- The points of column 0, i.e. bits `0, n, 2n, …`.
This is the base-`2^n` repunit `1 + 2^n + 2^(2n) + … = (2^(n·n) - 1) / (2^n - 1)`. -/
def col0 : Nat := full n / (2 ^ n - 1)

/-- The points of the last column `n - 1`. -/
def colLast : Nat := col0 n <<< (n - 1)

/-- The complement of a set within the grid. -/
def compl (S : Nat) : Nat := full n ^^^ (S &&& full n)

/-- Each point of `S` moved one column to the left (points in column 0 drop out). -/
def shiftW (S : Nat) : Nat := (S &&& compl n (col0 n)) >>> 1
/-- Each point of `S` moved one column to the right (points in the last column drop out). -/
def shiftE (S : Nat) : Nat := (S &&& compl n (colLast n)) <<< 1
/-- Each point of `S` moved one row up (points in row 0 drop out). -/
def shiftN (S : Nat) : Nat := (S &&& full n) >>> n
/-- Each point of `S` moved one row down (points in the last row drop out). -/
def shiftS (S : Nat) : Nat := (S <<< n) &&& full n

/-- The set of points adjacent (horizontally or vertically) to some point of `S`. -/
def nhbrs (S : Nat) : Nat := shiftW n S ||| shiftE n S ||| shiftN n S ||| shiftS n S

/-- Grow `seed` inside `allowed`: repeatedly add the points of `allowed` that are
adjacent to the current set, until nothing changes or the fuel runs out.
With fuel `n * n` the fixpoint is always reached (each round adds a point).
The result is the set of points of `allowed` connected to `seed ∩ allowed`
by a path inside `allowed`. -/
def grow : (fuel : Nat) → (seed allowed : Nat) → Nat
  | 0, seed, _ => seed
  | fuel + 1, seed, allowed =>
    let next := (seed ||| nhbrs n seed) &&& allowed
    if next == seed then seed else grow fuel next allowed

/-- `reaching n S T`: the points of `S` that reach `T`, i.e. from which there is a path
of adjacent points inside `S` ending next to a point of `T`. -/
def reaching (S T : Nat) : Nat := grow n (n * n) (S &&& nhbrs n T) S

/-- The number of points in a set (counting the first `n * n` bits). -/
def count : (fuel : Nat) → Nat → Nat
  | 0, _ => 0
  | fuel + 1, S => S % 2 + count fuel (S / 2)

end Bitmasks

/-! ## Boards -/

section Boards
variable (n : Nat)

/-- The empty points of a board. -/
def emptyPts (b : Board) : Nat := compl n (b.black ||| b.white)

/-- Replace the stones of colour `c` by `S`. -/
def Board.setStones (b : Board) : Color → Nat → Board
  | .black, S => { b with black := S }
  | .white, S => { b with white := S }

/-- Clearing colour `c`: remove all stones of colour `c` that do not reach an empty point. -/
def clear (b : Board) (c : Color) : Board :=
  b.setStones c (reaching n (b.stones c) (emptyPts n b))

/-- A move by `c` at point `i` (assumed empty): colour it, clear the opponent, clear yourself. -/
def placeStone (b : Board) (c : Color) (i : Nat) : Board :=
  let b₁ := b.setStones c (b.stones c ||| single i)
  let b₂ := clear n b₁ c.opp
  clear n b₂ c

/-- Score of colour `c`: its stones plus the empty points that reach only `c`. -/
def score (b : Board) (c : Color) : Nat :=
  let e := emptyPts n b
  let mine := reaching n e (b.stones c)
  let theirs := reaching n e (b.stones c.opp)
  count (n * n) (b.stones c ||| (mine &&& compl n theirs))

end Boards

/-! ## Game states and turns -/

/-- A game state: the board, who is to move, how many consecutive passes have just
been played, and every board that has occurred so far (for positional superko). -/
structure State where
  board : Board
  toMove : Color
  passes : Nat
  history : List Board
deriving Repr, Inhabited

/-- The state before the first turn, from a starting board (normally empty). -/
def State.start (b : Board) (first : Color) : State :=
  { board := b, toMove := first, passes := 0, history := [b] }

/-- The game is over after two consecutive passes. -/
def State.over (s : State) : Bool := s.passes ≥ 2

/-- Is the turn `m` legal in state `s`? A pass is always legal. A move must be on an
empty point of the grid and must not recreate any earlier board (positional superko).
(A suicide that removes only the stone just played recreates the current board,
so it is illegal by superko, exactly as in Tromp-Taylor.) -/
def isLegal (r : Rules) (s : State) : Move → Bool
  | .pass => true
  | .play i =>
    decide (i < r.size * r.size) &&
    mem i (emptyPts r.size s.board) &&
    !(s.history.contains (placeStone r.size s.board s.toMove i))

/-- Perform the turn `m` (legality is checked separately by `isLegal`). -/
def play (r : Rules) (s : State) : Move → State
  | .pass => { s with toMove := s.toMove.opp, passes := s.passes + 1 }
  | .play i =>
    let b := placeStone r.size s.board s.toMove i
    { board := b, toMove := s.toMove.opp, passes := 0, history := b :: s.history }

/-- All turns that could possibly be legal: pass and every point, in a fixed order. -/
def allMoves (r : Rules) : List Move :=
  .pass :: (List.range (r.size * r.size)).map Move.play

/-- The legal turns in state `s`, in the order of `allMoves`. -/
def legalMoves (r : Rules) (s : State) : List Move :=
  (allMoves r).filter (isLegal r s)

/-! ## Outcome -/

/-- Twice Black's margin of victory: `2 · (Black's score − White's score) − 2 · komi`.
Positive means Black wins, negative means White wins, zero is a draw. -/
def margin2 (r : Rules) (b : Board) : Int :=
  2 * ((score r.size b .black : Int) - (score r.size b .white : Int)) - r.komi2

/-- Does colour `c` win (strictly) on final board `b`? -/
def wins (r : Rules) (c : Color) (b : Board) : Bool :=
  match c with
  | .black => decide (margin2 r b > 0)
  | .white => decide (margin2 r b < 0)

/-! ## Game records -/

/-- Replay a sequence of turns from a state, failing if some turn is illegal or is
played after the game ended. -/
def replay (r : Rules) : State → List Move → Option State
  | s, [] => some s
  | s, m :: ms => if !s.over && isLegal r s m then replay r (play r s m) ms else none

end Go
