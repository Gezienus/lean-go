/-!
# The rules of Go (Tromp-Taylor): the specification

This file is the part of the project that a human has to read and check. Every theorem
that `gocert` produces is a statement about the definitions in this file, and nothing
here is shaped by how the program computes: there are no bitmasks, no fuel and no
search limits. The fast implementation used for the proofs (`Bitboard.lean`, `Fast.lean`,
`Cert.lean`) is proved to agree with these definitions in `Bridge/`.

The rules, from John Tromp and Bill Taylor, "The Logical Rules of Go":

1. Go is played on an `n × n` grid of points, by two players called Black and White.
2. Each point on the grid may be coloured black, white or empty.
3. A point `P`, not coloured `C`, is said to *reach* `C`, if there is a path of
   (vertically or horizontally) adjacent points of `P`'s colour from `P` to a point of
   colour `C`.
4. *Clearing* a colour is the process of emptying all points of that colour that don't
   reach empty.
5. Starting with an empty grid, the players alternate turns, starting with Black.
6. A turn is either a pass; or a move that doesn't repeat an earlier grid colouring
   (positional superko).
7. A move consists of colouring an empty point one's own colour; then clearing the
   opponent colour, and then clearing one's own colour.
8. The game ends after two consecutive passes.
9. A player's score is the number of points of her colour, plus the number of empty
   points that reach only her colour.
10. The player with the higher score at the end of the game is the winner. Equal scores
    result in a tie.

Two parameters are added: *komi*, a number of points added to White's score, and the
starting position, so that a game may start from a position with stones on it (or with
White to move), as game records sometimes do.

Each definition below names the rule it formalises.
-/

namespace Go

/-- The two players, and the colours of their stones (rule 1). -/
inductive Color where
  | black
  | white
deriving DecidableEq, Repr, Inhabited

/-- The other player. -/
def Color.opp : Color → Color
  | .black => .white
  | .white => .black

namespace Spec

/-! ## The board (rules 1–2) -/

/-- A point of the `n × n` grid, given by its row and its column, both counted from 0.
Row 0 is the top row and column 0 the left column. -/
structure Point (n : Nat) where
  row : Fin n
  col : Fin n
deriving DecidableEq, Repr

variable {n : Nat}

/-- Two numbers differ by one. -/
def NextTo (a b : Fin n) : Prop := a.val + 1 = b.val ∨ b.val + 1 = a.val

/-- Two points are adjacent if they are neighbours in a row or in a column. -/
def Adjacent (p q : Point n) : Prop :=
  (p.row = q.row ∧ NextTo p.col q.col) ∨ (p.col = q.col ∧ NextTo p.row q.row)

/-- A board gives the colour of every point: `some c` for a stone of colour `c`,
`none` for an empty point (rule 2). -/
abbrev Board (n : Nat) := Point n → Option Color

/-- The empty board. -/
def Board.empty : Board n := fun _ => none

/-- The board with the given stones on it and all other points empty. -/
def Board.ofList (stones : List (Point n × Color)) : Board n :=
  fun p => stones.lookup p

/-- Board `b` with point `p` coloured `c`. -/
def Board.put (b : Board n) (p : Point n) (c : Color) : Board n :=
  fun q => if q = p then some c else b q

/-! ## Reaching and clearing (rules 3–4) -/

/-- `Reaches b C p`: on board `b` there is a path of adjacent points, all of the colour
of `p`, from `p` to a point of colour `C` (rule 3; here a colour is `some` colour of
stone, or `none` for empty). Either `p` is next to a point of colour `C`, or `p` is next
to a point `q` of its own colour that reaches `C`. -/
inductive Reaches (b : Board n) (C : Option Color) : Point n → Prop
  | adjacent {p q : Point n} : Adjacent p q → b q = C → Reaches b C p
  | step {p q : Point n} : Adjacent p q → b q = b p → Reaches b C q → Reaches b C p

/-- A stone of colour `c` that is removed when colour `c` is cleared: it does not reach
an empty point. -/
def Dies (b : Board n) (c : Color) (p : Point n) : Prop :=
  b p = some c ∧ ¬ Reaches b none p

/-- `Cleared b c b'`: `b'` is board `b` after clearing colour `c` (rule 4). The stones
that die are removed; every other point keeps its colour. -/
def Cleared (b : Board n) (c : Color) (b' : Board n) : Prop :=
  ∀ p, (Dies b c p → b' p = none) ∧ (¬ Dies b c p → b' p = b p)

/-! ## Moves (rule 7) -/

/-- `AfterMove b c p b'`: when `c` colours point `p` of board `b`, then the opponent's
colour is cleared, and then `c`'s own colour, the result is `b'` (rule 7). -/
def AfterMove (b : Board n) (c : Color) (p : Point n) (b' : Board n) : Prop :=
  ∃ b₂, Cleared (b.put p c) c.opp b₂ ∧ Cleared b₂ c b'

/-! ## Turns and the course of a game (rules 5, 6, 8) -/

/-- The state of a game. -/
structure State (n : Nat) where
  /-- the current board -/
  board : Board n
  /-- whose turn it is -/
  toMove : Color
  /-- the number of consecutive passes just played -/
  passes : Nat
  /-- every board that has occurred, the current one included (for superko, rule 6) -/
  history : List (Board n)

/-- The state before the first turn. Rule 5 is `State.start Board.empty .black`. -/
def State.start (b : Board n) (first : Color) : State n :=
  { board := b, toMove := first, passes := 0, history := [b] }

/-- The game is over after two consecutive passes (rule 8). No turn is allowed after
that, so a game never has more than two consecutive passes. -/
def State.Over (s : State n) : Prop := s.passes = 2

/-- A turn: a pass, or a move at a point. -/
inductive Move (n : Nat) where
  | pass
  | place (p : Point n)
deriving DecidableEq, Repr

/-- `Turn s m s'`: in state `s`, the turn `m` is allowed and leads to state `s'` (rule 6).
No turn is allowed once the game is over. A pass is always allowed. A move must be on an
empty point, and the board after it must not have occurred before (positional superko).
After a turn the other player is to move. -/
inductive Turn : State n → Move n → State n → Prop
  | pass {s : State n} : ¬ s.Over →
      Turn s .pass { s with toMove := s.toMove.opp, passes := s.passes + 1 }
  | place {s : State n} {p : Point n} {b : Board n} : ¬ s.Over →
      s.board p = none → AfterMove s.board s.toMove p b → b ∉ s.history →
      Turn s (.place p) { board := b, toMove := s.toMove.opp, passes := 0,
                          history := b :: s.history }

/-- `Replay s moves s'`: playing the turns `moves`, one after the other, from state `s`
is allowed and leads to state `s'`. -/
inductive Replay : State n → List (Move n) → State n → Prop
  | nil (s : State n) : Replay s [] s
  | cons {s s₁ s₂ : State n} {m : Move n} {ms : List (Move n)} :
      Turn s m s₁ → Replay s₁ ms s₂ → Replay s (m :: ms) s₂

/-! ## Score and winner (rules 9–10) -/

/-- A point counts for colour `c`: it has a stone of colour `c`, or it is empty and
reaches `c` but not the other colour (rule 9). -/
def CountsFor (b : Board n) (c : Color) (p : Point n) : Prop :=
  b p = some c ∨ (b p = none ∧ Reaches b (some c) p ∧ ¬ Reaches b (some c.opp) p)

/-- `HasScore b c k`: colour `c` scores `k` points on board `b`, i.e. exactly `k` points
count for `c`. (Some list without repetitions contains exactly the points that count for
`c`, and its length is `k`.) -/
def HasScore (b : Board n) (c : Color) (k : Nat) : Prop :=
  ∃ l : List (Point n), l.Nodup ∧ (∀ p, p ∈ l ↔ CountsFor b c p) ∧ l.length = k

/-- `Wins komi2 b c`: colour `c` wins on the final board `b` (rule 10), komi being added
to White's score. Komi is given in half points, `komi2 = 2 · komi`, so that a komi of
5.5 is `komi2 = 11`. A tie is a win for neither player. -/
def Wins (komi2 : Int) (b : Board n) (c : Color) : Prop :=
  ∃ bScore wScore : Nat, HasScore b .black bScore ∧ HasScore b .white wScore ∧
    match c with
    | .black => 2 * (bScore : Int) > 2 * wScore + komi2
    | .white => 2 * (bScore : Int) < 2 * wScore + komi2

/-! ## Winning moves -/

/-- `Forces P goal s`: from state `s`, player `P` has a strategy that ends the game on a
board satisfying `goal`, whatever the opponent does:
* the game is over and the board satisfies `goal`; or
* it is `P`'s turn, and `P` has a turn after which `P` can still force `goal`; or
* the game is not over, it is the opponent's turn, and after *every* turn the opponent
  is allowed to make, `P` can still force `goal`.

This is an inductive definition, so a proof of `Forces` is a finite strategy tree:
the game ends after finitely many turns in every play that follows the strategy. -/
inductive Forces (P : Color) (goal : Board n → Prop) : State n → Prop
  | over {s : State n} : s.Over → goal s.board → Forces P goal s
  | mine {s s' : State n} {m : Move n} :
      s.toMove = P → Turn s m s' → Forces P goal s' → Forces P goal s
  | theirs {s : State n} : ¬ s.Over → s.toMove ≠ P →
      (∀ m s', Turn s m s' → Forces P goal s') → Forces P goal s

/-- Player `P` can make sure to win from state `s`. -/
def CanWin (komi2 : Int) (P : Color) (s : State n) : Prop :=
  Forces P (fun b => Wins komi2 b P) s

/-- After the turns `moves` from state `fromState`, the turn `m` is allowed and *winning*:
afterwards, the player who made it can make sure to win. -/
def MoveWins (komi2 : Int) (fromState : State n) (moves : List (Move n)) (m : Move n) :
    Prop :=
  ∃ s s', Replay fromState moves s ∧ Turn s m s' ∧ CanWin komi2 s.toMove s'

/-- After the turns `moves` from state `fromState`, the turn `m` is allowed but *not
winning*: afterwards, the opponent can prevent the player who made it from winning. (A
tie counts as not winning.) -/
def MoveNotWinning (komi2 : Int) (fromState : State n) (moves : List (Move n))
    (m : Move n) : Prop :=
  ∃ s s', Replay fromState moves s ∧ Turn s m s' ∧
    Forces s.toMove.opp (fun b => ¬ Wins komi2 b s.toMove) s'

end Spec
end Go
