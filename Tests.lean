import LeanGo

/-!
# Cross-checking the bitboard rules against a naive implementation

The rules in `LeanGo/Bitboard.lean` uses bit tricks (shifts and masks). Here the same
rules are implemented in the most direct way — explicit coordinates, neighbour lists,
breadth-first search — and both are compared on many random positions and moves for
board sizes 1 to 6. Run with `lake exe gotests`.
-/

open Go

namespace Naive

/-- A naive board: one cell per point. -/
abbrev NBoard := Array (Option Color)

def neighbours (n i : Nat) : List Nat :=
  let r := i / n
  let c := i % n
  (if r > 0 then [i - n] else []) ++ (if r + 1 < n then [i + n] else []) ++
  (if c > 0 then [i - 1] else []) ++ (if c + 1 < n then [i + 1] else [])

/-- Points reachable from `i` through points whose content equals that of `i`. -/
def component (n : Nat) (b : NBoard) (i : Nat) : List Nat := Id.run do
  let colour := b[i]!
  let mut seen : Array Bool := Array.replicate (n * n) false
  let mut stack := [i]
  let mut out := []
  seen := seen.set! i true
  for _ in [0:n * n + 1] do
    match stack with
    | [] => break
    | p :: rest =>
      stack := rest
      out := p :: out
      for q in neighbours n p do
        if !seen[q]! && b[q]! == colour then
          seen := seen.set! q true
          stack := q :: stack
  return out

/-- Does point `i` reach content `target` (path through points of `i`'s own content)? -/
def reaches (n : Nat) (b : NBoard) (i : Nat) (target : Option Color) : Bool :=
  (component n b i).any fun p => (neighbours n p).any fun q => b[q]! == target

def clear (n : Nat) (b : NBoard) (c : Color) : NBoard := Id.run do
  let mut out := b
  for i in [0:n * n] do
    if b[i]! == some c && !reaches n b i none then
      out := out.set! i none
  return out

def placeStone (n : Nat) (b : NBoard) (c : Color) (i : Nat) : NBoard :=
  clear n (clear n (b.set! i (some c)) c.opp) c

def score (n : Nat) (b : NBoard) (c : Color) : Nat := Id.run do
  let mut s := 0
  for i in [0:n * n] do
    if b[i]! == some c then s := s + 1
    else if b[i]! == none && reaches n b i (some c) && !reaches n b i (some c.opp) then
      s := s + 1
  return s

def toBoard (n : Nat) (b : NBoard) : Board := Id.run do
  let mut bl := 0
  let mut wh := 0
  for i in [0:n * n] do
    if b[i]! == some .black then bl := bl ||| 2 ^ i
    if b[i]! == some .white then wh := wh ||| 2 ^ i
  return ⟨bl, wh⟩

end Naive

/-- A tiny linear congruential generator, so the tests are reproducible. -/
def nextRand (x : Nat) : Nat := (x * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

def main : IO UInt32 := do
  let mut seed := 12345
  let mut failures := 0
  let mut cases := 0
  for n in [1:9] do
    for _ in [0:3000] do
      -- random board
      let mut nb : Naive.NBoard := Array.replicate (n * n) none
      seed := nextRand seed
      let density := seed % 100
      for i in [0:n * n] do
        seed := nextRand seed
        let x := (seed >>> 20) % 100
        if x < density / 2 then nb := nb.set! i (some .black)
        else if x < density then nb := nb.set! i (some .white)
      -- naive positions may contain groups without liberties; normalise like a real game
      nb := Naive.clear n (Naive.clear n nb .black) .white
      let b := Naive.toBoard n nb
      -- scores
      for c in [Color.black, Color.white] do
        cases := cases + 1
        if score n b c != Naive.score n nb c then
          failures := failures + 1
          IO.println s!"score mismatch n={n} board={repr b} colour={repr c}"
        cases := cases + 1
        if Solver.score (Solver.Masks.make n) (Solver.B64.ofBoard b) c != Naive.score n nb c then
          failures := failures + 1
          IO.println s!"solver score mismatch n={n} board={repr b} colour={repr c}"
      -- every move on an empty point
      for i in [0:n * n] do
        if nb[i]! == none then
          for c in [Color.black, Color.white] do
            cases := cases + 1
            let got := placeStone n b c i
            let want := Naive.toBoard n (Naive.placeStone n nb c i)
            if got != want then
              failures := failures + 1
              IO.println s!"move mismatch n={n} board={repr b} {repr c} at {i}: {repr got} vs {repr want}"
            -- the solver's 64-bit implementation must agree too
            let M := Solver.Masks.make n
            cases := cases + 1
            if (Solver.placeStone M (Solver.B64.ofBoard b) c i).toBoard != want then
              failures := failures + 1
              IO.println s!"solver move mismatch n={n} board={repr b} {repr c} at {i}"
  IO.println s!"{cases} cases, {failures} failures"
  return (if failures == 0 then 0 else 1)
