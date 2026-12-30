import LeanGo

/-!
# `gocert`: is a move winning? With a Lean proof.

```
lake exe gocert GAME.sgf [--move K] [--komi X] [--out DIR]
```

For each listed move of the game record (1-based, e.g. `--move 7`, `--move 6-13`,
`--move 3,5,7`; all moves if `--move` is omitted) the program
decides, under Tromp-Taylor rules, whether the player who made the move can force a
strict win afterwards, given everything that happened before (superko history).
It prints the verdict and writes a Lean file `DIR/<game>_m<K>.lean` (default `DIR = out`)
whose theorem `GoProof.move_wins : Spec.MoveWins …` or `GoProof.move_not_winning :
Spec.MoveNotWinning …` proves the verdict from the rules as specified in
`LeanGo/Spec.lean`.
Check a proof with `lake env lean DIR/<game>_m<K>.lean`.

`--komi X` overrides the komi of the record (`KM`, default 0); half points are allowed.
-/

open Go

structure Options where
  file : String := ""
  /-- the moves to decide (1-based); empty = all -/
  moves : List Nat := []
  komi : Option String := none
  outDir : String := "out"
  verbose : Bool := false
  /-- certificate subtrees larger than this become separate lemmas -/
  chunk : Nat := 8000
  reuse : ReuseMode := .auto
  maxNodes : Option Nat := none
  /-- write the proof as a directory of modules (for parallel checking) -/
  modules : Bool := false

def usage : String :=
  "usage: gocert GAME.sgf [--move LIST] [--komi X] [--out DIR] [--chunk N] [--reuse auto|always|never] [--max-nodes N] [--modules] [--verbose]"

/-- `7`, `6-13`, `3,5,7`, or combinations like `1,6-8`. -/
def parseMoves (spec : String) : Option (List Nat) := do
  let parts ← (spec.splitOn ",").mapM fun part =>
    match part.splitOn "-" with
    | [a] => a.toNat?.map ([·])
    | [a, b] => do
      let a ← a.toNat?
      let b ← b.toNat?
      pure ((List.range (b + 1 - a)).map (· + a))
    | _ => none
  return parts.flatten

def parseArgs : List String → Options → Except String Options
  | [], o => if o.file == "" then .error usage else .ok o
  | "--move" :: spec :: rest, o => match parseMoves spec with
    | some ks => parseArgs rest { o with moves := o.moves ++ ks }
    | none => .error s!"bad move list {spec} (examples: 7, 6-13, 3,5,7)"
  | "--komi" :: x :: rest, o => parseArgs rest { o with komi := some x }
  | "--out" :: d :: rest, o => parseArgs rest { o with outDir := d }
  | "--verbose" :: rest, o => parseArgs rest { o with verbose := true }
  | "--reuse" :: m :: rest, o => match m with
    | "auto" => parseArgs rest { o with reuse := .auto }
    | "always" => parseArgs rest { o with reuse := .always }
    | "never" => parseArgs rest { o with reuse := .never }
    | _ => .error s!"--reuse takes auto, always or never"
  | "--modules" :: rest, o => parseArgs rest { o with modules := true }
  | "--max-nodes" :: k :: rest, o => match k.toNat? with
    | some k => parseArgs rest { o with maxNodes := some k }
    | none => .error s!"bad node limit {k}"
  | "--chunk" :: k :: rest, o => match k.toNat? with
    | some k => parseArgs rest { o with chunk := k }
    | none => .error s!"bad chunk size {k}"
  | f :: rest, o =>
    if f.startsWith "--" then .error s!"unknown option {f}\n{usage}"
    else parseArgs rest { o with file := f }

/-- The file name in `path` without `.sgf` (on Windows, `\` separates directories too). -/
def baseName (path : String) : String :=
  let f := (System.FilePath.mk path).fileName.getD path
  if f.endsWith ".sgf" then (f.dropEnd 4).toString else f

/-- Decide one move and write its proof. Returns false on failure. -/
def doMove (o : Options) (g : Sgf.Game) (r : Rules) (k : Nat) : IO Bool := do
  let n := r.size
  let start := State.start g.start g.first
  let prefix_ := (g.moves.take (k - 1)).map (·.2)
  let (mover, m) := g.moves[k - 1]!
  let label := s!"move {k} ({Emit.colorName mover} {Emit.moveName n m})"
  let some s := replay r start prefix_
    | IO.println s!"{label}: an earlier turn is illegal or comes after the end of the game"; return false
  if s.over then
    IO.println s!"{label}: the game is already over"; return false
  if !isLegal r s m then
    IO.println s!"{label}: illegal under Tromp-Taylor rules (occupied point or superko)"; return false
  let t0 ← IO.monoMsNow
  let (outcome, stats) ← solve r mover (play r s m) (if o.verbose then 10000 else 0) o.reuse o.maxNodes
  let t1 ← IO.monoMsNow
  let (winning, cert) := match outcome with
    | .win c => (true, c)
    | .loss c => (false, c)
  -- sanity check with the same checker the kernel will run
  let fuel := cert.depth + 1
  let ok := if winning then checkMoveWins r start prefix_ m mover [] fuel cert
    else checkMoveNotWinning r start prefix_ m mover [] fuel cert
  if !ok then
    IO.println s!"{label}: INTERNAL ERROR: the certificate does not pass the checker"; return false
  let claim : Emit.Claim := {
    sgfFile := o.file, moveNumber := k, rules := r, start, prefix_, move := m,
    mover, winning, cert }
  IO.FS.createDirAll o.outDir
  let base := s!"{baseName o.file}_m{k}"
  let path ← if o.modules then do
      for (rel, content) in ← Emit.renderModules claim o.chunk base do
        let p : System.FilePath := o.outDir / rel
        if let some dir := p.parent then IO.FS.createDirAll dir
        IO.FS.writeFile p content
      pure s!"{o.outDir}/{Emit.moduleName base}/ (check with python3 scripts/check-modules.py {o.outDir} {Emit.moduleName base})"
    else do
      let path := s!"{o.outDir}/{base}.lean"
      IO.FS.writeFile path (← Emit.renderFile claim o.chunk)
      pure path
  let verdict := if winning then "WINNING" else "not winning"
  IO.println s!"{label}: {verdict} for {Emit.colorName mover}  [certificate {cert.size} nodes, depth {cert.depth}; search tree {stats.nodes} nodes{if stats.reuse then " (with reuse)" else ""}, {t1 - t0} ms] -> {path}"
  return true

def main (args : List String) : IO UInt32 := do
  let o ← match parseArgs args {} with
    | .ok o => pure o
    | .error e => IO.eprintln e; return 2
  let text ← IO.FS.readFile o.file
  let g ← match Sgf.parseGame text with
    | .ok g => pure g
    | .error e => IO.eprintln s!"{o.file}: {e}"; return 2
  let komi2 ← match o.komi with
    | some x => match Sgf.parseKomi2 x with
      | .ok k => pure k
      | .error e => IO.eprintln e; return 2
    | none => pure g.komi2
  let r : Rules := { size := g.size, komi2 := komi2 }
  IO.println s!"{o.file}: {g.size}×{g.size}, komi {Emit.komiText komi2}, {g.moves.length} turns, {Emit.colorName g.first} first"
  let ks := if o.moves.isEmpty then (List.range g.moves.length).map (· + 1) else o.moves
  let mut allOk := true
  let mut done := 0
  for k in ks do
    if k == 0 || k > g.moves.length then
      IO.eprintln s!"move {k} does not exist (the record has {g.moves.length} turns)"
      allOk := false
    else
      let ok ← try doMove o g r k catch e => do
        IO.println s!"move {k}: failed: {e}"
        pure false
      if ok then done := done + 1
      allOk := allOk && ok
  if ks.length > 1 then
    IO.println s!"{done} of {ks.length} moves decided; check the proofs with python3 scripts/check-proofs.py {o.outDir}/{baseName o.file}_m*.lean"
  return (if allOk then 0 else 1)
