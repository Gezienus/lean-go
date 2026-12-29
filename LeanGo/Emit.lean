import LeanGo.Solver
import Std.Data.HashMap

/-!
# Writing proofs as Lean source files

A generated file states `Spec.MoveWins …` or `Spec.MoveNotWinning …` for a concrete komi,
starting state, earlier moves and move, and proves it with `Bridge.moveWins_of_check` (or
the `NotWinning` analogue) and `decide +kernel`.

Large certificates are split: subtrees bigger than a chunk size become separate lemmas
`hole_k : Forces … state_k`, where `state_k` is the state reached from the root by a
path of moves, and are replaced by `Cert.hole` in the tree above them. Each theorem is
checked by the kernel separately, which keeps its memory use bounded.

Within one theorem, a subtree whose text exceeds a threshold gets its own `def`, and
identical subtrees share one definition.
-/

namespace Go.Emit

def colLetters : List Char := "ABCDEFGHJKLMNOPQRSTUVWXYZ".toList

/-- Human-readable point name in the usual Go style: column letter (skipping I),
row number counted from the bottom; e.g. on 4×4 point 0 is `A4`. -/
def pointName (n i : Nat) : String :=
  let row := i / n
  let col := i % n
  s!"{colLetters.getD col '?'}{n - row}"

def moveName (n : Nat) : Move → String
  | .pass => "pass"
  | .play i => pointName n i

/-- A point as written in the specification: `⟨row, column⟩`. -/
def pointLean (n i : Nat) : String := s!"⟨{i / n}, {i % n}⟩"

/-- A turn as written in the specification. -/
def specMoveLean (n : Nat) : Move → String
  | .pass => ".pass"
  | .play i => s!"(.place {pointLean n i})"

/-- A starting board as written in the specification. -/
def specBoardLean (n : Nat) (b : Board) : String :=
  let stones := (List.range (n * n)).filterMap fun i =>
    if b.black.testBit i then some s!"({pointLean n i}, .black)"
    else if b.white.testBit i then some s!"({pointLean n i}, .white)"
    else none
  if stones.isEmpty then "Spec.Board.empty"
  else s!"Spec.Board.ofList [{", ".intercalate stones}]"

def colorName : Color → String
  | .black => "Black"
  | .white => "White"

def moveLean : Move → String
  | .pass => ".pass"
  | .play i => s!"(.play {i})"

def colorLean : Color → String
  | .black => ".black"
  | .white => ".white"

def komiText (komi2 : Int) : String :=
  let a := komi2.natAbs
  let sign := if komi2 < 0 then "-" else ""
  s!"{sign}{a / 2}{if a % 2 == 1 then ".5" else ""}"

/-! ## Splitting a certificate into chunks -/

/-- A separately proved subtree. -/
structure Chunk where
  /-- moves from the root to the subtree, in order -/
  path : List Move
  cert : Cert
  /-- numbers of the chunks that appear as holes directly inside `cert` -/
  holes : List Nat
  size : Nat

/-- The result of splitting a subtree: new tree, its size, holes directly inside it. -/
structure Piece where
  cert : Cert
  size : Nat
  holes : List Nat
  /-- moves from the root to this subtree, reversed -/
  rpath : List Move
deriving Inhabited

/-- Turn a piece into a separate chunk and return the hole that replaces it. -/
def cut (out : IO.Ref (Array Chunk)) (p : Piece) : IO Piece := do
  let k := (← out.get).size
  out.modify (·.push { path := p.rpath.reverse, cert := p.cert, holes := p.holes, size := p.size })
  return { cert := .hole, size := 1, holes := [k], rpath := p.rpath }

/-- Split a certificate so that no theorem checks more than about `chunk` nodes: after
the children of a node have been split, if the node is still too big, its largest
children are cut off into separate chunks (collected, children before parents, in
`out`). `rpath` is the path from the root, reversed. -/
partial def split (r : Rules) (chunk : Nat) (out : IO.Ref (Array Chunk)) (s : State)
    (rpath : List Move) : Cert → IO Piece
  | .leaf => return { cert := .leaf, size := 1, holes := [], rpath }
  | .hole => return { cert := .hole, size := 1, holes := [], rpath }
  | .mine m next => do
    let mut p ← split r chunk out (play r s m) (m :: rpath) next
    if p.size + 1 > chunk && p.size > 1 then p ← cut out p
    return { cert := .mine m p.cert, size := p.size + 1, holes := p.holes, rpath }
  | .theirs cs => do
    let ms := legalMoves r s
    let mut kids : Array Piece := #[]
    for (m, ci) in ms.zip cs do
      kids := kids.push (← split r chunk out (play r s m) (m :: rpath) ci)
    let mut size := kids.foldl (fun a p => a + p.size) 1
    if size > chunk then
      -- cut the largest children until the node fits
      let order := (List.range kids.size).toArray.qsort (fun a b => kids[a]!.size > kids[b]!.size)
      for i in order do
        if size ≤ chunk then break
        let p := kids[i]!
        if p.size > 1 then
          size := size - p.size + 1
          kids := kids.set! i (← cut out p)
    return { cert := .theirs (kids.toList.map (·.cert)), size,
             holes := kids.foldl (fun a p => a ++ p.holes) [], rpath }

/-! ## Rendering -/

structure EmitState where
  names : Std.HashMap String String := {}
  defs : Array (String × String) := #[]

/-- Render a certificate; subtrees longer than `threshold` characters become definitions
named `{pre}_{k}`. -/
partial def certLean (pre : String) (threshold : Nat) : Cert → StateM EmitState String
  | .leaf => return ".leaf"
  | .hole => return ".hole"
  | c => do
    let body ← match c with
      | .mine m next => do
        let e ← certLean pre threshold next
        pure s!".mine {moveLean m} ({e})"
      | .theirs cs => do
        let es ← cs.mapM (certLean pre threshold)
        pure s!".theirs [{", ".intercalate es}]"
      | _ => pure ".leaf"
    if body.length ≤ threshold then return body
    let st ← get
    match st.names.get? body with
    | some name => return name
    | none =>
      let name := s!"{pre}_part{st.defs.size}"
      set { st with names := st.names.insert body name, defs := st.defs.push (name, body) }
      return name

/-- A certificate as Lean definitions: auxiliary defs, then `def name : Cert := …`. -/
def certDefs (name : String) (c : Cert) (threshold : Nat := 2000) : String :=
  let (e, st) := (certLean name threshold c).run {}
  let aux := String.join (st.defs.toList.map fun (n, body) => s!"def {n} : Cert := {body}\n\n")
  s!"{aux}def {name} : Cert := {e}\n"

/-- `allForces_cons hole_a (allForces_cons hole_b allForces_nil)` -/
def holesProof (holes : List Nat) : String :=
  holes.foldr (fun k acc => s!"(allForces_cons hole_{k} {acc})") "allForces_nil"

def holesList (holes : List Nat) : String :=
  "[" ++ ", ".intercalate (holes.map (s!"state_{·}")) ++ "]"

structure Claim where
  sgfFile : String
  moveNumber : Nat
  rules : Rules
  start : State
  prefix_ : List Move
  move : Move
  mover : Color
  winning : Bool
  cert : Cert

/-- Everything about a claim that both output formats need. -/
structure Prepared where
  cl : Claim
  n : Nat
  /-- the separately proved chunks, children before parents -/
  chunks : Array Chunk
  top : Cert
  topHoles : List Nat
  what : String
  verdict : String
  thmName : String
  stmt : String
  lemma : String
  /-- the player the certificate is for, and its goal -/
  owner : Color
  goal : String
  goalProp : String

def prepare (cl : Claim) (chunk : Nat) : IO Prepared := do
  let n := cl.rules.size
  let out ← IO.mkRef #[]
  let root : State := rootState cl.rules cl.start cl.prefix_ cl.move
  let topPiece ← split cl.rules chunk out root [] cl.cert
  return {
    cl, n, chunks := ← out.get, top := topPiece.cert, topHoles := topPiece.holes
    what := s!"move {cl.moveNumber} ({colorName cl.mover} {moveName n cl.move})"
    verdict := if cl.winning then s!"is winning for {colorName cl.mover}"
      else s!"is not winning for {colorName cl.mover}"
    thmName := if cl.winning then "move_wins" else "move_not_winning"
    stmt := if cl.winning then "Spec.MoveWins komi2 fromState moves move"
      else "Spec.MoveNotWinning komi2 fromState moves move"
    lemma := if cl.winning then "Bridge.moveWins_of_check"
      else "Bridge.moveNotWinning_of_check"
    owner := if cl.winning then cl.mover else cl.mover.opp
    goal := if cl.winning then "(Fast.wins rules mover)"
      else "(fun b => !Fast.wins rules mover b)"
    goalProp := if cl.winning then "(fun b => Fast.wins rules mover b = true)"
      else "(fun b => (!Fast.wins rules mover b) = true)" }

/-- The comment at the top of a generated file. -/
def header (p : Prepared) (note pieces : String) : String :=
  let cl := p.cl
  let movesHuman := " ".intercalate (cl.prefix_.map (moveName p.n))
  s!"/-!
Generated by `gocert`; do not edit.{note}

Game record : {cl.sgfFile}
Claim       : {p.what} {p.verdict}.
Statement   : `{p.stmt}`, with the rules as defined in
              `LeanGo/Spec.lean` (the only definitions that need to be read).
Rules       : Tromp-Taylor, {p.n}×{p.n} board, komi {komiText cl.rules.komi2} (komi2 = {cl.rules.komi2}).
Earlier turns: {if movesHuman == "" then "(none)" else movesHuman}
Certificate : strategy for {colorName p.owner}, {cl.cert.size} nodes, depth {cl.cert.depth}.{pieces}
-/
"

/-- The definitions of the claim: komi, starting state, earlier turns, move, mover (in the terms of
the specification, `LeanGo/Spec.lean`), and the rules and root state on bitboards that
the certificate is checked against. -/
def claimDefs (p : Prepared) : String :=
  let cl := p.cl
  let names := cl.prefix_.map (moveName p.n)
  s!"/-- Komi in half points (komi {komiText cl.rules.komi2}). -/
def komi2 : Int := {cl.rules.komi2}

/-- The state before the first turn: the board, and who moves first. -/
def fromState : Spec.State {p.n} := Spec.State.start ({specBoardLean p.n cl.start.board}) {colorLean cl.start.toMove}

/-- The turns before the move in question{if names.isEmpty then "" else s!": {" ".intercalate names}"}. Points are `⟨row, column⟩`, counted from 0 at the top left. -/
def moves : List (Spec.Move {p.n}) := [{", ".intercalate (cl.prefix_.map (specMoveLean p.n))}]

/-- The move in question: {moveName p.n cl.move}. -/
def move : Spec.Move {p.n} := {specMoveLean p.n cl.move}

/-- The player who makes the move in question. -/
def mover : Color := {colorLean cl.mover}

/-! The certificate is checked on bitboards (`LeanGo/Bitboard.lean`); `LeanGo/Bridge/Game.lean` proves
that this establishes the statement above. -/

def rules : Rules := \{ size := {p.n}, komi2 := komi2 }

/-- The state right after the move in question, on bitboards. -/
def root : State :=
  rootState rules (Bridge.encodeState fromState) (moves.map Bridge.encodeMove) (Bridge.encodeMove move)
"

/-- Chunk `k`: the state it starts from, its certificate, and the lemma `hole_k`. -/
def chunkText (p : Prepared) (k : Nat) (ch : Chunk) : String :=
  let path := if ch.path.isEmpty then "the move" else " ".intercalate (ch.path.map (moveName p.n))
  s!"/-- The subtree after {path} ({ch.size} nodes). -/
def state_{k} : State := playPath rules root [{", ".intercalate (ch.path.map moveLean)}]

{certDefs s!"cert_{k}" ch.cert}
theorem hole_{k} : Forces rules {colorLean p.owner} {p.goalProp} state_{k} :=
  check_sound rules {colorLean p.owner} {p.goal} {holesList ch.holes}
    {holesProof ch.holes} {ch.cert.depth + 1} cert_{k} state_{k} (by decide +kernel)
"

/-- The top of the certificate and the theorem itself. -/
def mainText (p : Prepared) : String :=
  s!"{certDefs "cert" p.top}
/-- {p.what.capitalize} {p.verdict}. -/
theorem {p.thmName} : {p.stmt} :=
  {p.lemma} (P := mover) (holes := {holesList p.topHoles}) (fuel := {p.top.depth + 1}) (c := cert)
    {holesProof p.topHoles} (by decide) (by decide +kernel)
"

/-- The Lean source file for a claim, splitting the certificate into chunks of at most
about `chunk` nodes. -/
def renderFile (cl : Claim) (chunk : Nat) : IO String := do
  let p ← prepare cl chunk
  let pieces := if p.chunks.isEmpty then "" else s!" It is split into {p.chunks.size + 1} theorems."
  let mut body := ""
  for h : k in [0:p.chunks.size] do
    body := body ++ chunkText p k p.chunks[k] ++ "\n"
  return s!"import LeanGo

{header p "" pieces}
namespace GoProof
open Go

{claimDefs p}
{body}{mainText p}
end GoProof

#print axioms GoProof.{p.thmName}
"

/-! ## One module per chunk (for parallel checking) -/

/-- A Lean module name derived from the proof's file name. -/
def moduleName (base : String) : String :=
  "Proof_" ++ String.ofList (base.toList.map fun c => if c.isAlphanum then c else '_')

/-- The proof as a directory of modules, so that independent chunks can be checked in
parallel: `Common` (rules, record, root), one module `HoleK` per chunk (importing the
chunks it uses), and `Main` with the theorem. Returns the files (relative paths and
contents); `levels.txt` lists the modules with the level at which they can be compiled. -/
def renderModules (cl : Claim) (chunk : Nat) (base : String) : IO (List (String × String)) := do
  let p ← prepare cl chunk
  let mod := moduleName base
  let imports (holes : List Nat) : String :=
    String.join ((s!"{mod}.Common" :: holes.map (s!"{mod}.Hole{·}")).map (s!"import {·}\n"))
  let wrap (body : String) : String := s!"namespace GoProof\nopen Go\n\n{body}\nend GoProof\n"
  let pieces := s!" It is split into {p.chunks.size + 1} theorems, one module each."
  -- levels: a module can be compiled once the chunks it uses are
  let mut level : Array Nat := #[]
  for ch in p.chunks do
    level := level.push (ch.holes.foldl (fun a k => max a (level[k]! + 1)) 1)
  let mainLevel := p.topHoles.foldl (fun a k => max a (level[k]! + 1)) 1
  let mut files : List (String × String) :=
    [(s!"{mod}/Common.lean", s!"import LeanGo\n\n{header p " Shared definitions of a proof split into modules." pieces}\n{wrap (claimDefs p)}")]
  for h : k in [0:p.chunks.size] do
    let ch := p.chunks[k]
    files := files ++ [(s!"{mod}/Hole{k}.lean", s!"{imports ch.holes}\n{wrap (chunkText p k ch)}")]
  files := files ++ [(s!"{mod}/Main.lean",
    s!"{imports p.topHoles}\n{wrap (mainText p)}\n#print axioms GoProof.{p.thmName}\n")]
  let levels := s!"0 {mod}.Common\n" ++
    String.join ((List.range p.chunks.size).map fun k => s!"{level[k]!} {mod}.Hole{k}\n") ++
    s!"{mainLevel} {mod}.Main\n"
  return files ++ [(s!"{mod}/levels.txt", levels)]

end Go.Emit
