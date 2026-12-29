import LeanGo.Cert
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Solver: finding certificates

This is an ordinary (untrusted) search program. Its output is checked by `check`, so a
bug here can make the program fail, but cannot produce a wrong theorem. A certificate
contains only moves, so the solver is free to use its own fast board representation:
64-bit words (`UInt64`), which supports boards up to 8×8. (`Tests.lean` cross-checks
this representation against the bitboard rules.)

`solve r P s` returns either

* `.win c`  — `P` can force a strict win, and `c` is a certificate for `P`; or
* `.loss c` — the opponent can force "`P` does not win", with certificate `c`.

Exactly one of these holds, because the game is finite and has no chance moves.

## Method: proof-number search on exact states

The search works on exact game states, superko history included, so its answer is
exact. It is a *proof-number search* (Allis 1994): the explored part of the game tree is
kept in memory; every node carries a *proof number* (how many more leaves must be shown
to be wins for `P`, at least, to prove the node) and a *disproof number* (likewise for
the opponent). The search repeatedly expands the most promising leaf — the one that
contributes to the smallest proof or disproof — and updates the numbers on the path back
to the root, until the root is proved or disproved. The certificate is then read off the
explored tree, choosing the smallest proof at each of the winner's turns.

Proof-number search naturally finds small proofs, and it does not commit to exploring a
whole subtree that later turns out to be useless, which matters a lot here: because of
superko, positions reached by different move orders are different states, so the
certificate is a tree, not a graph.

Leaves are initialised with a cheap static guess: the side that would win if both players
passed now gets the smaller number.

## Reusing certificates across transpositions

The same position (board, player to move, passes) is often reached by different move
orders. Its outcome may differ, because the superko histories differ, so a plain
transposition table would be wrong. With reuse switched on, the certificate of every
solved node is stored by position; when a new node has the same position as a stored
certificate (of at most 100 nodes), that certificate is checked with the trusted `check`
against the new node's exact history, and the node is solved at once if it passes. This
makes search trees much smaller (about 9× on the hardest example) but certificates
larger, so afterwards `minimize` looks, at each of the winner's turns, for a smaller valid
stored certificate. `ReuseMode.auto` (the default of `gocert`) searches without reuse as
long as the tree fits in memory and switches to reuse otherwise.
-/

namespace Go

inductive Outcome where
  | win (c : Cert)
  | loss (c : Cert)
deriving Inhabited

/-- Depth of a certificate (used for the fuel argument of `check`). -/
def Cert.depth : Cert → Nat
  | .leaf => 1
  | .hole => 1
  | .mine _ c => c.depth + 1
  | .theirs cs => (cs.map Cert.depth).foldl max 0 + 1

/-- Number of nodes of a certificate (as a tree). -/
partial def Cert.size : Cert → Nat
  | .leaf => 1
  | .hole => 1
  | .mine _ c => c.size + 1
  | .theirs cs => cs.foldl (fun acc c => acc + c.size) 1

namespace Solver

/-! ## 64-bit boards -/

structure B64 where
  black : UInt64
  white : UInt64
deriving BEq, Hashable, Inhabited, Repr

def B64.stones (b : B64) : Color → UInt64
  | .black => b.black
  | .white => b.white

def B64.ofBoard (b : Board) : B64 := ⟨b.black.toUInt64, b.white.toUInt64⟩
def B64.toBoard (b : B64) : Board := ⟨b.black.toNat, b.white.toNat⟩

structure Masks where
  n : Nat
  nn : Nat
  full : UInt64
  notCol0 : UInt64
  notColLast : UInt64

def Masks.make (n : Nat) : Masks :=
  let nn := n * n
  let full : UInt64 := if nn ≥ 64 then 0xFFFFFFFFFFFFFFFF else (1 <<< nn.toUInt64) - 1
  let col0 : UInt64 := (List.range n).foldl (fun acc r => acc ||| (1 <<< (r * n).toUInt64)) 0
  let colLast := col0 <<< (n - 1).toUInt64
  { n, nn, full, notCol0 := full ^^^ col0, notColLast := full ^^^ colLast }

@[inline] def nhbrs (M : Masks) (S : UInt64) : UInt64 :=
  let n := M.n.toUInt64
  ((S &&& M.notCol0) >>> 1) ||| ((S &&& M.notColLast) <<< 1) |||
    ((S &&& M.full) >>> n) ||| ((S <<< n) &&& M.full)

def grow (M : Masks) : Nat → UInt64 → UInt64 → UInt64
  | 0, seed, _ => seed
  | fuel + 1, seed, allowed =>
    let next := (seed ||| nhbrs M seed) &&& allowed
    if next == seed then seed else grow M fuel next allowed

@[inline] def reaching (M : Masks) (S T : UInt64) : UInt64 :=
  grow M M.nn (S &&& nhbrs M T) S

@[inline] def emptyPts (M : Masks) (b : B64) : UInt64 := M.full ^^^ ((b.black ||| b.white) &&& M.full)

def placeStone (M : Masks) (b : B64) (c : Color) (i : Nat) : B64 :=
  let p : UInt64 := 1 <<< i.toUInt64
  match c with
  | .black =>
    let bl := b.black ||| p
    let wh := reaching M b.white (M.full ^^^ (bl ||| b.white))
    ⟨reaching M bl (M.full ^^^ (bl ||| wh)), wh⟩
  | .white =>
    let wh := b.white ||| p
    let bl := reaching M b.black (M.full ^^^ (b.black ||| wh))
    ⟨bl, reaching M wh (M.full ^^^ (bl ||| wh))⟩

def popcount (x : UInt64) : Nat := Id.run do
  let mut x := x
  let mut c := 0
  for _ in [0:64] do
    if x == 0 then break
    x := x &&& (x - 1)
    c := c + 1
  return c

def score (M : Masks) (b : B64) (c : Color) : Nat :=
  let e := emptyPts M b
  let mine := reaching M e (b.stones c)
  let theirs := reaching M e (b.stones c.opp)
  popcount (b.stones c ||| (mine &&& (M.full ^^^ theirs)))

/-- Does `c` win strictly on board `b` with komi `komi2` (half points)? -/
def winsB (M : Masks) (komi2 : Int) (c : Color) (b : B64) : Bool :=
  let m : Int := 2 * ((score M b .black : Int) - (score M b .white : Int)) - komi2
  match c with
  | .black => m > 0
  | .white => m < 0

/-! ## Proof-number search -/

def INF : Nat := 2 ^ 62

@[inline] def addSat (a b : Nat) : Nat := if a ≥ INF || b ≥ INF then INF else min (a + b) (INF - 1)

/-- The explored tree, as a structure of arrays indexed by node number (root = 0). -/
structure Tree where
  blk : Array Nat := #[]
  wht : Array Nat := #[]
  toMove : Array Color := #[]
  passes : Array Nat := #[]
  parent : Array Nat := #[]
  /-- the move leading to the node: 0 = pass, `i + 1` = point `i` -/
  moveCode : Array Nat := #[]
  firstKid : Array Nat := #[]
  numKids : Array Nat := #[]
  expanded : Array Bool := #[]
  pn : Array Nat := #[]
  dn : Array Nat := #[]

@[inline] def Tree.moveAt (t : Tree) (x : Nat) : Move :=
  let c := t.moveCode[x]!
  if c == 0 then .pass else .play (c - 1)

@[inline] def Tree.boardAt (t : Tree) (x : Nat) : B64 :=
  ⟨(t.blk[x]!).toUInt64, (t.wht[x]!).toUInt64⟩

/-- A certificate found for a solved node: does `player` win there (else the opponent
forces "`player` does not win"), the certificate, its size and depth. -/
structure Found where
  win : Bool
  cert : Cert
  size : Nat
  depth : Nat

structure Env where
  rules : Rules
  M : Masks
  komi2 : Int
  player : Color
  /-- boards of the game record before the root (superko history) -/
  prefixHist : Std.HashSet B64
  prefixBoards : List Board
  tree : IO.Ref Tree
  /-- certificates of solved nodes (only those of at most `maxStored` nodes) -/
  nodeCert : IO.Ref (Std.HashMap Nat Found)
  /-- the same certificates, indexed by position (board, player to move, passes) -/
  certTable : IO.Ref (Std.HashMap (B64 × Bool × Nat) (Array Found))
  maxStored : Nat := 5000
  /-- during the search, only certificates up to this size are tried for reuse
  (validating them costs time); larger stored ones serve `minimize` -/
  maxReuse : Nat := 100
  reused : IO.Ref Nat

/-- Initial proof and disproof numbers of a new node. -/
def initNumbers (env : Env) (b : B64) (passes : Nat) : Nat × Nat :=
  let pWins := winsB env.M env.komi2 env.player b
  if passes ≥ 2 then
    if pWins then (0, INF) else (INF, 0)
  else
    -- static guess: who would win if both passed now
    if pWins then (1, 2) else (2, 1)

def addNode (env : Env) (b : B64) (c : Color) (passes parent : Nat) (m : Move)
    (solved : Option Bool := none) : IO Nat := do
  let (p, d) := match solved with
    | some true => (0, INF)
    | some false => (INF, 0)
    | none => initNumbers env b passes
  let t ← env.tree.modifyGet fun t => (t, {})  -- take the tree: arrays stay unshared
  let idx := t.blk.size
  env.tree.set { t with
    blk := t.blk.push b.black.toNat, wht := t.wht.push b.white.toNat, toMove := t.toMove.push c, passes := t.passes.push passes,
    parent := t.parent.push parent, moveCode := t.moveCode.push (match m with | .pass => 0 | .play i => i + 1), firstKid := t.firstKid.push 0,
    numKids := t.numKids.push 0,
    expanded := t.expanded.push false, pn := t.pn.push p, dn := t.dn.push d }
  return idx

/-- Boards on the path from the root to `x` (excluding the prefix history). -/
partial def pathBoards (t : Tree) (x : Nat) (acc : List B64) : List B64 :=
  let acc := match t.moveAt x with
    | .pass => acc
    | .play _ => t.boardAt x :: acc
  if x == 0 then t.boardAt 0 :: acc else pathBoards t t.parent[x]! acc

def keyOf (b : B64) (c : Color) (passes : Nat) : B64 × Bool × Nat := (b, c == .black, passes)

/-- Is a stored certificate valid at the given exact state? Checked with the same
`check` that the kernel runs (here compiled), so reuse is exact. -/
def validAt (env : Env) (f : Found) (s : State) : Bool :=
  if f.win then check env.rules env.player (Fast.wins env.rules env.player) [] (f.depth + 1) f.cert s
  else check env.rules env.player.opp (fun b => !Fast.wins env.rules env.player b) [] (f.depth + 1)
    f.cert s

/-- Look for a stored certificate for this position that is valid with this history. -/
def findReusable (env : Env) (b : B64) (c : Color) (passes : Nat) (hist : List Board) :
    IO (Option Found) := do
  let some fs := (← env.certTable.get).get? (keyOf b c passes) | return none
  let s : State := { board := b.toBoard, toMove := c, passes, history := hist }
  return fs.find? (fun f => f.size ≤ env.maxReuse && validAt env f s)

def remember (env : Env) (x : Nat) (key : B64 × Bool × Nat) (f : Found) : IO Unit := do
  env.nodeCert.modify (·.insert x f)
  env.certTable.modify fun tbl =>
    let fs := tbl.getD key #[]
    if fs.size ≥ 4 then tbl else tbl.insert key (fs.push f)

/-- Expand leaf `x`: create a child for every legal turn, in the order of `allMoves`. -/
def expand (env : Env) (x : Nat) : IO Unit := do
  let t ← env.tree.get
  let b := t.boardAt x
  let c := t.toMove[x]!
  let passes := t.passes[x]!
  let path := pathBoards t x []
  let mut boards : Array (Move × B64) := #[(.pass, b)]
  let e := emptyPts env.M b
  for i in [0:env.M.nn] do
    if (e >>> i.toUInt64) &&& 1 == 1 then
      let b' := placeStone env.M b c i
      if !env.prefixHist.contains b' && !path.contains b' then
        boards := boards.push (.play i, b')
  let histHere := path.map B64.toBoard ++ env.prefixBoards
  let mut first := 0
  for (m, b') in boards do
    let p := match m with | .pass => passes + 1 | .play _ => 0
    let hist := match m with | .pass => histHere | .play _ => b'.toBoard :: histHere
    -- a certificate found elsewhere for the same position, valid with this history?
    let reuse ← if p ≥ 2 || env.maxStored == 0 then pure none
      else findReusable env b' c.opp p hist
    let k ← addNode env b' c.opp p x m (reuse.map (·.win))
    if m == .pass then first := k
    match reuse with
    | some f =>
      env.nodeCert.modify (·.insert k f)
      env.reused.modify (· + 1)
    | none =>
      if p ≥ 2 then
        env.nodeCert.modify (·.insert k
          { win := winsB env.M env.komi2 env.player b', cert := .leaf, size := 1, depth := 1 })
  let t ← env.tree.modifyGet fun t => (t, {})
  env.tree.set { t with firstKid := t.firstKid.set! x first, numKids := t.numKids.set! x boards.size, expanded := t.expanded.set! x true }

/-- Recompute the numbers of an expanded node from its children. -/
def recompute (env : Env) (t : Tree) (x : Nat) : Nat × Nat := Id.run do
  let orNode := t.toMove[x]! == env.player
  let mut a := if orNode then INF else 0
  let mut b := if orNode then 0 else INF
  for k in [t.firstKid[x]!:t.firstKid[x]! + t.numKids[x]!] do
    if orNode then
      a := min a t.pn[k]!
      b := addSat b t.dn[k]!
    else
      a := addSat a t.pn[k]!
      b := min b t.dn[k]!
  return (a, b)

/-- When node `x` has just been solved, build its certificate from its children's
(if they all have one) and remember it. -/
def recordSolved (env : Env) (t : Tree) (x : Nat) (win : Bool) : IO Unit := do
  let nc ← env.nodeCert.get
  let orNode := t.toMove[x]! == env.player
  let kids := [t.firstKid[x]!:t.firstKid[x]! + t.numKids[x]!]
  let found : Option Found ← if orNode == win then do
      -- the winner picks the child with the smallest certificate
      let mut best : Option (Nat × Found) := none
      for k in kids do
        if (if win then t.pn[k]! else t.dn[k]!) == 0 then
          if let some f := nc.get? k then
            if best.all (fun (_, g) => f.size < g.size) then best := some (k, f)
      pure <| best.map fun (k, f) =>
        { win, cert := .mine (t.moveAt k) f.cert, size := f.size + 1, depth := f.depth + 1 }
    else do
      let mut cs : Array Cert := #[]
      let mut size := 1
      let mut depth := 0
      let mut ok := true
      for k in kids do
        match nc.get? k with
        | some f => cs := cs.push f.cert; size := size + f.size; depth := max depth f.depth
        | none => ok := false
      pure (if ok then some { win, cert := .theirs cs.toList, size, depth := depth + 1 } else none)
  if let some f := found then
    if f.size ≤ env.maxStored then
      remember env x (keyOf (t.boardAt x) t.toMove[x]! t.passes[x]!) f

partial def update (env : Env) (x : Nat) : IO Unit := do
  let t ← env.tree.modifyGet fun t => (t, {})
  let (p, d) := recompute env t x
  let unchanged := p == t.pn[x]! && d == t.dn[x]!
  let wasSolved := t.pn[x]! == 0 || t.dn[x]! == 0
  let parent := t.parent[x]!
  let t := { t with pn := t.pn.set! x p, dn := t.dn.set! x d }
  let nowSolved := p == 0 || d == 0
  if nowSolved && !wasSolved then recordSolved env t x (p == 0)
  env.tree.set t
  if x != 0 && !unchanged then update env parent

/-- Walk from the root to the most-proving leaf. -/
partial def selectLeaf (env : Env) (t : Tree) (x : Nat) : Nat :=
  if !t.expanded[x]! then x else
  let orNode := t.toMove[x]! == env.player
  let first := t.firstKid[x]!
  let best := Id.run do
    let mut best := first
    for k in [first:first + t.numKids[x]!] do
      if orNode then
        if t.pn[k]! < t.pn[best]! then best := k
      else
        if t.dn[k]! < t.dn[best]! then best := k
    return best
  selectLeaf env t best

/-- Size of the smallest certificate below a solved node (`win`: proved, else disproved). -/
partial def certSize (env : Env) (t : Tree) (win : Bool) (memo : IO.Ref (Std.HashMap Nat Nat))
    (x : Nat) : IO Nat := do
  if let some v := (← memo.get).get? x then return v
  let stored := (← env.nodeCert.get).get? x
  let v ← if let some f := stored.filter (·.win == win) then pure f.size
    else if !t.expanded[x]! then pure 1 else do
    let kids := [t.firstKid[x]!:t.firstKid[x]! + t.numKids[x]!]
    let orNode := t.toMove[x]! == env.player
    if orNode == win then   -- the winner picks one child
      let mut best := INF
      for k in kids do
        if (if win then t.pn[k]! else t.dn[k]!) == 0 then
          best := min best (← certSize env t win memo k)
      pure (best + 1)
    else
      let mut sum := 1
      for k in kids do
        sum := sum + (← certSize env t win memo k)
      pure sum
  memo.modify (·.insert x v)
  return v

/-- Read the certificate off a solved node, choosing the smallest proof. -/
partial def extract (env : Env) (t : Tree) (win : Bool) (memo : IO.Ref (Std.HashMap Nat Nat))
    (x : Nat) : IO Cert := do
  if let some f := (← env.nodeCert.get).get? x then
    if f.win == win then return f.cert
  if !t.expanded[x]! then return .leaf
  let kids := [t.firstKid[x]!:t.firstKid[x]! + t.numKids[x]!]
  let orNode := t.toMove[x]! == env.player
  if orNode == win then
    let mut best := t.firstKid[x]!
    let mut bestSize := INF + 1
    for k in kids do
      if (if win then t.pn[k]! else t.dn[k]!) == 0 then
        let sz ← certSize env t win memo k
        if sz < bestSize then
          best := k
          bestSize := sz
    return .mine (t.moveAt best) (← extract env t win memo best)
  else
    let mut cs : Array Cert := #[]
    for k in kids do
      cs := cs.push (← extract env t win memo k)
    return .theirs cs.toList

/-- Shrink a certificate: at each of the winner's turns, consider every legal move whose
resulting position has a stored certificate that is valid there (with the exact history),
and keep the smallest alternative. `s` is the exact state at the root of `c`. -/
partial def minimize (env : Env) (win : Bool) (s : State) (c : Cert) : IO (Cert × Nat) := do
  match c with
  | .leaf => return (.leaf, 1)
  | .hole => return (.hole, 1)
  | .theirs cs =>
    let succ := (legalMoves env.rules s).map (fun m => play env.rules s m)
    let mut out : Array Cert := #[]
    let mut size := 1
    for (s', ci) in succ.zip cs do
      let (ci', sz) ← minimize env win s' ci
      out := out.push ci'
      size := size + sz
    return (.theirs out.toList, size)
  | .mine m next =>
    let tbl ← env.certTable.get
    let mut best : Move × Cert × Nat := (m, next, next.size)
    for m' in legalMoves env.rules s do
      let s' := play env.rules s m'
      let key := keyOf (B64.ofBoard s'.board) s'.toMove s'.passes
      if let some fs := tbl.get? key then
        for f in fs do
          if f.win == win && f.size < best.2.2 && validAt env f s' then
            best := (m', f.cert, f.size)
    let (m', c', _) := best
    let (c'', sz) ← minimize env win (play env.rules s m') c'
    return (.mine m' c'', sz + 1)

end Solver

structure SolverStats where
  nodes : Nat
  expansions : Nat
  /-- whether the successful search reused certificates -/
  reuse : Bool

/-- When to reuse certificates across transpositions (see `Solver.findReusable`). -/
inductive ReuseMode where
  | never
  | always
  /-- first search without reuse (smallest certificates); if the tree grows beyond a
  limit, start again with reuse (much smaller search trees, somewhat larger certificates) -/
  | auto
deriving Inhabited, BEq, Repr

open Solver in
/-- One proof-number search; `none` if the tree exceeds `maxNodes` nodes. -/
def runSearch (r : Rules) (P : Color) (s : State) (reuse : Bool) (progressEvery maxNodes : Nat) :
    IO (Option (Outcome × SolverStats)) := do
  let env : Env := {
    rules := r, M := Masks.make r.size, komi2 := r.komi2, player := P,
    prefixHist := Std.HashSet.ofList (s.history.map B64.ofBoard),
    prefixBoards := s.history,
    tree := ← IO.mkRef {}, nodeCert := ← IO.mkRef {}, certTable := ← IO.mkRef {},
    reused := ← IO.mkRef 0,
    maxStored := if reuse then 5000 else 0 }
  let root ← addNode env (B64.ofBoard s.board) s.toMove s.passes 0 .pass
  let mut expansions := 0
  repeat
    let t ← env.tree.get
    if t.pn[root]! == 0 || t.dn[root]! == 0 then break
    if t.blk.size > maxNodes then return none
    let x := selectLeaf env t root
    expand env x
    update env x
    expansions := expansions + 1
    if progressEvery > 0 && expansions % progressEvery == 0 then
      let t ← env.tree.get
      IO.eprintln s!"  ... {expansions} expansions, {t.blk.size} nodes, root proof number {t.pn[root]!}, disproof number {t.dn[root]!}, certificates reused {← env.reused.get}"
  let t ← env.tree.get
  let win := t.pn[root]! == 0
  let memo ← IO.mkRef {}
  let c ← extract env t win memo root
  let c ← if reuse then (·.1) <$> minimize env win s c else pure c
  return some (if win then .win c else .loss c, { nodes := t.blk.size, expansions, reuse })

/-- A default limit on search-tree nodes: about 70% of the available memory at about
200 bytes per node (`MemAvailable` from `/proc/meminfo`; 4 GB if that cannot be read). -/
def defaultMaxNodes : IO Nat := do
  let avail ← try
      let text ← IO.FS.readFile "/proc/meminfo"
      let line := (text.splitOn "\n").find? (·.startsWith "MemAvailable:")
      let kb := line.bind fun l => ((l.splitOn " ").filter (· ≠ "")).getD 1 "" |>.toNat?
      pure (kb.getD (4 * 1024 * 1024) * 1024)
    catch _ => pure (4 * 1024 * 1024 * 1024)
  return avail * 7 / 10 / 200

/-- Solve from state `s`: can `P` force a strict win? Boards up to 8×8. In `auto` mode the
search runs without reuse while the tree fits in `maxNodes`, and is restarted with reuse
otherwise. Fails if the explored tree exceeds `maxNodes` nodes. -/
def solve (r : Rules) (P : Color) (s : State) (progressEvery : Nat := 0)
    (mode : ReuseMode := .auto) (maxNodes : Option Nat := none) :
    IO (Outcome × SolverStats) := do
  if r.size > 8 then throw (IO.userError "the solver supports boards up to 8×8")
  let maxNodes ← match maxNodes with
    | some k => pure k
    | none => defaultMaxNodes
  let first ← match mode with
    | .never | .auto => runSearch r P s false progressEvery maxNodes
    | .always => runSearch r P s true progressEvery maxNodes
  let result ← match first, mode with
    | some x, _ => pure (some x)
    | none, .auto =>
      if progressEvery > 0 then
        IO.eprintln s!"  ... more than {maxNodes} nodes without reuse; restarting with reuse"
      runSearch r P s true progressEvery maxNodes
    | none, _ => pure none
  match result with
  | some x => return x
  | none => throw (IO.userError s!"search tree exceeded {maxNodes} nodes")

end Go
