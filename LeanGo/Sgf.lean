import LeanGo.Bitboard

/-!
# Reading SGF game records

A small SGF reader. It follows the *main line* of the game tree (the first variation at
every branch) and understands these properties:

* `SZ` board size (default 19; only square boards),
* `KM` komi (default 0),
* `AB`, `AW` setup stones (only before the first move), `PL` player to move first,
* `B`, `W` moves; an empty value or `tt` (on boards up to 19×19) is a pass.

Everything else is ignored. The record must alternate colours, because the rules
do (a turn is a move or a pass by the player to move).
-/

namespace Go.Sgf

/-- A property: identifier and its values. -/
abbrev Prop' := String × List String
abbrev Node := List Prop'

structure Parser where
  s : List Char
deriving Inhabited

private def skipWs : List Char → List Char
  | c :: cs => if c.isWhitespace then skipWs cs else c :: cs
  | [] => []

/-- Parse one bracketed value `[...]`, handling `\` escapes. -/
private partial def parseValue (cs : List Char) (acc : String) : Except String (String × List Char) :=
  match cs with
  | [] => .error "unterminated property value"
  | '\\' :: c :: rest => parseValue rest (acc.push c)
  | ']' :: rest => .ok (acc, rest)
  | c :: rest => parseValue rest (acc.push c)

private partial def parseValues (cs : List Char) (acc : List String) :
    Except String (List String × List Char) :=
  match skipWs cs with
  | '[' :: rest => do
    let (v, rest) ← parseValue rest ""
    parseValues rest (acc ++ [v])
  | cs => .ok (acc, cs)

private partial def parseIdent (cs : List Char) (acc : String) : String × List Char :=
  match cs with
  | c :: rest => if c.isUpper || c.isLower then parseIdent rest (acc.push c) else (acc, cs)
  | [] => (acc, [])

private partial def parseNode (cs : List Char) (acc : Node) : Except String (Node × List Char) :=
  match skipWs cs with
  | c :: rest =>
    if c.isUpper then do
      let (ident, rest) := parseIdent (c :: rest) ""
      -- FF[3]-style lower-case letters in identifiers are ignored
      let ident := String.ofList (ident.toList.filter Char.isUpper)
      let (vals, rest) ← parseValues rest []
      parseNode rest (acc ++ [(ident, vals)])
    else .ok (acc, c :: rest)
  | [] => .ok (acc, [])

mutual
/-- Parse a game tree `( ;node ;node ... (subtree) (subtree) )` and return its main line. -/
private partial def parseTree (cs : List Char) : Except String (List Node × List Char) := do
  match skipWs cs with
  | '(' :: rest =>
    let (nodes, rest) ← parseSeq rest []
    -- subtrees: keep the first, skip the others
    let (sub, rest) ← parseSubtrees rest none
    match skipWs rest with
    | ')' :: rest => return (nodes ++ sub.getD [], rest)
    | _ => throw "expected ')'"
  | _ => throw "expected '('"

private partial def parseSeq (cs : List Char) (acc : List Node) :
    Except String (List Node × List Char) := do
  match skipWs cs with
  | ';' :: rest =>
    let (node, rest) ← parseNode rest []
    parseSeq rest (acc ++ [node])
  | cs => return (acc, cs)

private partial def parseSubtrees (cs : List Char) (first : Option (List Node)) :
    Except String (Option (List Node) × List Char) := do
  match skipWs cs with
  | '(' :: _ =>
    let (nodes, rest) ← parseTree (skipWs cs)
    parseSubtrees rest (first <|> some nodes)
  | cs => return (first, cs)
end

/-- A game record reduced to what the rules need. -/
structure Game where
  size : Nat
  /-- komi in half points -/
  komi2 : Int
  start : Board
  first : Color
  /-- the turns with the colour that played them, in order -/
  moves : List (Color × Move)
deriving Repr

/-- Parse a komi like `6.5`, `-3`, `0.5` into half points (rounding towards zero to a
multiple of a half). -/
def parseKomi2 (s : String) : Except String Int := do
  let s := s.trimAscii.toString
  let (neg, s) := if s.startsWith "-" then (true, (s.drop 1).toString) else (false, s)
  let parts := s.splitOn "."
  let whole := parts[0]!.toNat?.getD 0
  let frac := (parts[1]?.getD "").toList
  let half := match frac.head? with
    | some d => if d.toNat - '0'.toNat ≥ 5 then 1 else 0
    | none => 0
  let k : Int := 2 * whole + half
  return if neg then -k else k

/-- SGF coordinates `xy` → point index, or pass. -/
def parsePoint (n : Nat) (v : String) : Except String Move := do
  if v == "" || (v == "tt" && n ≤ 19) then return .pass
  match v.toList with
  | [x, y] =>
    let col := x.toNat - 'a'.toNat
    let row := y.toNat - 'a'.toNat
    if col < n && row < n then return .play (row * n + col)
    else throw s!"coordinate {v} is off the {n}×{n} board"
  | _ => throw s!"bad coordinate '{v}'"

def lookup (node : Node) (ident : String) : Option (List String) :=
  (node.find? (·.1 == ident)).map (·.2)

/-- Read the main line of an SGF text. -/
def parseGame (text : String) : Except String Game := do
  let (nodes, _) ← parseTree text.toList
  let root ← match nodes.head? with
    | some r => pure r
    | none => throw "empty game record"
  let size ← match (lookup root "SZ").bind (·.head?) with
    | none => pure 19
    | some v =>
      match (v.splitOn ":").map (·.trimAscii.toString.toNat?) with
      | [some k] => pure k
      | [some a, some b] => if a == b then pure a else throw s!"non-square board SZ[{v}] is not supported"
      | _ => throw s!"bad board size SZ[{v}]"
  let komi2 ← match (lookup root "KM").bind (·.head?) with
    | some v => parseKomi2 v
    | none => pure 0
  let mut black := 0
  let mut white := 0
  let mut first : Option Color :=
    match (lookup root "PL").bind (·.head?) with
    | some "B" => some .black
    | some "W" => some .white
    | _ => none
  let mut moves : List (Color × Move) := []
  for node in nodes do
    for (ident, vals) in node do
      match ident with
      | "AB" | "AW" =>
        if !moves.isEmpty then throw "setup stones after the first move are not supported"
        for v in vals do
          match ← parsePoint size v with
          | .play i => if ident == "AB" then black := black ||| 2 ^ i else white := white ||| 2 ^ i
          | .pass => pure ()
      | "B" | "W" =>
        let c := if ident == "B" then Color.black else Color.white
        let m ← parsePoint size (vals.head?.getD "")
        moves := moves ++ [(c, m)]
      | _ => pure ()
  let firstColour := first.getD (match moves.head? with | some (c, _) => c | none => .black)
  -- the rules alternate colours; check the record does too
  let mut expected := firstColour
  let mut k := 1
  for (c, _) in moves do
    if c != expected then
      throw s!"move {k} is played by the wrong colour (the rules require alternating turns)"
    expected := expected.opp
    k := k + 1
  return { size, komi2, start := ⟨black, white⟩, first := firstColour, moves }

end Go.Sgf
