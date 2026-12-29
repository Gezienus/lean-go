import LeanGo.Bitboard

/-!
# A kernel-friendly implementation of the bitboard rules

The definitions in `Bitboard.lean` are written for readability. When Lean's kernel
evaluates them (in `decide +kernel` proofs), notation such as `S &&& T`, `a == b` or
`if … then … else` costs several unfolding steps each (typeclass instances, `Decidable`
instances) before reaching the native operation on natural numbers.

This file re-implements the operations needed by the certificate checker with direct
calls to the kernel-accelerated functions (`Nat.land`, `Nat.beq`, …) and `cond`, and
computes all legal successors of a state in one pass. Every definition is *proved equal*
to its counterpart in `Bitboard.lean`, so using these does not change what is proved.
-/

namespace Go.Fast

/-! ## Bitmask primitives -/

def full (n : Nat) : Nat := Nat.sub (Nat.pow 2 (Nat.mul n n)) 1
def col0 (n : Nat) : Nat := Nat.div (full n) (Nat.sub (Nat.pow 2 n) 1)
def compl (n S : Nat) : Nat := Nat.xor (full n) (Nat.land S (full n))
def notCol0 (n : Nat) : Nat := compl n (col0 n)
def notColLast (n : Nat) : Nat := compl n (Nat.shiftLeft (col0 n) (Nat.sub n 1))

def nhbrs (n S : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.lor
    (Nat.shiftRight (Nat.land S (notCol0 n)) 1)
    (Nat.shiftLeft (Nat.land S (notColLast n)) 1))
    (Nat.shiftRight (Nat.land S (full n)) n))
    (Nat.land (Nat.shiftLeft S n) (full n))

/-- `grow`, written with `Nat.rec` directly. (The kernel evaluates explicit recursors
several times faster than the structural-recursion compilation of the same function.) -/
def grow (n fuel seed allowed : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun s => s)
    (fun _ ih s =>
      let next := Nat.land (Nat.lor s (nhbrs n s)) allowed
      cond (Nat.beq next s) s (ih next)) fuel seed

def reaching (n S T : Nat) : Nat := grow n (Nat.mul n n) (Nat.land S (nhbrs n T)) S

theorem nhbrs_eq (n S : Nat) : nhbrs n S = Go.nhbrs n S := rfl

theorem grow_succ (n fuel seed allowed : Nat) : grow n (fuel + 1) seed allowed =
    (let next := Nat.land (Nat.lor seed (nhbrs n seed)) allowed
     cond (Nat.beq next seed) seed (grow n fuel next allowed)) := rfl

/-- `==` on natural numbers is `Nat.beq` (proved without classical axioms). -/
theorem natBeq_eq (a b : Nat) : (a == b) = Nat.beq a b := by
  cases h : Nat.beq a b
  · exact beq_eq_false_iff_ne.mpr (Nat.ne_of_beq_eq_false h)
  · exact beq_iff_eq.mpr (Nat.eq_of_beq_eq_true h)

theorem grow_eq (n : Nat) : ∀ fuel seed allowed, grow n fuel seed allowed = Go.grow n fuel seed allowed
  | 0, _, _ => rfl
  | fuel + 1, seed, allowed => by
    rw [grow_succ]
    show cond (Nat.beq ((seed ||| Go.nhbrs n seed) &&& allowed) seed) seed
        (grow n fuel ((seed ||| Go.nhbrs n seed) &&& allowed) allowed) =
      (if ((seed ||| Go.nhbrs n seed) &&& allowed == seed) = true then seed
       else Go.grow n fuel ((seed ||| Go.nhbrs n seed) &&& allowed) allowed)
    rw [grow_eq n fuel, natBeq_eq]
    cases Nat.beq ((seed ||| Go.nhbrs n seed) &&& allowed) seed <;> rfl

theorem reaching_eq (n S T : Nat) : reaching n S T = Go.reaching n S T := by
  simp only [reaching, Go.reaching, grow_eq]; rfl

/-! ## Moves -/

/-- `placeStone`, with `clear` and `setStones` unfolded per colour. -/
def placeStone (n : Nat) (b : Board) (c : Color) (i : Nat) : Board :=
  match c with
  | .black =>
    let bl := Nat.lor b.black (Nat.pow 2 i)
    let wh := reaching n b.white (compl n (Nat.lor bl b.white))
    ⟨reaching n bl (compl n (Nat.lor bl wh)), wh⟩
  | .white =>
    let wh := Nat.lor b.white (Nat.pow 2 i)
    let bl := reaching n b.black (compl n (Nat.lor b.black wh))
    ⟨bl, reaching n wh (compl n (Nat.lor bl wh))⟩

theorem placeStone_eq (n : Nat) (b : Board) (c : Color) (i : Nat) :
    placeStone n b c i = Go.placeStone n b c i := by
  cases c <;> simp only [placeStone, reaching_eq] <;> rfl

/-- Board equality as a Boolean, with `Nat.beq`. -/
def boardBeq (a b : Board) : Bool := Nat.beq a.black b.black && Nat.beq a.white b.white

/-- Compiled code cannot use `List.rec`; this is the same function for the compiler. -/
def memHistImpl (b : Board) : List Board → Bool
  | [] => false
  | h :: t => boardBeq b h || memHistImpl b t

/-- Is `b` in the list? (With `List.rec`, for fast kernel evaluation.) -/
@[implemented_by memHistImpl]
def memHist (b : Board) (l : List Board) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun h _ ih => boardBeq b h || ih) l

theorem boardBeq_iff (a b : Board) : boardBeq a b = true ↔ a = b := by
  cases a; cases b
  simp [boardBeq, Board.mk.injEq]

theorem memHist_cons (b h : Board) (t : List Board) :
    memHist b (h :: t) = (boardBeq b h || memHist b t) := rfl

theorem memHist_eq (b : Board) : ∀ l : List Board, memHist b l = l.contains b
  | [] => rfl
  | h :: t => by
    rw [memHist_cons, memHist_eq b t]
    simp only [List.contains_cons]
    congr 1
    apply Bool.eq_iff_iff.mpr
    rw [boardBeq_iff, beq_iff_eq]

def testBit (i S : Nat) : Bool := !(Nat.beq (Nat.land 1 (Nat.shiftRight S i)) 0)

theorem testBit_eq (i S : Nat) : testBit i S = S.testBit i := by
  simp only [testBit, Nat.testBit]
  cases h : Nat.beq (Nat.land 1 (Nat.shiftRight S i)) 0
  · have : (1 &&& S >>> i) ≠ 0 := by intro h'; simp_all
    simp_all
  · have : (1 &&& S >>> i) = 0 := Nat.eq_of_beq_eq_true h
    simp_all

def colorBeq : Color → Color → Bool
  | .black, .black => true
  | .white, .white => true
  | _, _ => false

theorem colorBeq_eq (a b : Color) : colorBeq a b = (a == b) := by
  cases a <;> cases b <;> rfl

def opp : Color → Color
  | .black => .white
  | .white => .black

theorem opp_eq (c : Color) : opp c = c.opp := by cases c <;> rfl

/-- The state after a stone move with resulting board `b`. -/
def afterStone (s : State) (b : Board) : State :=
  { board := b, toMove := opp s.toMove, passes := 0, history := b :: s.history }

def afterPass (s : State) : State :=
  { board := s.board, toMove := opp s.toMove, passes := Nat.succ s.passes, history := s.history }

/-- One turn: `some` of the next state if the turn is legal, `none` otherwise. -/
def step (r : Rules) (s : State) : Move → Option State
  | .pass => some (afterPass s)
  | .play i =>
    let n := r.size
    cond (Nat.blt i (Nat.mul n n) && testBit i (compl n (Nat.lor s.board.black s.board.white)))
      (let b := placeStone n s.board s.toMove i
       cond (memHist b s.history) none (some (afterStone s b)))
      none

theorem step_eq (r : Rules) (s : State) (m : Move) :
    step r s m = if isLegal r s m then some (play r s m) else none := by
  cases m with
  | pass => simp [step, isLegal, play, afterPass, opp_eq]
  | play i =>
    have k1 : testBit i (compl r.size (Nat.lor s.board.black s.board.white)) =
        mem i (emptyPts r.size s.board) := by rw [testBit_eq]; rfl
    have k2 : Nat.blt i (Nat.mul r.size r.size) = decide (i < r.size * r.size) :=
      Bool.eq_iff_iff.mpr (by simp [Nat.blt_eq])
    simp only [step, k1, k2, isLegal, play, afterStone, placeStone_eq, memHist_eq, opp_eq]
    cases decide (i < r.size * r.size) <;> cases mem i (emptyPts r.size s.board) <;>
      cases s.history.contains (Go.placeStone r.size s.board s.toMove i) <;> rfl

/-! ### Fewer superko comparisons

Checking every candidate move against the whole history is the dominant cost. After a
move by `c` that is not a suicide, `c`'s stones only grow and the opponent's stones only
shrink. `candFilter b c h` tests exactly that for a board `h`; if a candidate board
passes the test, any history board equal to it passes too, so the candidate only needs
to be compared with the (usually very few) history boards that pass. -/

/-- `a ⊆ b` for bitmasks. -/
def subsetOf (a b : Nat) : Bool := Nat.beq (Nat.land a b) a

def candFilter (b : Board) (c : Color) (h : Board) : Bool :=
  match c with
  | .black => subsetOf b.black h.black && subsetOf h.white b.white
  | .white => subsetOf b.white h.white && subsetOf h.black b.black

def filterImpl (p : Board → Bool) : List Board → List Board
  | [] => []
  | h :: t => if p h then h :: filterImpl p t else filterImpl p t

@[implemented_by filterImpl]
def filterRec (p : Board → Bool) (l : List Board) : List Board :=
  List.rec (motive := fun _ => List Board) [] (fun h _ ih => cond (p h) (h :: ih) ih) l

theorem memHist_filterRec (p : Board → Bool) (b : Board) (hb : p b = true) :
    ∀ l, memHist b (filterRec p l) = memHist b l
  | [] => rfl
  | h :: t => by
    show memHist b (cond (p h) (h :: filterRec p t) (filterRec p t)) = memHist b (h :: t)
    have ih := memHist_filterRec p b hb t
    cases hp : p h
    · simp only [cond_false, memHist_cons, ih]
      have : boardBeq b h = false := by
        cases hbh : boardBeq b h
        · rfl
        · rw [boardBeq_iff] at hbh; subst hbh; simp [hb] at hp
      simp [this]
    · simp only [cond_true, memHist_cons, ih]

/-- `step` for a stone move, comparing against the pre-filtered history `flt`
when the candidate passes `candFilter`. -/
def stepPlay (r : Rules) (s : State) (flt : List Board) (i : Nat) : Option State :=
  let n := r.size
  cond (Nat.blt i (Nat.mul n n) && testBit i (compl n (Nat.lor s.board.black s.board.white)))
    (let b := placeStone n s.board s.toMove i
     cond (cond (candFilter s.board s.toMove b) (memHist b flt) (memHist b s.history))
       none (some (afterStone s b)))
    none

theorem stepPlay_eq (r : Rules) (s : State) (i : Nat) :
    stepPlay r s (filterRec (candFilter s.board s.toMove) s.history) i = step r s (.play i) := by
  simp only [stepPlay, step]
  congr 1
  generalize placeStone r.size s.board s.toMove i = b
  cases hc : candFilter s.board s.toMove b
  · rfl
  · simp only [cond_true]
    rw [memHist_filterRec _ b hc]

/-- The legal stone moves on points `i, i+1, …, i+fuel-1`, with next states. -/
def succLoop (r : Rules) (s : State) (flt : List Board) (fuel : Nat) : Nat → List (Move × State) :=
  Nat.rec (motive := fun _ => Nat → List (Move × State)) (fun _ => [])
    (fun _ ih i =>
      match stepPlay r s flt i with
      | some s' => (Move.play i, s') :: ih (i + 1)
      | none => ih (i + 1)) fuel

/-- All legal successors `(move, next state)`, in the order of `allMoves`. -/
def successors (r : Rules) (s : State) : List (Move × State) :=
  (Move.pass, afterPass s) ::
    succLoop r s (filterRec (candFilter s.board s.toMove) s.history) (Nat.mul r.size r.size) 0

theorem succLoop_eq (r : Rules) (s : State) : ∀ fuel i,
    succLoop r s (filterRec (candFilter s.board s.toMove) s.history) fuel i =
      (List.range' i fuel).filterMap fun i =>
        match step r s (.play i) with
        | some s' => some (Move.play i, s')
        | none => none
  | 0, _ => rfl
  | fuel + 1, i => by
    show (match stepPlay r s (filterRec (candFilter s.board s.toMove) s.history) i with
      | some s' => (Move.play i, s') :: succLoop r s _ fuel (i + 1)
      | none => succLoop r s _ fuel (i + 1)) = _
    rw [stepPlay_eq, List.range'_succ, List.filterMap_cons, succLoop_eq r s fuel (i + 1)]
    cases step r s (.play i) <;> rfl

theorem filterMap_step (r : Rules) (s : State) (l : List Nat) :
    l.filterMap (fun i => match step r s (.play i) with
      | some s' => some (Move.play i, s')
      | none => none) =
    ((l.map Move.play).filter (isLegal r s)).map (fun m => (m, play r s m)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.filterMap_cons, List.map_cons, List.filter_cons]
    rw [step_eq]
    cases h : isLegal r s (.play i) <;> simp [ih]

theorem successors_eq (r : Rules) (s : State) :
    successors r s = (legalMoves r s).map (fun m => (m, play r s m)) := by
  have h1 : legalMoves r s =
      .pass :: (((List.range (r.size * r.size)).map Move.play).filter (isLegal r s)) := by
    simp [legalMoves, allMoves, isLegal]
  rw [h1, List.map_cons, ← filterMap_step]
  unfold successors
  rw [succLoop_eq, ← List.range_eq_range']
  congr 1

/-! ## Scoring -/

def count (fuel S : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih S => Nat.add (Nat.mod S 2) (ih (Nat.div S 2))) fuel S

theorem count_eq : ∀ fuel S, count fuel S = Go.count fuel S
  | 0, _ => rfl
  | fuel + 1, S => by
    show Nat.add (Nat.mod S 2) (count fuel (Nat.div S 2)) = _
    rw [count_eq fuel]; rfl

def score (n : Nat) (b : Board) (c : Color) : Nat :=
  let e := compl n (Nat.lor b.black b.white)
  match c with
  | .black =>
    count (Nat.mul n n) (Nat.lor b.black
      (Nat.land (reaching n e b.black) (compl n (reaching n e b.white))))
  | .white =>
    count (Nat.mul n n) (Nat.lor b.white
      (Nat.land (reaching n e b.white) (compl n (reaching n e b.black))))

theorem score_eq (n : Nat) (b : Board) (c : Color) : score n b c = Go.score n b c := by
  cases c <;> simp only [score, Go.score, reaching_eq, count_eq] <;> rfl

def wins (r : Rules) (c : Color) (b : Board) : Bool :=
  let m := Int.sub (Int.mul 2 (Int.sub (Int.ofNat (score r.size b .black))
    (Int.ofNat (score r.size b .white)))) r.komi2
  match c with
  | .black => Int.decLt 0 m |>.decide
  | .white => Int.decLt m 0 |>.decide

theorem wins_eq (r : Rules) (c : Color) (b : Board) : wins r c b = Go.wins r c b := by
  cases c <;> simp only [wins, Go.wins, margin2, score_eq] <;> rfl

end Go.Fast
