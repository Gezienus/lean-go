import LeanGo.BitGame
import LeanGo.Fast

/-!
# Certificates: strategy trees checked by computation

A `Cert` is a strategy tree for one player `P`:

* `leaf` — the game is over here;
* `mine m c` — it is `P`'s turn; `P` plays `m` and continues with `c`;
* `theirs cs` — it is the opponent's turn; `cs` has one subtree per legal turn of the
  opponent, in the order of `legalMoves`;
* `hole` — this subtree is proved separately: the current state must be one of a given
  list of states, for each of which `Forces` has already been proved.

`check` verifies a certificate by computation, and `check_sound` proves that a
certificate that passes the check really establishes `Forces`. Generated proofs are
therefore `check_sound … (by decide +kernel)`: Lean's kernel runs the checker, and
no trust in the program that produced the certificate is needed.

Holes let a large certificate be split over several theorems. The kernel's memory use
grows with the size of the computation in a single theorem (about 140 kB per certificate
node on 4×4: a 79 000-node certificate needed more than 11 GB), and it is released after
each theorem, so splitting keeps memory bounded.
-/

namespace Go

inductive Cert where
  | leaf
  | mine (m : Move) (next : Cert)
  | theirs (replies : List Cert)
  | hole
deriving Repr, Inhabited

/-- `allZip f succ cs`: the lists have the same length and `f c s'` holds for every
successor `(m, s')` paired with its subtree `c`. Compiled code cannot use `List.rec`, so
`allZipImpl` is the same function for the compiler. -/
def allZipImpl (f : Cert → State → Bool) : List (Move × State) → List Cert → Bool
  | [], [] => true
  | p :: ps, c :: cs => f c p.2 && allZipImpl f ps cs
  | _, _ => false

@[implemented_by allZipImpl]
def allZip (f : Cert → State → Bool) (l : List (Move × State)) : List Cert → Bool :=
  List.rec (motive := fun _ => List Cert → Bool)
    (fun cs => match cs with
      | [] => true
      | _ :: _ => false)
    (fun p _ ih cs => match cs with
      | [] => false
      | c :: cs' => f c p.2 && ih cs') l

theorem allZip_sound (f : Cert → State → Bool) :
    ∀ (l : List (Move × State)) (cs : List Cert), allZip f l cs = true →
      ∀ x ∈ l, ∃ c, f c x.2 = true
  | [], _, _, x, hx => by simp at hx
  | p :: ps, [], h, _, _ => by simp [allZip] at h
  | p :: ps, c :: cs, h, x, hx => by
    have h' : (f c p.2 && allZip f ps cs) = true := h
    simp only [Bool.and_eq_true] at h'
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨c, h'.1⟩
    · exact allZip_sound f ps cs h'.2 x hx

/-! ## Comparing states (for holes) -/

def histBeqImpl : List Board → List Board → Bool
  | [], [] => true
  | a :: as, b :: bs => Fast.boardBeq a b && histBeqImpl as bs
  | _, _ => false

@[implemented_by histBeqImpl]
def histBeq (l : List Board) : List Board → Bool :=
  List.rec (motive := fun _ => List Board → Bool)
    (fun l' => match l' with
      | [] => true
      | _ :: _ => false)
    (fun a _ ih l' => match l' with
      | [] => false
      | b :: bs => Fast.boardBeq a b && ih bs) l

theorem histBeq_eq : ∀ (l l' : List Board), histBeq l l' = true → l = l'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [histBeq] at h
  | _ :: _, [], h => by simp [histBeq] at h
  | a :: as, b :: bs, h => by
    have h' : (Fast.boardBeq a b && histBeq as bs) = true := h
    simp only [Bool.and_eq_true] at h'
    rw [(Fast.boardBeq_iff a b).mp h'.1, histBeq_eq as bs h'.2]

def stateBeq (s t : State) : Bool :=
  Fast.boardBeq s.board t.board && Fast.colorBeq s.toMove t.toMove &&
    Nat.beq s.passes t.passes && histBeq s.history t.history

theorem stateBeq_eq (s t : State) (h : stateBeq s t = true) : s = t := by
  cases s; cases t
  simp only [stateBeq, Bool.and_eq_true, Fast.colorBeq_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hb, hc⟩, hp⟩, hh⟩ := h
  rw [(Fast.boardBeq_iff _ _).mp hb, hc, Nat.eq_of_beq_eq_true hp, histBeq_eq _ _ hh]

def memStatesImpl (s : State) : List State → Bool
  | [] => false
  | t :: ts => stateBeq s t || memStatesImpl s ts

@[implemented_by memStatesImpl]
def memStates (s : State) (l : List State) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun t _ ih => stateBeq s t || ih) l

theorem memStates_mem (s : State) : ∀ l : List State, memStates s l = true → s ∈ l
  | [], h => by simp [memStates] at h
  | t :: ts, h => by
    have h' : (stateBeq s t || memStates s ts) = true := h
    simp only [Bool.or_eq_true] at h'
    rcases h' with h' | h'
    · rw [stateBeq_eq s t h']; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (memStates_mem s ts h')

/-! ## The checker -/

/-- Check certificate `c` for player `P` and (decidable) goal `goal` from state `s`;
`holes` lists the states proved separately. `fuel` bounds the depth of the tree; it only
needs to be larger than the depth. The checker uses the kernel-friendly implementation
from `LeanGo/Fast.lean` and is written with `Nat.rec` directly, which the kernel
evaluates much faster than compiled structural recursion. Its soundness theorem below
is stated in terms of the bitboard rules (`BitGame.lean`). -/
def check (r : Rules) (P : Color) (goal : Board → Bool) (holes : List State) (fuel : Nat) :
    Cert → State → Bool :=
  Nat.rec (motive := fun _ => Cert → State → Bool) (fun _ _ => false)
    (fun _ ih c s => match c with
      | .leaf => Nat.ble 2 s.passes && goal s.board
      | .mine m c' =>
        !(Nat.ble 2 s.passes) && Fast.colorBeq s.toMove P &&
          match Fast.step r s m with
          | some s' => ih c' s'
          | none => false
      | .theirs cs =>
        !(Nat.ble 2 s.passes) && !(Fast.colorBeq s.toMove P) &&
          allZip ih (Fast.successors r s) cs
      | .hole => memStates s holes) fuel

section Equations
variable (r : Rules) (P : Color) (goal : Board → Bool) (holes : List State) (fuel : Nat)

theorem check_zero (c : Cert) (s : State) : check r P goal holes 0 c s = false := rfl

theorem check_leaf (s : State) :
    check r P goal holes (fuel + 1) .leaf s = (Nat.ble 2 s.passes && goal s.board) := rfl

theorem check_mine (m : Move) (c : Cert) (s : State) :
    check r P goal holes (fuel + 1) (.mine m c) s =
      (!(Nat.ble 2 s.passes) && Fast.colorBeq s.toMove P &&
        match Fast.step r s m with
        | some s' => check r P goal holes fuel c s'
        | none => false) := rfl

theorem check_theirs (cs : List Cert) (s : State) :
    check r P goal holes (fuel + 1) (.theirs cs) s =
      (!(Nat.ble 2 s.passes) && !(Fast.colorBeq s.toMove P) &&
        allZip (check r P goal holes fuel) (Fast.successors r s) cs) := rfl

theorem check_hole (s : State) :
    check r P goal holes (fuel + 1) .hole s = memStates s holes := rfl

end Equations

theorem over_eq (s : State) : s.over = Nat.ble 2 s.passes := by
  rw [Bool.eq_iff_iff]; simp [State.over, Nat.ble_eq]

theorem mem_allMoves {r : Rules} {s : State} {m : Move} (h : isLegal r s m = true) :
    m ∈ allMoves r := by
  cases m with
  | pass => simp [allMoves]
  | play i =>
    simp only [isLegal, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [allMoves, h.1.1]

/-- Soundness of the checker: given proofs for the holes, a certificate that passes the
check gives `Forces`. -/
theorem check_sound (r : Rules) (P : Color) (goal : Board → Bool) (holes : List State)
    (hh : ∀ h ∈ holes, Forces r P (fun b => goal b = true) h) :
    ∀ (fuel : Nat) (c : Cert) (s : State),
      check r P goal holes fuel c s = true → Forces r P (fun b => goal b = true) s
  | 0, _, _, h => by rw [check_zero] at h; exact absurd h (by simp)
  | fuel + 1, .leaf, s, h => by
    rw [check_leaf] at h
    simp only [Bool.and_eq_true] at h
    exact .over (by rw [over_eq]; exact h.1) h.2
  | fuel + 1, .mine m c, s, h => by
    rw [check_mine] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hover, hto⟩, hrest⟩ := h
    rw [Fast.colorBeq_eq, beq_iff_eq] at hto
    have hover' : s.over = false := by rw [over_eq]; exact hover
    rw [Fast.step_eq] at hrest
    cases hl : isLegal r s m
    · simp [hl] at hrest
    · simp only [hl, if_true] at hrest
      exact .mine m hover' hto hl (check_sound r P goal holes hh fuel c _ hrest)
  | fuel + 1, .theirs cs, s, h => by
    rw [check_theirs] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨hover, hto⟩, hall⟩ := h
    have hover' : s.over = false := by rw [over_eq]; exact hover
    have hto' : s.toMove ≠ P := by
      intro he; rw [Fast.colorBeq_eq, he] at hto; simp at hto
    refine .theirs hover' hto' fun m hm => ?_
    have hmem : (m, play r s m) ∈ Fast.successors r s := by
      rw [Fast.successors_eq]
      exact List.mem_map.mpr ⟨m, by simp [legalMoves, List.mem_filter, mem_allMoves hm, hm], rfl⟩
    obtain ⟨c, hc⟩ := allZip_sound _ _ cs hall _ hmem
    exact check_sound r P goal holes hh fuel c _ hc
  | fuel + 1, .hole, s, h => by
    rw [check_hole] at h
    exact hh s (memStates_mem s holes h)

/-! ## Assembling proofs for a list of holes -/

theorem allForces_nil {Q : State → Prop} : ∀ h ∈ ([] : List State), Q h := by simp

theorem allForces_cons {Q : State → Prop} {a : State} {t : List State} (ha : Q a)
    (ht : ∀ h ∈ t, Q h) : ∀ h ∈ a :: t, Q h := by
  intro h hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact ha
  · exact ht h hm

/-- The state after playing `path` from `s` (used to name the states of holes). -/
def playPath (r : Rules) : State → List Move → State
  | s, [] => s
  | s, m :: ms => playPath r (play r s m) ms

/-- The state after the move in question (the root of the certificate). -/
def rootState (r : Rules) (start : State) (moves : List Move) (m : Move) : State :=
  match replay r start moves with
  | some s => play r s m
  | none => start

/-! ## The whole claim as one computation

`checkMoveWins` replays the game record, checks that the move is legal and played by `P`,
and checks the certificate — all as one Boolean computation, so a proof needs a single
`decide +kernel` (plus the proofs of the holes, if any). -/

def checkMoveWins (r : Rules) (start : State) (moves : List Move) (m : Move) (P : Color)
    (holes : List State) (fuel : Nat) (c : Cert) : Bool :=
  match replay r start moves with
  | some s => !s.over && Fast.colorBeq s.toMove P && isLegal r s m &&
      check r P (Fast.wins r P) holes fuel c (play r s m)
  | none => false

def checkMoveNotWinning (r : Rules) (start : State) (moves : List Move) (m : Move) (P : Color)
    (holes : List State) (fuel : Nat) (c : Cert) : Bool :=
  match replay r start moves with
  | some s => !s.over && Fast.colorBeq s.toMove P && isLegal r s m &&
      check r P.opp (fun b => !Fast.wins r P b) holes fuel c (play r s m)
  | none => false

/-- A certificate for the mover `P` shows the move is winning. -/
theorem moveWins_of_checkMoveWins {r : Rules} {start : State} {moves : List Move} {m : Move}
    {P : Color} {holes : List State} {fuel : Nat} {c : Cert}
    (hh : ∀ h ∈ holes, Forces r P (fun b => Fast.wins r P b = true) h)
    (hc : checkMoveWins r start moves m P holes fuel c = true) :
    MoveWins r start moves m := by
  unfold checkMoveWins at hc
  split at hc
  · rename_i s hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', Fast.colorBeq_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨hover, hP⟩, hlegal⟩, hcheck⟩ := hc
    refine ⟨s, hs, hover, hlegal, ?_⟩
    have := check_sound r P _ holes hh _ c _ hcheck
    rw [hP]
    simpa [CanWin, Fast.wins_eq] using this
  · simp at hc

/-- A certificate for the opponent of the mover `P` (forcing "`P` does not win") shows the
move is not winning. -/
theorem moveNotWinning_of_checkMoveNotWinning {r : Rules} {start : State} {moves : List Move}
    {m : Move} {P : Color} {holes : List State} {fuel : Nat} {c : Cert}
    (hh : ∀ h ∈ holes, Forces r P.opp (fun b => (!Fast.wins r P b) = true) h)
    (hc : checkMoveNotWinning r start moves m P holes fuel c = true) :
    MoveNotWinning r start moves m := by
  unfold checkMoveNotWinning at hc
  split at hc
  · rename_i s hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', Fast.colorBeq_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨hover, hP⟩, hlegal⟩, hcheck⟩ := hc
    refine ⟨s, hs, hover, hlegal, ?_⟩
    rw [hP]
    apply not_canWin_of_forces
    have := check_sound r P.opp _ holes hh _ c _ hcheck
    simpa [Fast.wins_eq] using this
  · simp at hc

end Go
