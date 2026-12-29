import LeanGo.Bitboard

/-!
# Winning on bitboards: what a player can force

The implementation-level counterpart of `Forces`, `CanWin`, `MoveWins` and
`MoveNotWinning` in `Spec.lean`, over the bitboards of `Bitboard.lean`. Certificates are
checked against these definitions (`Cert.lean`), and `Bridge/` carries the results over
to the specification.

`Forces r P goal s` says that from state `s`, player `P` has a strategy that makes
the game end on a final board satisfying `goal`, whatever the opponent does:

* if the game is over, the final board satisfies `goal`;
* if it is `P`'s turn, `P` has some legal turn after which `P` can still force `goal`;
* if it is the opponent's turn, after *every* legal turn of the opponent `P` can still
  force `goal`.

Because this is an inductive definition, a proof of `Forces` is a finite strategy tree:
every play consistent with the strategy ends after finitely many turns.
(Under positional superko the game is finite anyway.)

A turn is *winning* if afterwards its player can force a strict win.
-/

namespace Go

inductive Forces (r : Rules) (P : Color) (goal : Board → Prop) : State → Prop where
  | over {s : State} :
      s.over = true → goal s.board → Forces r P goal s
  | mine {s : State} (m : Move) :
      s.over = false → s.toMove = P → isLegal r s m = true →
      Forces r P goal (play r s m) → Forces r P goal s
  | theirs {s : State} :
      s.over = false → s.toMove ≠ P →
      (∀ m, isLegal r s m = true → Forces r P goal (play r s m)) → Forces r P goal s

/-- `P` can force a strict win from state `s`. -/
def CanWin (r : Rules) (P : Color) (s : State) : Prop :=
  Forces r P (fun b => wins r P b = true) s

/-- The turn `m`, played after the turns `moves` from state `start`, is legal and
winning: the game record is legal up to that point, and after `m` the player who
played it can force a strict win. -/
def MoveWins (r : Rules) (start : State) (moves : List Move) (m : Move) : Prop :=
  ∃ s, replay r start moves = some s ∧ s.over = false ∧ isLegal r s m = true ∧
    CanWin r s.toMove (play r s m)

/-- The turn `m`, played after the turns `moves` from state `start`, is legal but not
winning: after `m` the player who played it cannot force a strict win. -/
def MoveNotWinning (r : Rules) (start : State) (moves : List Move) (m : Move) : Prop :=
  ∃ s, replay r start moves = some s ∧ s.over = false ∧ isLegal r s m = true ∧
    ¬ CanWin r s.toMove (play r s m)

/-! ## Two opposing strategies cannot both succeed -/

theorem Color.opp_ne (c : Color) : c.opp ≠ c := by cases c <;> decide

/-- There are only two colours: a colour different from two different colours is impossible. -/
theorem Color.false_of_ne_ne {a P Q : Color} (hPQ : P ≠ Q) (h₁ : a ≠ P) (h₂ : a ≠ Q) :
    False := by
  cases a <;> cases P <;> cases Q <;> simp_all

/-- If `P` can force `g` and the other player `Q` can force `h` from the same state,
then some final board satisfies both `g` and `h`. -/
theorem Forces.meet {r : Rules} {P Q : Color} {g h : Board → Prop} (hPQ : P ≠ Q)
    {s : State} (hP : Forces r P g s) (hQ : Forces r Q h s) : ∃ b, g b ∧ h b := by
  induction hP with
  | over hover hg =>
    cases hQ with
    | over _ hh => exact ⟨_, hg, hh⟩
    | mine _ hnot _ _ _ => simp_all
    | theirs hnot _ _ => simp_all
  | mine m hnot hto hlegal _ ih =>
    cases hQ with
    | over hover _ => simp_all
    | mine _ _ hto' _ _ => exact absurd (hto.symm.trans hto') hPQ
    | theirs _ _ hall => exact ih (hall m hlegal)
  | theirs hnot hto _ ih =>
    cases hQ with
    | over hover _ => simp_all
    | mine m _ _ hlegal hnext => exact ih m hlegal hnext
    | theirs _ hto' _ =>
      -- both say "it is not my turn": then it is neither P's nor Q's turn
      exact (Color.false_of_ne_ne hPQ hto hto').elim

/-- If the opponent can force "you do not win", then you cannot force a win. -/
theorem not_canWin_of_forces {r : Rules} {P : Color} {s : State}
    (h : Forces r P.opp (fun b => wins r P b = false) s) : ¬ CanWin r P s := by
  intro hw
  obtain ⟨b, h1, h2⟩ := Forces.meet (Color.opp_ne P).symm hw h
  simp_all

end Go
