import LeanGo.Spec

/-!
# Sanity checks on the specification

Facts about the definitions in `Spec.lean` that a reader may want to know hold, proved
here so that they need not be taken on trust:

* the board after a move is determined (`Cleared.unique`, `AfterMove.unique`), and so
  are the state after a turn (`Turn.deterministic`) and after a sequence of turns
  (`Replay.deterministic`);
* two players cannot both force their goals unless some final board satisfies both
  (`Forces.meet`); in particular a move cannot be both winning and not winning
  (`not_moveWins_and_moveNotWinning`), and after a move that is not winning its player
  cannot make sure to win (`MoveNotWinning.not_canWin`);
* a game never has more than two consecutive passes (`Turn.passes_le`).
-/

namespace Go.Spec

variable {n : Nat}

theorem Cleared.unique {B B₁ B₂ : Board n} {c : Color} (h₁ : Cleared B c B₁)
    (h₂ : Cleared B c B₂) : B₁ = B₂ := by
  funext p
  -- equality of colours is decidable, so we may argue by contradiction
  apply Decidable.byContradiction
  intro hne
  have hd : ¬ ¬ Dies B c p := fun hnd => hne (((h₁ p).2 hnd).trans ((h₂ p).2 hnd).symm)
  exact hd fun hd' => hne (((h₁ p).1 hd').trans ((h₂ p).1 hd').symm)

theorem AfterMove.unique {B B₁ B₂ : Board n} {c : Color} {p : Point n}
    (h₁ : AfterMove B c p B₁) (h₂ : AfterMove B c p B₂) : B₁ = B₂ := by
  obtain ⟨X₁, hx₁, hy₁⟩ := h₁
  obtain ⟨X₂, hx₂, hy₂⟩ := h₂
  rw [Cleared.unique hx₁ hx₂] at hy₁
  exact Cleared.unique hy₁ hy₂

theorem Turn.not_over {s s' : State n} {m : Move n} (h : Turn s m s') : ¬ s.Over := by
  cases h <;> assumption

theorem Turn.deterministic {s t₁ t₂ : State n} {m : Move n} (h₁ : Turn s m t₁)
    (h₂ : Turn s m t₂) : t₁ = t₂ := by
  cases h₁ with
  | pass => cases h₂; rfl
  | place _ _ ha₁ _ =>
    cases h₂ with
    | place _ _ ha₂ _ => rw [AfterMove.unique ha₁ ha₂]

theorem Replay.deterministic {s t₁ t₂ : State n} {ms : List (Move n)} (h₁ : Replay s ms t₁)
    (h₂ : Replay s ms t₂) : t₁ = t₂ := by
  induction h₁ generalizing t₂ with
  | nil => cases h₂; rfl
  | cons ht₁ _ ih =>
    cases h₂ with
    | cons ht₂ hr₂ => rw [Turn.deterministic ht₁ ht₂] at ih; exact ih hr₂

theorem Color.opp_ne (c : Color) : c.opp ≠ c := by cases c <;> decide

/-- If `P` can force `g` and the other player `Q` can force `h` from the same state, then
some final board satisfies both `g` and `h`. -/
theorem Forces.meet {P Q : Color} {g h : Board n → Prop} (hPQ : P ≠ Q) {s : State n}
    (hP : Forces P g s) (hQ : Forces Q h s) : ∃ b, g b ∧ h b := by
  induction hP with
  | over hover hg =>
    cases hQ with
    | over _ hh => exact ⟨_, hg, hh⟩
    | mine _ ht _ => exact absurd hover ht.not_over
    | theirs hnot _ _ => exact absurd hover hnot
  | mine hto ht _ ih =>
    cases hQ with
    | over hover _ => exact absurd hover ht.not_over
    | mine hto' _ _ => exact absurd (hto.symm.trans hto') hPQ
    | theirs _ _ hall => exact ih (hall _ _ ht)
  | theirs hnot hto _ ih =>
    cases hQ with
    | over hover _ => exact absurd hover hnot
    | mine _ ht hnext => exact ih _ _ ht hnext
    | theirs _ hto' _ =>
      -- it would be neither P's nor Q's turn, but there are only two colours
      revert hto hto'
      cases (‹State n›).toMove <;> cases P <;> cases Q <;> simp_all

/-- If the opponent can force "`P` does not win", then `P` cannot make sure to win. -/
theorem not_canWin_of_forces {komi2 : Int} {P : Color} {s : State n}
    (h : Forces P.opp (fun b => ¬ Wins komi2 b P) s) : ¬ CanWin komi2 P s := by
  intro hw
  obtain ⟨b, hb, hnb⟩ := Forces.meet (Color.opp_ne P).symm hw h
  exact hnb hb

/-- After a move that is not winning, its player cannot make sure to win. -/
theorem MoveNotWinning.not_canWin {komi2 : Int} {start : State n} {moves : List (Move n)}
    {m : Move n} (h : MoveNotWinning komi2 start moves m) :
    ∃ s s', Replay start moves s ∧ Turn s m s' ∧ ¬ CanWin komi2 s.toMove s' := by
  obtain ⟨s, s', hr, ht, hf⟩ := h
  exact ⟨s, s', hr, ht, not_canWin_of_forces hf⟩

/-- A move is not both winning and not winning. -/
theorem not_moveWins_and_moveNotWinning {komi2 : Int} {start : State n}
    {moves : List (Move n)} {m : Move n} :
    ¬ (MoveWins komi2 start moves m ∧ MoveNotWinning komi2 start moves m) := by
  rintro ⟨⟨s, s', hr, ht, hw⟩, hnw⟩
  obtain ⟨t, t', hr', ht', hnw⟩ := hnw.not_canWin
  have e1 := Replay.deterministic hr hr'
  subst e1
  have e2 := Turn.deterministic ht ht'
  subst e2
  exact hnw hw

/-- A game never has more than two consecutive passes. -/
theorem Turn.passes_le {s s' : State n} {m : Move n} (h : Turn s m s') (hs : s.passes ≤ 2) :
    s'.passes ≤ 2 := by
  cases h with
  | pass ho => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hs ho)
  | place => exact Nat.zero_le _

end Go.Spec
