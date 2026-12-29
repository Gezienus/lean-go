import LeanGo.Bridge.Board
import LeanGo.Cert

/-!
# Bridge, part 4: games, and the theorems that generated proofs use

Legal turns on bitboards are turns of the specification (`turn_of_legal`, `legal_of_turn`), so
strategies carry over (`forces_transport`) and so do game records (`replay_transport`).

The last two theorems are what every generated proof applies: a certificate that passes
the computational check (`checkMoveWins`, run by the kernel on bitboards) proves
`Spec.MoveWins` (`moveWins_of_check`), and similarly for `Spec.MoveNotWinning`.
-/

namespace Go.Bridge

open Spec

variable {n : Nat}

/-! ## States -/

/-- The state of the specification that a bitboard state represents. -/
def decodeState (n : Nat) (s : Go.State) : Spec.State n :=
  { board := decode n s.board, toMove := s.toMove, passes := s.passes,
    history := s.history.map (decode n) }

/-- All bitboards of a state are well formed, and there are at most two consecutive
passes. -/
def WFS (n : Nat) (s : Go.State) : Prop :=
  WF n s.board ∧ (∀ h ∈ s.history, WF n h) ∧ s.passes ≤ 2

/-- A turn of the specification as a turn on bitboards. -/
def encodeMove : Spec.Move n → Go.Move
  | .pass => .pass
  | .place p => .play (idx p)

/-- A state of the specification as a bitboard state. -/
def encodeState (s : Spec.State n) : Go.State :=
  { board := encode s.board, toMove := s.toMove, passes := s.passes,
    history := s.history.map encode }

theorem encodeMove_inj : ∀ {m m' : Spec.Move n}, encodeMove m = encodeMove m' → m = m'
  | .pass, .pass, _ => rfl
  | .place _, .place _, h => by
    simp only [encodeMove, Go.Move.play.injEq] at h; rw [idx_inj h]
  | .pass, .place _, h => by simp [encodeMove] at h
  | .place _, .pass, h => by simp [encodeMove] at h

theorem map_decode_encode : ∀ l : List (Spec.Board n), (l.map encode).map (decode n) = l
  | [] => rfl
  | b :: l => by simp only [List.map_cons, decode_encode, map_decode_encode l]

theorem decodeState_encodeState (s : Spec.State n) : decodeState n (encodeState s) = s := by
  simp only [decodeState, encodeState, decode_encode, map_decode_encode]

theorem WFS.encodeState (s : Spec.State n) (hp : s.passes ≤ 2) : WFS n (encodeState s) := by
  refine ⟨WF.encode _, fun h hh => ?_, hp⟩
  simp only [Bridge.encodeState, List.mem_map] at hh
  obtain ⟨b, _, rfl⟩ := hh
  exact WF.encode b

theorem over_iff {s : Go.State} (hs : WFS n s) : s.over = true ↔ (decodeState n s).Over := by
  simp only [State.over, Spec.State.Over, decodeState, decide_eq_true_eq]
  exact ⟨fun h => Nat.le_antisymm hs.2.2 h, fun h => Nat.le_of_eq h.symm⟩

theorem not_over_iff {s : Go.State} (hs : WFS n s) :
    s.over = false ↔ ¬ (decodeState n s).Over := by
  rw [← over_iff hs]; cases s.over <;> simp

/-! ## Turns -/

/-- A legal turn on bitboards is a turn of the specification. -/
theorem turn_of_legal {komi2 : Int} {s : Go.State} (hs : WFS n s) (ho : s.over = false)
    {m : Go.Move} (hl : isLegal ⟨n, komi2⟩ s m = true) :
    ∃ m' : Spec.Move n, encodeMove m' = m ∧
      Turn (decodeState n s) m' (decodeState n (play ⟨n, komi2⟩ s m)) ∧
      WFS n (play ⟨n, komi2⟩ s m) := by
  have hno := (not_over_iff hs).mp ho
  cases m with
  | pass =>
    refine ⟨.pass, rfl, .pass hno, hs.1, hs.2.1, ?_⟩
    have : s.passes < 2 := by
      simp only [State.over, decide_eq_false_iff_not, Nat.not_le] at ho; exact ho
    exact this
  | play i =>
    simp only [isLegal, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hl
    obtain ⟨⟨hi, hempty⟩, hko⟩ := hl
    obtain ⟨p, rfl⟩ := exists_idx hi
    have hp : decode n s.board p = none := (testBit_emptyPts s.board p).mp hempty
    obtain ⟨hafter, hwf⟩ := afterMove_placeStone hs.1 s.toMove p hp
    refine ⟨.place p, rfl, ?_, ⟨hwf, ?_, Nat.zero_le _⟩⟩
    · refine .place hno hp hafter ?_
      intro hm
      simp only [decodeState, List.mem_map] at hm
      obtain ⟨h, hh, he⟩ := hm
      rw [decode_inj (hs.2.1 h hh) hwf he] at hh
      have : s.history.contains (placeStone n s.board s.toMove (idx p)) = true :=
        List.contains_iff_mem.mpr hh
      rw [hko] at this; exact absurd this (by simp)
    · intro h hh
      simp only [play, List.mem_cons] at hh
      rcases hh with rfl | hh
      · exact hwf
      · exact hs.2.1 h hh

/-- A turn of the specification is a legal turn on bitboards. -/
theorem legal_of_turn {komi2 : Int} {s : Go.State} (hs : WFS n s) {m : Spec.Move n}
    {t : Spec.State n} (ht : Turn (decodeState n s) m t) :
    s.over = false ∧ isLegal ⟨n, komi2⟩ s (encodeMove m) = true ∧
      decodeState n (play ⟨n, komi2⟩ s (encodeMove m)) = t := by
  have ho : s.over = false := (not_over_iff hs).mpr ht.not_over
  cases ht with
  | pass _ => exact ⟨ho, rfl, rfl⟩
  | @place p b _ hp hafter hnotin =>
    obtain ⟨hafter', hwf⟩ := afterMove_placeStone hs.1 s.toMove p hp
    have hb : decode n (placeStone n s.board s.toMove (idx p)) = b :=
      AfterMove.unique hafter' hafter
    refine ⟨ho, ?_, ?_⟩
    · simp only [encodeMove, isLegal, idx_lt p, decide_true, Bool.true_and, Bool.and_eq_true,
        Bool.not_eq_true']
      refine ⟨(testBit_emptyPts s.board p).mpr hp, ?_⟩
      cases hc : s.history.contains (placeStone n s.board s.toMove (idx p))
      · rfl
      · have hm := List.contains_iff_mem.mp hc
        exact absurd (List.mem_map.mpr ⟨_, hm, hb⟩) hnotin
    · simp only [encodeMove, play, decodeState, List.map_cons, hb]

/-! ## Strategies and game records -/

/-- A strategy on bitboards is a strategy in the specification. -/
theorem forces_transport {komi2 : Int} {P : Color} {g : Go.Board → Prop}
    {G : Spec.Board n → Prop} (hg : ∀ b, WF n b → g b → G (decode n b)) {s : Go.State}
    (h : Go.Forces ⟨n, komi2⟩ P g s) : WFS n s → Spec.Forces P G (decodeState n s) := by
  induction h with
  | over hover hgoal =>
    intro hs
    exact .over ((over_iff hs).mp hover) (hg _ hs.1 hgoal)
  | mine m hnot hto hlegal _ ih =>
    intro hs
    obtain ⟨m', _, hturn, hwf⟩ := turn_of_legal hs hnot hlegal
    exact .mine hto hturn (ih hwf)
  | theirs hnot hto _ ih =>
    intro hs
    refine .theirs ((not_over_iff hs).mp hnot) hto fun m t ht => ?_
    obtain ⟨_, hl, he⟩ := legal_of_turn (komi2 := komi2) hs ht
    obtain ⟨_, _, _, hwf⟩ := turn_of_legal hs hnot hl
    rw [← he]
    exact ih _ hl hwf

/-- A game record that replays on bitboards replays in the specification. -/
theorem replay_transport {komi2 : Int} : ∀ (moves : List (Spec.Move n)) {s s' : Go.State},
    WFS n s → replay ⟨n, komi2⟩ s (moves.map encodeMove) = some s' →
    Spec.Replay (decodeState n s) moves (decodeState n s') ∧ WFS n s'
  | [], s, s', hs, h => by
    simp only [List.map_nil, replay, Option.some.injEq] at h
    subst h; exact ⟨.nil _, hs⟩
  | m :: ms, s, s', hs, h => by
    simp only [List.map_cons, replay] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨m', he, hturn, hwf⟩ := turn_of_legal hs hc.1 hc.2
      rw [encodeMove_inj he] at hturn
      obtain ⟨hr, hwf'⟩ := replay_transport ms hwf h
      exact ⟨.cons hturn hr, hwf'⟩
    · exact absurd h (by simp)

/-! ## The theorems used by generated proofs -/

/-- A certificate for the player `P` who makes move `m` that passes the check proves that
`m` is winning, in the sense of the specification. -/
theorem moveWins_of_check {komi2 : Int} {fromState : Spec.State n} {moves : List (Spec.Move n)}
    {m : Spec.Move n} {P : Color} {holes : List Go.State} {fuel : Nat} {c : Cert}
    (hh : ∀ h ∈ holes, Go.Forces ⟨n, komi2⟩ P (fun b => Fast.wins ⟨n, komi2⟩ P b = true) h)
    (hp : fromState.passes ≤ 2)
    (hc : checkMoveWins ⟨n, komi2⟩ (encodeState fromState) (moves.map encodeMove) (encodeMove m)
      P holes fuel c = true) :
    Spec.MoveWins komi2 fromState moves m := by
  unfold checkMoveWins at hc
  split at hc
  · rename_i s hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', Fast.colorBeq_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨hover, hP⟩, hlegal⟩, hcheck⟩ := hc
    have hforces := check_sound _ P _ holes hh _ c _ hcheck
    obtain ⟨hr, hwf⟩ := replay_transport moves (WFS.encodeState fromState hp) hs
    rw [decodeState_encodeState] at hr
    obtain ⟨m', he, hturn, hwf'⟩ := turn_of_legal hwf hover hlegal
    rw [encodeMove_inj he] at hturn
    refine ⟨_, _, hr, hturn, ?_⟩
    rw [show (decodeState n s).toMove = P from hP]
    exact forces_transport (fun b hb hw => (wins_iff hb komi2 P).mp (Fast.wins_eq _ _ _ ▸ hw))
      hforces hwf'
  · exact absurd hc (by simp)

/-- A certificate for the opponent of the player `P` who makes move `m`, forcing "`P` does
not win", that passes the check proves that `m` is not winning, in the sense of the
specification. -/
theorem moveNotWinning_of_check {komi2 : Int} {fromState : Spec.State n}
    {moves : List (Spec.Move n)} {m : Spec.Move n} {P : Color} {holes : List Go.State}
    {fuel : Nat} {c : Cert}
    (hh : ∀ h ∈ holes,
      Go.Forces ⟨n, komi2⟩ P.opp (fun b => (!Fast.wins ⟨n, komi2⟩ P b) = true) h)
    (hp : fromState.passes ≤ 2)
    (hc : checkMoveNotWinning ⟨n, komi2⟩ (encodeState fromState) (moves.map encodeMove)
      (encodeMove m) P holes fuel c = true) :
    Spec.MoveNotWinning komi2 fromState moves m := by
  unfold checkMoveNotWinning at hc
  split at hc
  · rename_i s hs
    simp only [Bool.and_eq_true, Bool.not_eq_true', Fast.colorBeq_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨hover, hP⟩, hlegal⟩, hcheck⟩ := hc
    have hforces := check_sound _ P.opp _ holes hh _ c _ hcheck
    obtain ⟨hr, hwf⟩ := replay_transport moves (WFS.encodeState fromState hp) hs
    rw [decodeState_encodeState] at hr
    obtain ⟨m', he, hturn, hwf'⟩ := turn_of_legal hwf hover hlegal
    rw [encodeMove_inj he] at hturn
    refine ⟨_, _, hr, hturn, ?_⟩
    rw [show (decodeState n s).toMove = P from hP]
    refine forces_transport (fun b hb hw hwin => ?_) hforces hwf'
    rw [Fast.wins_eq, (wins_iff hb komi2 P).mpr hwin] at hw
    exact absurd hw (by simp)
  · exact absurd hc (by simp)

end Go.Bridge
