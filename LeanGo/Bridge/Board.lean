import LeanGo.Bridge.Grow
import LeanGo.SpecFacts

/-!
# Bridge, part 3: bitboards and boards of the specification

`decode n b` reads a bitboard as a board of the specification. For well-formed bitboards
(`WF`: both colours inside the grid, no point of both colours) this file proves:

* clearing on bitboards is clearing in the specification (`cleared_clear`);
* `placeStone` produces the board of rule 7 (`afterMove_placeStone`);
* `score` is the score of rule 9 (`hasScore_score`), and `wins` decides `Spec.Wins`
  (`wins_iff`);
* `decode` is injective (`decode_inj`), so superko on bitboards is superko on boards.

`encode` turns a board of the specification into a bitboard, and `decode` undoes it.
-/

namespace Go.Bridge

open Spec

variable {n : Nat}

/-! ## Decoding -/

/-- The board of the specification that a bitboard represents. -/
def decode (n : Nat) (b : Go.Board) : Spec.Board n := fun p =>
  if b.black.testBit (idx p) then some .black
  else if b.white.testBit (idx p) then some .white
  else none

/-- A well-formed bitboard: both colours lie inside the grid, and no point has both. -/
structure WF (n : Nat) (b : Go.Board) : Prop where
  black : InGrid n b.black
  white : InGrid n b.white
  disj : ∀ i, b.black.testBit i = true → b.white.testBit i = false

theorem stones_black (b : Go.Board) : b.stones .black = b.black := rfl
theorem stones_white (b : Go.Board) : b.stones .white = b.white := rfl

theorem WF.stones {b : Go.Board} (h : WF n b) : ∀ c, InGrid n (b.stones c)
  | .black => h.black
  | .white => h.white

theorem WF.disj' {b : Go.Board} (h : WF n b) (c : Color) (i : Nat)
    (hc : (b.stones c).testBit i = true) : (b.stones c.opp).testBit i = false := by
  cases c
  · exact h.disj i hc
  · show b.black.testBit i = false
    cases hb : b.black.testBit i
    · rfl
    · have := h.disj i hb; simp only [Board.stones] at hc; rw [hc] at this; exact absurd this (by simp)

/-- The stones of colour `c` are the points that `decode` shows with colour `c`. -/
theorem testBit_stones {b : Go.Board} (h : WF n b) (c : Color) (p : Point n) :
    (b.stones c).testBit (idx p) = true ↔ decode n b p = some c := by
  cases c
  · simp only [Board.stones, decode]
    cases hb : b.black.testBit (idx p) <;> cases hw : b.white.testBit (idx p) <;> simp
  · simp only [Board.stones, decode]
    cases hb : b.black.testBit (idx p) <;> cases hw : b.white.testBit (idx p) <;> simp
    rw [h.disj _ hb] at hw; exact absurd hw (by simp)

theorem testBit_emptyPts (b : Go.Board) (p : Point n) :
    (emptyPts n b).testBit (idx p) = true ↔ decode n b p = none := by
  simp only [emptyPts, testBit_compl, Nat.testBit_or, decode, idx_lt p, decide_true,
    Bool.true_and]
  cases hb : b.black.testBit (idx p) <;> cases hw : b.white.testBit (idx p) <;> simp

theorem inGrid_emptyPts (b : Go.Board) : InGrid n (emptyPts n b) := by
  intro i hi
  simp only [emptyPts, testBit_compl, Bool.and_eq_true, decide_eq_true_eq] at hi
  exact hi.1

/-- Bitmasks that agree on the grid and are both inside it are equal. -/
theorem eq_of_inGrid {X Y : Nat} (hX : InGrid n X) (hY : InGrid n Y)
    (h : ∀ p : Point n, X.testBit (idx p) = Y.testBit (idx p)) : X = Y := by
  apply Nat.eq_of_testBit_eq; intro i
  rcases Nat.lt_or_ge i (n * n) with hi | hi
  · obtain ⟨p, rfl⟩ := exists_idx hi; exact h p
  · cases hx : X.testBit i
    · cases hy : Y.testBit i
      · rfl
      · exact absurd (hY i hy) (by omega)
    · exact absurd (hX i hx) (by omega)

/-- Different well-formed bitboards represent different boards. -/
theorem decode_inj {a b : Go.Board} (ha : WF n a) (hb : WF n b) (h : decode n a = decode n b) :
    a = b := by
  have key : ∀ (c : Color) (p : Point n), (a.stones c).testBit (idx p) = (b.stones c).testBit (idx p) := by
    intro c p
    have e := congrFun h p
    cases h1 : (a.stones c).testBit (idx p) <;> cases h2 : (b.stones c).testBit (idx p)
    · rfl
    · rw [(testBit_stones hb c p).mp h2] at e
      have := (testBit_stones ha c p).mpr e; rw [h1] at this; exact absurd this (by simp)
    · rw [(testBit_stones ha c p).mp h1] at e
      have := (testBit_stones hb c p).mpr e.symm; rw [h2] at this; exact absurd this (by simp)
    · rfl
  cases a; cases b
  simp only [Board.mk.injEq]
  exact ⟨eq_of_inGrid ha.black hb.black (key .black), eq_of_inGrid ha.white hb.white (key .white)⟩

/-! ## Reaching -/

theorem ReachIn.head {A T : Nat} {p : Point n} (h : ReachIn A T p) : A.testBit (idx p) = true := by
  cases h <;> assumption

/-- Reaching in the specification is reaching on bitmasks: for a point `p` of colour `x`,
take `A` = the points of colour `x` and `T` = the points of colour `C`. -/
theorem reaches_iff {B : Spec.Board n} {C x : Option Color} {A T : Nat}
    (hA : ∀ q, A.testBit (idx q) = true ↔ B q = x) (hT : ∀ q, T.testBit (idx q) = true ↔ B q = C)
    {p : Point n} (hp : B p = x) : Reaches B C p ↔ ReachIn A T p := by
  constructor
  · intro h
    induction h with
    | adjacent hadj hq => exact .base ((hA _).mpr hp) hadj ((hT _).mpr hq)
    | step hadj hq _ ih => exact .step ((hA _).mpr hp) hadj (ih (hq.trans hp))
  · intro h
    induction h with
    | base _ hadj hq => exact .adjacent hadj ((hT _).mp hq)
    | step hAp hadj hr ih =>
      exact .step hadj (((hA _).mp hr.head).trans ((hA _).mp hAp).symm) (ih ((hA _).mp hr.head))

/-! ## Clearing -/

/-- Replacing the stones of colour `c` by a subset keeps a bitboard well formed. -/
theorem WF.setStones_sub {b : Go.Board} (h : WF n b) (c : Color) {S : Nat}
    (hS : Sub S (b.stones c)) : WF n (b.setStones c S) := by
  cases c
  · exact ⟨h.black.mono hS, h.white, fun i hi => h.disj i (hS i hi)⟩
  · exact ⟨h.black, h.white.mono hS, fun i hi => by
      have := h.disj i hi
      show S.testBit i = false
      cases hw : S.testBit i
      · rfl
      · have h2 := hS i hw; simp only [Board.stones] at h2; rw [h2] at this
        exact absurd this (by simp)⟩

/-- The colour `decode` shows at `p` after replacing the stones of colour `c` by a set `S`
disjoint from the other colour. -/
theorem decode_setStones_eq {b : Go.Board} (c : Color) (S : Nat)
    (hS : ∀ i, S.testBit i = true → (b.stones c.opp).testBit i = false) (p : Point n) :
    decode n (b.setStones c S) p =
      if S.testBit (idx p) then some c
      else if (b.stones c.opp).testBit (idx p) then some c.opp else none := by
  cases c
  · rfl
  · show (if b.black.testBit (idx p) then some Color.black
        else if S.testBit (idx p) then some Color.white else none) =
      (if S.testBit (idx p) then some Color.white
        else if b.black.testBit (idx p) then some Color.black else none)
    cases h1 : b.black.testBit (idx p) <;> cases h2 : S.testBit (idx p)
    · rfl
    · rfl
    · rfl
    · have := hS _ h2; simp only [Board.stones, Color.opp] at this; rw [h1] at this
      exact absurd this (by simp)

theorem decode_eq_of_stones {b : Go.Board} (hb : WF n b) (c : Color) (p : Point n) :
    decode n b p =
      if (b.stones c).testBit (idx p) then some c
      else if (b.stones c.opp).testBit (idx p) then some c.opp else none := by
  cases c
  · rfl
  · show (if b.black.testBit (idx p) then some Color.black
        else if b.white.testBit (idx p) then some Color.white else none) =
      (if b.white.testBit (idx p) then some Color.white
        else if b.black.testBit (idx p) then some Color.black else none)
    cases h1 : b.black.testBit (idx p) <;> cases h2 : b.white.testBit (idx p)
    · rfl
    · rfl
    · rfl
    · rw [hb.disj _ h1] at h2; exact absurd h2 (by simp)

/-- Clearing on bitboards is clearing in the specification (rule 4). -/
theorem cleared_clear {b : Go.Board} (hb : WF n b) (c : Color) :
    Cleared (decode n b) c (decode n (clear n b c)) := by
  have hstones := hb.stones c
  have hA : ∀ q, (b.stones c).testBit (idx q) = true ↔ decode n b q = some c :=
    testBit_stones hb c
  intro p
  have hR := testBit_reaching (A := b.stones c) (T := emptyPts n b) hstones p
  have hsub := reaching_sub (n := n) (b.stones c) (emptyPts n b)
  have hS : ∀ i, (reaching n (b.stones c) (emptyPts n b)).testBit i = true →
      (b.stones c.opp).testBit i = false := fun i hi => hb.disj' c i (hsub i hi)
  have e1 := decode_setStones_eq c _ hS p
  have e2 := decode_eq_of_stones hb c p
  simp only [clear] at e1 ⊢
  rw [e1]
  cases hs : (b.stones c).testBit (idx p)
  · -- `p` is not a stone of colour `c`: nothing changes there
    have hr : (reaching n (b.stones c) (emptyPts n b)).testBit (idx p) = false := by
      cases h' : (reaching n (b.stones c) (emptyPts n b)).testBit (idx p)
      · rfl
      · rw [hsub _ h'] at hs; exact absurd hs (by simp)
    have hnd : ¬ Dies (decode n b) c p := by
      intro ⟨h1, _⟩; rw [(hA p).mpr h1] at hs; exact absurd hs (by simp)
    rw [hr, e2, hs]
    exact ⟨fun h => absurd h hnd, fun _ => rfl⟩
  · have hp : decode n b p = some c := (hA p).mp hs
    have hreach : Reaches (decode n b) none p ↔
        (reaching n (b.stones c) (emptyPts n b)).testBit (idx p) = true :=
      (reaches_iff hA (testBit_emptyPts b) hp).trans hR.symm
    cases hr : (reaching n (b.stones c) (emptyPts n b)).testBit (idx p)
    · have hd : Dies (decode n b) c p := ⟨hp, fun h => by rw [hreach, hr] at h; exact absurd h (by simp)⟩
      have ho : (b.stones c.opp).testBit (idx p) = false := hb.disj' c _ hs
      rw [ho]
      exact ⟨fun _ => rfl, fun h => absurd hd h⟩
    · rw [hp]
      exact ⟨fun h => absurd (hreach.mpr hr) h.2, fun _ => rfl⟩

theorem WF.clear {b : Go.Board} (hb : WF n b) (c : Color) : WF n (clear n b c) :=
  hb.setStones_sub c (reaching_sub _ _)

/-! ## Moves -/

theorem put_eq (B : Spec.Board n) (p q : Point n) (c : Color) :
    B.put p c q = if q = p then some c else B q := rfl

/-- Colouring an empty point `p` of a well-formed bitboard. -/
theorem decode_put {b : Go.Board} (hb : WF n b) (c : Color) (p : Point n)
    (hp : decode n b p = none) :
    decode n (b.setStones c (b.stones c ||| single (idx p))) = (decode n b).put p c ∧
      WF n (b.setStones c (b.stones c ||| single (idx p))) := by
  have hpo : (b.stones c.opp).testBit (idx p) = false := by
    cases h : (b.stones c.opp).testBit (idx p)
    · rfl
    · rw [(testBit_stones hb c.opp p).mp h] at hp; exact absurd hp (by simp)
  have hS : ∀ i, (b.stones c ||| single (idx p)).testBit i = true →
      (b.stones c.opp).testBit i = false := by
    intro i hi
    simp only [Nat.testBit_or, single, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq] at hi
    rcases hi with hi | rfl
    · exact hb.disj' c i hi
    · exact hpo
  refine ⟨?_, ?_⟩
  · funext q
    rw [decode_setStones_eq c _ hS q, put_eq, decode_eq_of_stones hb c q]
    simp only [Nat.testBit_or, single, Nat.testBit_two_pow]
    by_cases hq : q = p
    · subst hq; simp
    · have : decide (idx p = idx q) = false := by
        simp only [decide_eq_false_iff_not]; intro h; exact hq (idx_inj h).symm
      simp [this, hq]
  · have hgrid : InGrid n (b.stones c ||| single (idx p)) := by
      intro i hi
      simp only [Nat.testBit_or, single, Nat.testBit_two_pow, Bool.or_eq_true,
        decide_eq_true_eq] at hi
      rcases hi with hi | rfl
      · exact hb.stones c i hi
      · exact idx_lt p
    cases c
    · exact ⟨hgrid, hb.white, hS⟩
    · exact ⟨hb.black, hgrid, fun i hi => by
        show (b.white ||| single (idx p)).testBit i = false
        cases hw : (b.white ||| single (idx p)).testBit i
        · rfl
        · have := hS i hw; simp only [Board.stones, Color.opp] at this
          have hi' : b.black.testBit i = true := hi
          rw [hi'] at this
          exact absurd this (by simp)⟩

/-- A move on bitboards produces the board of rule 7. -/
theorem afterMove_placeStone {b : Go.Board} (hb : WF n b) (c : Color) (p : Point n)
    (hp : decode n b p = none) :
    AfterMove (decode n b) c p (decode n (placeStone n b c (idx p))) ∧
      WF n (placeStone n b c (idx p)) := by
  obtain ⟨h1, hw1⟩ := decode_put hb c p hp
  simp only [placeStone]
  refine ⟨⟨_, h1 ▸ cleared_clear hw1 c.opp, cleared_clear (hw1.clear c.opp) c⟩, ?_⟩
  exact (hw1.clear c.opp).clear c

/-! ## Counting points -/

/-- The points of a set `X` inside the grid, as a list without repetitions whose length
is `count`. -/
theorem exists_list (X : Nat) (hX : InGrid n X) : ∀ f : Nat,
    ∃ l : List (Point n), l.Nodup ∧ (∀ p, p ∈ l ↔ idx p < f ∧ X.testBit (idx p) = true) ∧
      l.length = ((List.range f).filter (fun i => X.testBit i)).length
  | 0 => ⟨[], List.Pairwise.nil, fun p => by simp, rfl⟩
  | f + 1 => by
    obtain ⟨l, hnd, hmem, hlen⟩ := exists_list X hX f
    rw [List.range_succ, List.filter_append]
    cases hx : X.testBit f
    · refine ⟨l, hnd, fun p => ?_, by simp [hx, hlen]⟩
      rw [hmem p]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · intro ⟨h1, h2⟩
        refine ⟨?_, h2⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h | h
        · exact h
        · rw [h, hx] at h2; exact absurd h2 (by simp)
    · have hf : f < n * n := hX f hx
      refine ⟨toPoint f hf :: l, List.nodup_cons.mpr ⟨fun h => ?_, hnd⟩, fun p => ?_, ?_⟩
      · have := ((hmem _).mp h).1; rw [idx_toPoint] at this; omega
      · rw [List.mem_cons, hmem p]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · rw [idx_toPoint]; exact ⟨by omega, hx⟩
          · exact ⟨by omega, h2⟩
        · intro ⟨h1, h2⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with h | h
          · exact Or.inr ⟨h, h2⟩
          · left; apply idx_inj; rw [idx_toPoint]; exact h
      · simp [hx, hlen]

/-- `l` with every occurrence of `a` removed. (Written out here because the core library's
lemmas about `List.erase` use the axiom of choice.) -/
def without {α : Type} [DecidableEq α] (a : α) : List α → List α
  | [] => []
  | x :: xs => if x = a then without a xs else x :: without a xs

theorem mem_without {α : Type} [DecidableEq α] (a y : α) : ∀ l : List α,
    y ∈ without a l ↔ y ∈ l ∧ y ≠ a
  | [] => by simp [without]
  | x :: xs => by
    have ih := mem_without a y xs
    by_cases h : x = a
    · simp only [without, h, if_true, ih, List.mem_cons]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd rfl h2
        · exact ⟨h1, h2⟩
    · simp only [without, h, if_false, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, h⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩

theorem nodup_without {α : Type} [DecidableEq α] (a : α) : ∀ {l : List α}, l.Nodup →
    (without a l).Nodup
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    by_cases hxa : x = a
    · simp only [without, hxa, if_true]; exact nodup_without a hxs
    · simp only [without, hxa, if_false]
      exact List.nodup_cons.mpr ⟨fun hm => hx ((mem_without a x xs).mp hm).1, nodup_without a hxs⟩

theorem without_of_not_mem {α : Type} [DecidableEq α] (a : α) : ∀ {l : List α}, a ∉ l →
    without a l = l
  | [], _ => rfl
  | x :: xs, h => by
    have hxa : x ≠ a := fun he => h (he ▸ List.mem_cons_self)
    have hxs : a ∉ xs := fun hm => h (List.mem_cons_of_mem _ hm)
    simp only [without, hxa, if_false, without_of_not_mem a hxs]

theorem length_without {α : Type} [DecidableEq α] (a : α) : ∀ {l : List α}, l.Nodup → a ∈ l →
    (without a l).length + 1 = l.length
  | [], _, h => absurd h (by simp)
  | x :: xs, hn, h => by
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    by_cases hxa : x = a
    · subst hxa
      simp only [without, if_true, without_of_not_mem x hx, List.length_cons]
    · have ha : a ∈ xs := by
        rcases List.mem_cons.mp h with he | hm
        · exact absurd he.symm hxa
        · exact hm
      simp only [without, hxa, if_false, List.length_cons, ← length_without a hxs ha]

/-- Two lists without repetitions with the same elements have the same length. -/
theorem length_eq_of_nodup {α : Type} [DecidableEq α] : ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup →
    (∀ a, a ∈ l₁ ↔ a ∈ l₂) → l₁.length = l₂.length
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr List.mem_cons_self) (by simp)
  | a :: l₁, l₂, h₁, h₂, h => by
    have ha : a ∈ l₂ := (h a).mp List.mem_cons_self
    obtain ⟨hna, hn₁⟩ := List.nodup_cons.mp h₁
    have := length_eq_of_nodup hn₁ (nodup_without a h₂) (fun x => by
      rw [mem_without]
      constructor
      · intro hx; exact ⟨(h x).mp (List.mem_cons_of_mem _ hx), fun he => hna (he ▸ hx)⟩
      · intro ⟨hx, hne⟩
        rcases List.mem_cons.mp ((h x).mpr hx) with he | hx'
        · exact absurd he hne
        · exact hx')
    have := length_without a h₂ ha
    simp only [List.length_cons]; omega

theorem hasScore_unique {B : Spec.Board n} {c : Color} {k₁ k₂ : Nat} (h₁ : HasScore B c k₁)
    (h₂ : HasScore B c k₂) : k₁ = k₂ := by
  obtain ⟨l₁, hn₁, hm₁, rfl⟩ := h₁
  obtain ⟨l₂, hn₂, hm₂, rfl⟩ := h₂
  exact length_eq_of_nodup hn₁ hn₂ (fun p => (hm₁ p).trans (hm₂ p).symm)

/-! ## Scoring -/

/-- The points that count for `c`, on bitboards. -/
theorem testBit_scoreSet {b : Go.Board} (hb : WF n b) (c : Color) (p : Point n) :
    (b.stones c ||| (reaching n (emptyPts n b) (b.stones c) &&&
        compl n (reaching n (emptyPts n b) (b.stones c.opp)))).testBit (idx p) = true ↔
      CountsFor (decode n b) c p := by
  have he := inGrid_emptyPts (n := n) b
  have hE := testBit_emptyPts (n := n) b
  simp only [Nat.testBit_or, Nat.testBit_and, testBit_compl, idx_lt p, decide_true,
    Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
  rw [testBit_stones hb c p]
  unfold CountsFor
  apply or_congr Iff.rfl
  constructor
  · intro ⟨h1, h2⟩
    have hr1 := (testBit_reaching he p).mp h1
    have hp : decode n b p = none := (hE p).mp hr1.head
    refine ⟨hp, (reaches_iff hE (testBit_stones hb c) hp).mpr hr1, fun h => ?_⟩
    have := (testBit_reaching he p).mpr ((reaches_iff hE (testBit_stones hb c.opp) hp).mp h)
    rw [h2] at this; exact absurd this (by simp)
  · intro ⟨hp, h1, h2⟩
    refine ⟨(testBit_reaching he p).mpr ((reaches_iff hE (testBit_stones hb c) hp).mp h1), ?_⟩
    cases h : (reaching n (emptyPts n b) (b.stones c.opp)).testBit (idx p)
    · rfl
    · exact absurd ((reaches_iff hE (testBit_stones hb c.opp) hp).mpr
        ((testBit_reaching he p).mp h)) h2

theorem inGrid_scoreSet {b : Go.Board} (hb : WF n b) (c : Color) :
    InGrid n (b.stones c ||| (reaching n (emptyPts n b) (b.stones c) &&&
        compl n (reaching n (emptyPts n b) (b.stones c.opp)))) := by
  intro i hi
  simp only [Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at hi
  rcases hi with hi | ⟨_, hi⟩
  · exact hb.stones c i hi
  · rw [testBit_compl] at hi; simp at hi; exact hi.1

/-- `score` is the score of rule 9. -/
theorem hasScore_score {b : Go.Board} (hb : WF n b) (c : Color) :
    HasScore (decode n b) c (score n b c) := by
  obtain ⟨l, hnd, hmem, hlen⟩ := exists_list _ (inGrid_scoreSet hb c) (n * n)
  refine ⟨l, hnd, fun p => ?_, ?_⟩
  · rw [hmem p, ← testBit_scoreSet hb c p]
    exact ⟨fun h => h.2, fun h => ⟨idx_lt p, h⟩⟩
  · rw [hlen, score, count_eq_length]

/-- `wins` decides who wins (rule 10). -/
theorem wins_iff {b : Go.Board} (hb : WF n b) (komi2 : Int) (c : Color) :
    wins ⟨n, komi2⟩ c b = true ↔ Spec.Wins komi2 (decode n b) c := by
  have hB := hasScore_score hb .black
  have hW := hasScore_score hb .white
  constructor
  · intro h
    refine ⟨_, _, hB, hW, ?_⟩
    cases c <;> simp [wins, margin2] at h <;> simp <;> omega
  · intro ⟨kb, kw, hkb, hkw, h⟩
    rw [hasScore_unique hkb hB, hasScore_unique hkw hW] at h
    cases c <;> simp [wins, margin2] at h ⊢ <;> omega

/-! ## Encoding boards of the specification -/

/-- The bitmask with bit `i` set, for `i < f`, iff `P i`. -/
def maskBelow (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | f + 1 => maskBelow P f ||| (if P f then 2 ^ f else 0)

theorem testBit_maskBelow (P : Nat → Bool) : ∀ (f i : Nat),
    (maskBelow P f).testBit i = (decide (i < f) && P i)
  | 0, i => by simp [maskBelow]
  | f + 1, i => by
    simp only [maskBelow, Nat.testBit_or, testBit_maskBelow P f i]
    have hz : ∀ j, j ≠ f → (if P f = true then 2 ^ f else 0).testBit j = false := by
      intro j hj
      split
      · rw [Nat.testBit_two_pow]; exact decide_eq_false (fun h => hj h.symm)
      · exact Nat.zero_testBit j
    rcases Nat.lt_or_ge i f with h | h
    · rw [decide_eq_true h, decide_eq_true (by omega : i < f + 1), hz i (by omega), Bool.or_false]
    · rw [decide_eq_false (by omega : ¬ i < f)]
      rcases Nat.lt_or_ge i (f + 1) with h' | h'
      · have hi : i = f := by omega
        subst hi
        rw [decide_eq_true h']
        cases hp : P i
        · rw [if_neg (by simp), Nat.zero_testBit]; rfl
        · rw [if_pos rfl, Nat.testBit_two_pow_self]; rfl
      · rw [decide_eq_false (by omega : ¬ i < f + 1), hz i (by omega)]; rfl

/-- Does point number `i` have colour `c` on board `B`? -/
def colourAt (B : Spec.Board n) (c : Color) (i : Nat) : Bool :=
  if h : i < n * n then B (toPoint i h) == some c else false

/-- The bitboard representing board `B`. -/
def encode (B : Spec.Board n) : Go.Board :=
  ⟨maskBelow (colourAt B .black) (n * n), maskBelow (colourAt B .white) (n * n)⟩

theorem testBit_encode (B : Spec.Board n) (c : Color) (p : Point n) :
    ((encode B).stones c).testBit (idx p) = (B p == some c) := by
  cases c <;>
  · simp only [encode, Board.stones, testBit_maskBelow, idx_lt p, decide_true, Bool.true_and,
      colourAt, dite_true, toPoint_idx]

theorem WF.encode (B : Spec.Board n) : WF n (encode B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi; simp only [Bridge.encode, testBit_maskBelow, Bool.and_eq_true,
      decide_eq_true_eq] at hi; exact hi.1
  · intro i hi; simp only [Bridge.encode, testBit_maskBelow, Bool.and_eq_true,
      decide_eq_true_eq] at hi; exact hi.1
  · intro i hi
    simp only [Bridge.encode, testBit_maskBelow, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢
    obtain ⟨h1, h2⟩ := hi
    simp only [colourAt, h1, dite_true] at h2 ⊢
    cases hB : B (toPoint i h1) with
    | none => rw [hB] at h2; simp at h2
    | some c => rw [hB] at h2; cases c <;> simp_all

theorem decode_encode (B : Spec.Board n) : decode n (encode B) = B := by
  funext p
  have hb := testBit_encode B .black p
  have hw := testBit_encode B .white p
  simp only [Board.stones] at hb hw
  simp only [decode, hb, hw]
  cases B p with
  | none => rfl
  | some c => cases c <;> rfl

end Go.Bridge
