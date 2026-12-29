import LeanGo.Bridge.Bits

/-!
# Bridge, part 2: `reaching` computes reachability

`reaching n A T` grows the set of points of `A` next to `T` inside `A`, round by round,
for at most `n * n` rounds. This file proves that the rounds always suffice and that the
result is exactly the set of points with a path inside `A` to a point next to `T`
(`testBit_reaching`), provided `A` lies inside the grid.
-/

namespace Go.Bridge

open Spec

variable {n : Nat}

/-- `ReachIn A T p`: there is a path of adjacent points of `A`, starting at `p`, whose
last point is next to a point of `T`. -/
inductive ReachIn (A T : Nat) : Point n → Prop
  | base {p q : Point n} : A.testBit (idx p) = true → Adjacent p q → T.testBit (idx q) = true →
      ReachIn A T p
  | step {p q : Point n} : A.testBit (idx p) = true → Adjacent p q → ReachIn A T q →
      ReachIn A T p

/-- Set inclusion for bitmasks. -/
def Sub (X Y : Nat) : Prop := ∀ i, X.testBit i = true → Y.testBit i = true

/-- All points of `X` are in the grid. -/
def InGrid (n X : Nat) : Prop := ∀ i, X.testBit i = true → i < n * n

theorem Sub.trans {X Y Z : Nat} (h1 : Sub X Y) (h2 : Sub Y Z) : Sub X Z :=
  fun i h => h2 i (h1 i h)

theorem Sub.refl (X : Nat) : Sub X X := fun _ h => h

theorem InGrid.mono {X Y : Nat} (h : InGrid n Y) (hs : Sub X Y) : InGrid n X :=
  fun i hi => h i (hs i hi)

/-! ## Counting bits -/

theorem count_le_fuel : ∀ (f X : Nat), count f X ≤ f
  | 0, _ => Nat.le_refl 0
  | f + 1, X => by
    show X % 2 + count f (X / 2) ≤ f + 1
    have := count_le_fuel f (X / 2)
    have := Nat.mod_lt X (by decide : 2 > 0)
    omega

theorem Sub.div_two {X Y : Nat} (h : Sub X Y) : Sub (X / 2) (Y / 2) := by
  intro i hi
  rw [Nat.testBit_div_two] at hi ⊢
  exact h _ hi

theorem mod_two_eq_of_testBit (X : Nat) : X % 2 = if X.testBit 0 then 1 else 0 := by
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one X with h | h <;> simp [h]

theorem count_mono : ∀ (f : Nat) {X Y : Nat}, Sub X Y → count f X ≤ count f Y
  | 0, _, _, _ => Nat.le_refl 0
  | f + 1, X, Y, h => by
    show X % 2 + count f (X / 2) ≤ Y % 2 + count f (Y / 2)
    have := count_mono f h.div_two
    rw [mod_two_eq_of_testBit X, mod_two_eq_of_testBit Y]
    cases hx : X.testBit 0
    · simp only [Bool.false_eq_true, if_false]
      split <;> omega
    · simp [h 0 hx]; omega

/-- A strictly larger set (with a new bit below `f`) has a larger count. -/
theorem count_lt : ∀ (f : Nat) {X Y : Nat} {i : Nat}, Sub X Y → i < f →
    Y.testBit i = true → X.testBit i = false → count f X < count f Y
  | 0, _, _, _, _, hi, _, _ => absurd hi (Nat.not_lt_zero _)
  | f + 1, X, Y, i, h, hi, hy, hx => by
    show X % 2 + count f (X / 2) < Y % 2 + count f (Y / 2)
    rw [mod_two_eq_of_testBit X, mod_two_eq_of_testBit Y]
    cases i with
    | zero =>
      have := count_mono f h.div_two
      simp [hx, hy]; omega
    | succ i =>
      have := count_lt f (i := i) h.div_two (by omega)
        (by rw [Nat.testBit_div_two]; exact hy) (by rw [Nat.testBit_div_two]; exact hx)
      cases hx0 : X.testBit 0
      · simp only [Bool.false_eq_true, if_false]; split <;> omega
      · simp [h 0 hx0]; omega

theorem count_zero : ∀ f, count f 0 = 0
  | 0 => rfl
  | f + 1 => by show 0 % 2 + count f (0 / 2) = 0; rw [Nat.zero_div, count_zero f]

/-- A subset with the same count (below `n * n`) of a set in the grid is the same set. -/
theorem eq_of_count_eq {X Y : Nat} (hY : InGrid n Y) (h : Sub X Y)
    (hc : count (n * n) X = count (n * n) Y) : X = Y := by
  apply Nat.eq_of_testBit_eq; intro i
  cases hy : Y.testBit i
  · cases hx : X.testBit i
    · rfl
    · rw [h i hx] at hy; exact absurd hy (by simp)
  · cases hx : X.testBit i
    · have := count_lt (n * n) h (hY i hy) hy hx; omega
    · rfl

/-- A set in the grid with count 0 has no bits. -/
theorem empty_of_count_eq_zero {X : Nat} (hX : InGrid n X) (h : count (n * n) X = 0) :
    ∀ i, X.testBit i = false := by
  intro i
  cases hx : X.testBit i
  · rfl
  · have := count_lt (n * n) (X := 0) (fun j hj => by simp at hj) (hX i hx) hx (by simp)
    have h0 := count_zero (n * n)
    omega

/-! ## One round of growth -/

/-- One round: add the points of `A` next to `X`. -/
def next (n A X : Nat) : Nat := (X ||| nhbrs n X) &&& A

theorem testBit_next (A X : Nat) (i : Nat) :
    (next n A X).testBit i = ((X.testBit i || (nhbrs n X).testBit i) && A.testBit i) := by
  simp [next, Nat.testBit_and, Nat.testBit_or]

theorem grow_succ (f X A : Nat) :
    grow n (f + 1) X A = if next n A X = X then X else grow n f (next n A X) A := by
  simp only [grow, next]
  split <;> rename_i h <;> simp_all

theorem sub_next {A X : Nat} (h : Sub X A) : Sub X (next n A X) := by
  intro i hi; rw [testBit_next]; simp [hi, h i hi]

theorem next_sub (A X : Nat) : Sub (next n A X) A := by
  intro i hi; rw [testBit_next] at hi; simp at hi; exact hi.2

/-- A set is *closed* in `A` if it contains every point of `A` next to one of its points. -/
def Closed (n A X : Nat) : Prop :=
  ∀ p : Point n, A.testBit (idx p) = true → (∃ q, Adjacent p q ∧ X.testBit (idx q) = true) →
    X.testBit (idx p) = true

theorem closed_of_next_eq {A X : Nat} (h : next n A X = X) : Closed n A X := by
  intro p hA hq
  rw [← h, testBit_next, (testBit_nhbrs X p).mpr hq]
  simp [hA]

/-- A set with no bits is closed. -/
theorem closed_of_empty {A X : Nat} (h : ∀ i, X.testBit i = false) : Closed n A X := by
  intro p _ ⟨q, _, hq⟩
  rw [h] at hq; exact absurd hq (by simp)

theorem next_eq_of_empty {A X : Nat} (h : ∀ i, X.testBit i = false) : next n A X = X := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_next, h i]
  by_cases hi : i < n * n
  · obtain ⟨p, rfl⟩ := exists_idx hi
    have : (nhbrs n X).testBit (idx p) = false := by
      apply Bool.eq_false_iff.mpr; intro h'
      obtain ⟨q, _, hq⟩ := (testBit_nhbrs X p).mp h'
      rw [h] at hq; exact absurd hq (by simp)
    simp [this]
  · simp [testBit_nhbrs_ge X (by omega : n * n ≤ i)]

/-! ## Growing until nothing changes -/

theorem sub_grow (A : Nat) : ∀ (f : Nat) {X : Nat}, Sub X A → Sub X (grow n f X A)
  | 0, _, _ => Sub.refl _
  | f + 1, X, h => by
    rw [grow_succ]
    split
    · exact Sub.refl _
    · exact (sub_next h).trans (sub_grow A f (next_sub A X))

theorem grow_sub (A : Nat) : ∀ (f : Nat) {X : Nat}, Sub X A → Sub (grow n f X A) A
  | 0, _, h => h
  | f + 1, X, h => by
    rw [grow_succ]
    split
    · exact h
    · exact grow_sub A f (next_sub A X)

/-- With enough fuel, growth stops at a closed set: every round that changes the set adds
a point of the grid, and there are only `n * n` of them. -/
theorem grow_closed {A : Nat} (hA : InGrid n A) : ∀ (f : Nat) {X : Nat}, Sub X A →
    ((∀ i, X.testBit i = false) ∨ n * n < f + count (n * n) X) → Closed n A (grow n f X A)
  | 0, X, _, h => by
    rcases h with h | h
    · exact closed_of_empty h
    · -- (`exfalso` first: `omega` on a non-arithmetic goal would argue by contradiction
      -- classically)
      exfalso
      have := count_le_fuel (n * n) X; rw [Nat.zero_add] at h; omega
  | f + 1, X, hX, h => by
    rw [grow_succ]
    split
    · rename_i he; exact closed_of_next_eq he
    · rename_i hne
      apply grow_closed hA f (next_sub A X)
      right
      -- the round changed the set, so it added a point of the grid
      have hle := count_mono (n * n) (sub_next (n := n) hX)
      have hlt : count (n * n) X < count (n * n) (next n A X) := by
        rcases Nat.lt_or_eq_of_le hle with h' | h'
        · exact h'
        · exact absurd (eq_of_count_eq (hA.mono (next_sub A X)) (sub_next hX) h').symm hne
      rcases h with h | h
      · exact absurd (next_eq_of_empty h) hne
      · omega

/-! ## Reaching -/

/-- Every point that `grow` adds has a path to `T`, if every point of the seed has. -/
theorem grow_sound {A T : Nat} : ∀ (f : Nat) {X : Nat},
    (∀ i, X.testBit i = true → ∃ p : Point n, idx p = i ∧ ReachIn A T p) →
    ∀ i, (grow n f X A).testBit i = true → ∃ p : Point n, idx p = i ∧ ReachIn A T p
  | 0, _, h => h
  | f + 1, X, h => by
    rw [grow_succ]
    split
    · exact h
    · apply grow_sound f
      intro i hi
      rw [testBit_next] at hi
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hi
      obtain ⟨hi | hi, hA⟩ := hi
      · exact h i hi
      · have hlt : i < n * n := by
          rcases Nat.lt_or_ge i (n * n) with hc | hc
          · exact hc
          · rw [testBit_nhbrs_ge X hc] at hi; exact absurd hi (by simp)
        obtain ⟨p, rfl⟩ := exists_idx hlt
        obtain ⟨q, hadj, hq⟩ := (testBit_nhbrs X p).mp hi
        obtain ⟨q', hq', hr⟩ := h _ hq
        rw [idx_inj hq'] at hr
        exact ⟨p, rfl, .step hA hadj hr⟩

/-- `reaching n A T` contains exactly the points of `A` with a path inside `A` to a point
next to `T` (for `A` inside the grid). -/
theorem testBit_reaching {A T : Nat} (hA : InGrid n A) (p : Point n) :
    (reaching n A T).testBit (idx p) = true ↔ ReachIn A T p := by
  have hseed : Sub (A &&& nhbrs n T) A := by
    intro i hi; rw [Nat.testBit_and] at hi; simp at hi; exact hi.1
  constructor
  · intro h
    obtain ⟨p', hp', hr⟩ := grow_sound (n * n) (X := A &&& nhbrs n T) (A := A) (T := T)
      (by
        intro i hi
        rw [Nat.testBit_and, Bool.and_eq_true] at hi
        have hlt := hA i hi.1
        obtain ⟨p, rfl⟩ := exists_idx hlt
        obtain ⟨q, hadj, hq⟩ := (testBit_nhbrs T p).mp hi.2
        exact ⟨p, rfl, .base hi.1 hadj hq⟩) _ h
    rwa [idx_inj hp'] at hr
  · intro h
    have hc : Closed n A (reaching n A T) := by
      apply grow_closed hA (n * n) hseed
      rcases Nat.eq_zero_or_pos (count (n * n) (A &&& nhbrs n T)) with h0 | h0
      · exact Or.inl (empty_of_count_eq_zero (hA.mono hseed) h0)
      · right; omega
    have hs : Sub (A &&& nhbrs n T) (reaching n A T) := sub_grow A (n * n) hseed
    induction h with
    | base hA' hadj hT =>
      apply hs
      rw [Nat.testBit_and, hA', (testBit_nhbrs T _).mpr ⟨_, hadj, hT⟩]; rfl
    | step hA' hadj _ ih => exact hc _ hA' ⟨_, hadj, ih⟩

theorem reaching_sub (A T : Nat) : Sub (reaching n A T) A := by
  apply grow_sub
  intro i hi; rw [Nat.testBit_and] at hi; simp at hi; exact hi.1

end Go.Bridge
