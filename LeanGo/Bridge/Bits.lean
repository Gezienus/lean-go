import LeanGo.Bitboard

/-!
# Bridge, part 1: what the bitmask operations compute

Point `p` of the specification is bit `idx p = row · n + col` of a bitmask. This file
characterises the bits of `full`, `compl`, the shifts and `nhbrs` in terms of points
and adjacency (`testBit_nhbrs`), and relates `count` to the length of a list.
-/

namespace Go.Bridge

open Spec

variable {n : Nat}

/-! ## Points as bit positions -/

/-- The bit that represents point `p`. -/
def idx (p : Point n) : Nat := p.row.val * n + p.col.val

theorem row_mul_add_lt {r c : Nat} (hr : r < n) (hc : c < n) : r * n + c < n * n := by
  have : (r + 1) * n ≤ n * n := Nat.mul_le_mul_right n hr
  rw [Nat.succ_mul] at this
  omega

theorem idx_lt (p : Point n) : idx p < n * n := row_mul_add_lt p.row.isLt p.col.isLt

theorem mul_add_mod_of_lt {r c : Nat} (hc : c < n) : (r * n + c) % n = c := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

theorem mul_add_div_of_lt {r c : Nat} (hc : c < n) : (r * n + c) / n = r := by
  have hn : 0 < n := by omega
  rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hc, Nat.add_zero]

/-- Two rows-and-columns give the same number only if they agree. -/
theorem mul_add_inj {r c r' c' : Nat} (hc : c < n) (hc' : c' < n)
    (h : r * n + c = r' * n + c') : r = r' ∧ c = c' := by
  have h1 := mul_add_div_of_lt (r := r) hc
  have h2 := mul_add_div_of_lt (r := r') hc'
  have h3 := mul_add_mod_of_lt (r := r) hc
  have h4 := mul_add_mod_of_lt (r := r') hc'
  rw [h] at h1 h3
  exact ⟨h1.symm.trans h2, h3.symm.trans h4⟩

theorem idx_inj {p q : Point n} (h : idx p = idx q) : p = q := by
  obtain ⟨h1, h2⟩ := mul_add_inj p.col.isLt q.col.isLt h
  cases p; cases q
  simp only [Point.mk.injEq]
  exact ⟨Fin.ext h1, Fin.ext h2⟩

/-- The point represented by bit `i < n * n`. -/
def toPoint (i : Nat) (h : i < n * n) : Point n :=
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at h)
  ⟨⟨i / n, (Nat.div_lt_iff_lt_mul hn).mpr h⟩, ⟨i % n, Nat.mod_lt i hn⟩⟩

theorem idx_toPoint (i : Nat) (h : i < n * n) : idx (toPoint i h) = i := by
  simp only [idx, toPoint]
  rw [Nat.mul_comm]; exact Nat.div_add_mod i n

theorem toPoint_idx (p : Point n) : toPoint (idx p) (idx_lt p) = p :=
  idx_inj (idx_toPoint _ _)

/-- Every bit below `n * n` represents a point. -/
theorem exists_idx {i : Nat} (h : i < n * n) : ∃ p : Point n, idx p = i :=
  ⟨toPoint i h, idx_toPoint i h⟩

/-! ## Full set and complement -/

/-- The bits of `2^m - 1`. (Core Lean has this lemma too, but its proof uses the axiom
of choice, which the generated proofs avoid.) -/
theorem testBit_two_pow_sub_one' : ∀ (m i : Nat), (2 ^ m - 1).testBit i = decide (i < m)
  | 0, i => by simp
  | m + 1, i => by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have he : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by rw [Nat.pow_succ]; omega
    cases i with
    | zero => rw [he, Nat.testBit_zero]; simp
    | succ i =>
      rw [← Nat.testBit_div_two, he]
      have : (2 * (2 ^ m - 1) + 1) / 2 = 2 ^ m - 1 := by omega
      rw [this, testBit_two_pow_sub_one' m i]
      simp

theorem pow_lt_pow_of_lt {m i : Nat} (h : m < i) : 2 ^ m < 2 ^ i := by
  have h1 : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h
  have h2 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [Nat.pow_succ] at h1; omega

theorem testBit_full (i : Nat) : (full n).testBit i = decide (i < n * n) := by
  simp only [full, testBit_two_pow_sub_one']

theorem testBit_compl (S i : Nat) :
    (compl n S).testBit i = (decide (i < n * n) && !S.testBit i) := by
  simp only [compl, Nat.testBit_xor, Nat.testBit_and, testBit_full]
  cases decide (i < n * n) <;> cases S.testBit i <;> rfl

/-! ## The first and the last column -/

/-- The repunit `1 + 2^n + … + 2^((k-1)·n)`: bits `0, n, …, (k-1)·n`. -/
def rep (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => 2 ^ (k * n) + rep n k

theorem rep_mul (n : Nat) : ∀ k, rep n k * (2 ^ n - 1) = 2 ^ (k * n) - 1
  | 0 => by simp [rep]
  | k + 1 => by
    have ih := rep_mul n k
    have ha : 1 ≤ 2 ^ (k * n) := Nat.one_le_two_pow
    have hb : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hab : 2 ^ ((k + 1) * n) = 2 ^ (k * n) * 2 ^ n := by
      rw [Nat.succ_mul, Nat.pow_add]
    show (2 ^ (k * n) + rep n k) * (2 ^ n - 1) = 2 ^ ((k + 1) * n) - 1
    rw [Nat.add_mul, ih, hab, Nat.mul_sub_one]
    have : 2 ^ (k * n) ≤ 2 ^ (k * n) * 2 ^ n := Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem rep_lt (n : Nat) (hn : 0 < n) (k : Nat) : rep n k < 2 ^ (k * n) := by
  have h := rep_mul n k
  have hb : 2 ≤ 2 ^ n := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    simpa using this
  have : rep n k ≤ rep n k * (2 ^ n - 1) := Nat.le_mul_of_pos_right _ (by omega)
  have : 1 ≤ 2 ^ (k * n) := Nat.one_le_two_pow
  omega

/-- Bit `i` of `2^m + x`, for `x < 2^m`. -/
theorem testBit_two_pow_add {m x : Nat} (hx : x < 2 ^ m) (i : Nat) :
    (2 ^ m + x).testBit i = (x.testBit i || decide (i = m)) := by
  rcases Nat.lt_trichotomy i m with h | rfl | h
  · rw [Nat.testBit_two_pow_add_gt h]; simp [Nat.ne_of_lt h]
  · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]; simp
  · have h1 : 2 ^ m + x < 2 ^ i := by
      have : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) h
      rw [Nat.pow_succ] at this; omega
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow (Nat.lt_trans hx (pow_lt_pow_of_lt h))]
    simp [Nat.ne_of_gt h]

theorem testBit_rep (hn : 0 < n) : ∀ (k i : Nat),
    (rep n k).testBit i = true ↔ i < k * n ∧ i % n = 0
  | 0, i => by simp [rep]
  | k + 1, i => by
    simp only [rep]
    rw [testBit_two_pow_add (rep_lt n hn k), Bool.or_eq_true, testBit_rep hn k i,
      decide_eq_true_eq, Nat.succ_mul]
    constructor
    · rintro (⟨h1, h2⟩ | rfl)
      · exact ⟨by omega, h2⟩
      · refine ⟨by omega, ?_⟩
        rw [Nat.mul_comm]; exact Nat.mul_mod_right n k
    · rintro ⟨h1, h2⟩
      by_cases h : i < k * n
      · exact Or.inl ⟨h, h2⟩
      · right
        have hd : i = k * n + (i - k * n) := by omega
        have : (i - k * n) % n = 0 := by
          rw [hd, mul_add_mod_of_lt (by omega)] at h2
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [Nat.mod_eq_of_lt (by omega)] at this
        omega

theorem col0_eq : col0 n = rep n n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · have hb : 0 < 2 ^ n - 1 := by
      have : 2 ≤ 2 ^ n := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
        simpa using this
      omega
    simp only [col0, full]
    rw [← rep_mul n n, Nat.mul_div_cancel _ hb]

/-- Bit `i` of the first column: `i` is a point in column 0. -/
theorem testBit_col0 (i : Nat) :
    (col0 n).testBit i = true ↔ i < n * n ∧ i % n = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [col0, full]
  · rw [col0_eq, testBit_rep hn]

/-! ## Bits of the shifts, at points -/

theorem testBit_shiftW (S : Nat) (p : Point n) :
    (shiftW n S).testBit (idx p) =
      (decide (p.col.val + 1 < n) && S.testBit (idx p + 1)) := by
  simp only [shiftW, Nat.testBit_shiftRight, Nat.testBit_and, testBit_compl]
  rw [Nat.add_comm 1 (idx p)]
  have hp := p.col.isLt
  have hr := p.row.isLt
  by_cases h : p.col.val + 1 < n
  · have h1 : idx p + 1 < n * n := by
      have := row_mul_add_lt hr h; simp only [idx]; omega
    have h2 : (col0 n).testBit (idx p + 1) = false := by
      apply Bool.eq_false_iff.mpr; intro h'
      have := ((testBit_col0 _).mp h').2
      simp only [idx, Nat.add_assoc, mul_add_mod_of_lt h] at this
      omega
    simp [h, h1, h2]
  · by_cases h1 : idx p + 1 < n * n
    · have h2 : (col0 n).testBit (idx p + 1) = true := by
        have hc : p.col.val + 1 = n := by omega
        have he : idx p + 1 = (p.row.val + 1) * n := by
          simp only [idx, Nat.succ_mul]; omega
        apply (testBit_col0 _).mpr
        refine ⟨h1, ?_⟩
        rw [he]; exact Nat.mul_mod_left _ _
      simp [h, h2]
    · simp [h, h1]

theorem testBit_shiftE (S : Nat) (p : Point n) :
    (shiftE n S).testBit (idx p) =
      (decide (1 ≤ p.col.val) && S.testBit (idx p - 1)) := by
  simp only [shiftE, colLast, Nat.testBit_shiftLeft, Nat.testBit_and, testBit_compl]
  have hp := p.col.isLt
  have hr := p.row.isLt
  have hlt := idx_lt p
  by_cases h : 1 ≤ p.col.val
  · have h1 : idx p ≥ 1 := by simp only [idx]; omega
    have h3 : idx p - 1 ≥ n - 1 → (col0 n).testBit (idx p - 1 - (n - 1)) = false := by
      intro hge
      apply Bool.eq_false_iff.mpr; intro h'
      have := ((testBit_col0 _).mp h').2
      rcases Nat.eq_zero_or_pos p.row.val with h0 | h0
      · simp only [idx, h0, Nat.zero_mul, Nat.zero_add] at hge; omega
      · have he : idx p - 1 - (n - 1) = (p.row.val - 1) * n + p.col.val := by
          simp only [idx]
          have : p.row.val * n = (p.row.val - 1) * n + n := by
            rw [← Nat.succ_mul]; congr 1; omega
          omega
        rw [he, mul_add_mod_of_lt hp] at this
        omega
    simp only [h, h1, show idx p - 1 < n * n by omega, decide_true, Bool.true_and]
    by_cases hge : idx p - 1 ≥ n - 1
    · simp [h3 hge]
    · have : ¬ (n - 1 ≤ idx p - 1) := hge
      simp [this]
  · have h0 : p.col.val = 0 := by omega
    rcases Nat.eq_zero_or_pos p.row.val with hr0 | hr0
    · have : idx p = 0 := by simp only [idx, hr0, h0]; simp
      simp [h, this]
    · have h3 : (n - 1 ≤ idx p - 1) ∧ (col0 n).testBit (idx p - 1 - (n - 1)) = true := by
        have he : idx p - 1 - (n - 1) = (p.row.val - 1) * n := by
          simp only [idx, h0, Nat.add_zero]
          have : p.row.val * n = (p.row.val - 1) * n + n := by
            rw [← Nat.succ_mul]; congr 1; omega
          omega
        have hge : idx p - 1 ≥ n - 1 := by
          simp only [idx, h0, Nat.add_zero]
          have : p.row.val * n ≥ 1 * n := Nat.mul_le_mul_right n hr0
          omega
        refine ⟨hge, ?_⟩
        apply (testBit_col0 _).mpr
        rw [he]
        refine ⟨?_, Nat.mul_mod_left _ _⟩
        have : (p.row.val - 1) * n + 0 < n * n := row_mul_add_lt (by omega) (by omega)
        omega
      have hi : 1 ≤ idx p := by simp only [idx, h0, Nat.add_zero]; have := Nat.mul_le_mul_right n hr0; omega
      have hn : n ≤ idx p := by have := h3.1; omega
      simp [h, h3.2, hi, hn]

theorem testBit_shiftN (S : Nat) (p : Point n) :
    (shiftN n S).testBit (idx p) =
      (decide (p.row.val + 1 < n) && S.testBit (idx p + n)) := by
  simp only [shiftN, Nat.testBit_shiftRight, Nat.testBit_and, testBit_full]
  rw [Nat.add_comm n (idx p)]
  have hp := p.col.isLt
  by_cases h : p.row.val + 1 < n
  · have : idx p + n < n * n := by
      have := row_mul_add_lt h hp
      simp only [idx, Nat.succ_mul] at this ⊢; omega
    simp [h, this]
  · have : ¬ idx p + n < n * n := by
      have hr : p.row.val + 1 = n := by have := p.row.isLt; omega
      simp only [idx]
      have : (p.row.val + 1) * n = n * n := by rw [hr]
      rw [Nat.succ_mul] at this; omega
    simp [h, this]

theorem testBit_shiftS (S : Nat) (p : Point n) :
    (shiftS n S).testBit (idx p) =
      (decide (1 ≤ p.row.val) && S.testBit (idx p - n)) := by
  simp only [shiftS, Nat.testBit_and, Nat.testBit_shiftLeft, testBit_full]
  have hlt := idx_lt p
  have hp := p.col.isLt
  by_cases h : 1 ≤ p.row.val
  · have : idx p ≥ n := by
      simp only [idx]; have := Nat.mul_le_mul_right n h; omega
    simp [h, this, hlt]
  · have : ¬ idx p ≥ n := by
      simp only [idx, show p.row.val = 0 by omega]; omega
    simp [h, this]

/-- Bits of `nhbrs` beyond the grid are never set. -/
theorem testBit_nhbrs_ge (S : Nat) {i : Nat} (hi : n * n ≤ i) : (nhbrs n S).testBit i = false := by
  simp only [nhbrs, shiftW, shiftE, shiftN, shiftS, colLast, Nat.testBit_or, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_shiftLeft, testBit_compl, testBit_full]
  have e1 : decide (1 + i < n * n) = false := by simp; omega
  have e3 : decide (n + i < n * n) = false := by simp; omega
  have e4 : decide (i < n * n) = false := by simp; omega
  simp only [e1, e3, e4, Bool.and_false, Bool.false_and, Bool.or_false, Bool.false_or]
  -- the remaining shift: bit `i - 1`, which is either outside the grid or in the last column
  by_cases hi1 : i - 1 < n * n
  · have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hi1
      · exact h
    have hi' : i - 1 = (n - 1) * n + (n - 1) := by
      have : (n - 1 + 1) * n = n * n := by rw [Nat.sub_add_cancel hn]
      rw [Nat.succ_mul] at this; omega
    have hc : (col0 n).testBit (i - 1 - (n - 1)) = true := by
      apply (testBit_col0 _).mpr
      rw [hi', Nat.add_sub_cancel]
      refine ⟨?_, Nat.mul_mod_left _ _⟩
      have : (n - 1) * n + 0 < n * n := row_mul_add_lt (by omega) (by omega)
      omega
    have hge : i - 1 ≥ n - 1 := by
      rw [hi']; omega
    simp [hc, hge, hi1]
  · simp [hi1]

/-! ## Neighbours -/

/-- `nhbrs n S` contains point `p` iff `p` is adjacent to a point of `S`. -/
theorem testBit_nhbrs (S : Nat) (p : Point n) :
    (nhbrs n S).testBit (idx p) = true ↔ ∃ q : Point n, Adjacent p q ∧ S.testBit (idx q) = true := by
  have hc := p.col.isLt
  have hr := p.row.isLt
  simp only [nhbrs, Nat.testBit_or, testBit_shiftW, testBit_shiftE, testBit_shiftN,
    testBit_shiftS, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro (((⟨h, hs⟩ | ⟨h, hs⟩) | ⟨h, hs⟩) | ⟨h, hs⟩)
    · refine ⟨⟨p.row, ⟨p.col.val + 1, h⟩⟩, Or.inl ⟨rfl, Or.inl rfl⟩, ?_⟩
      simpa [idx, Nat.add_assoc] using hs
    · refine ⟨⟨p.row, ⟨p.col.val - 1, by omega⟩⟩, Or.inl ⟨rfl, Or.inr (by simp; omega)⟩, ?_⟩
      have : idx p - 1 = p.row.val * n + (p.col.val - 1) := by simp only [idx]; omega
      show S.testBit (p.row.val * n + (p.col.val - 1)) = true
      rw [← this]; exact hs
    · refine ⟨⟨⟨p.row.val + 1, h⟩, p.col⟩, Or.inr ⟨rfl, Or.inl rfl⟩, ?_⟩
      have : idx p + n = (p.row.val + 1) * n + p.col.val := by simp only [idx, Nat.succ_mul]; omega
      show S.testBit ((p.row.val + 1) * n + p.col.val) = true
      rw [← this]; exact hs
    · refine ⟨⟨⟨p.row.val - 1, by omega⟩, p.col⟩, Or.inr ⟨rfl, Or.inr (by simp; omega)⟩, ?_⟩
      have : idx p - n = (p.row.val - 1) * n + p.col.val := by
        simp only [idx]
        have : p.row.val * n = (p.row.val - 1) * n + n := by
          rw [← Nat.succ_mul]; congr 1; omega
        omega
      show S.testBit ((p.row.val - 1) * n + p.col.val) = true
      rw [← this]; exact hs
  · rintro ⟨q, hadj, hs⟩
    rcases hadj with ⟨hrow, h | h⟩ | ⟨hcol, h⟩
    · left; left; left
      refine ⟨by rw [h]; exact q.col.isLt, ?_⟩
      have : idx q = idx p + 1 := by simp only [idx, hrow, ← h]; omega
      rwa [this] at hs
    · left; left; right
      refine ⟨by omega, ?_⟩
      have : idx q = idx p - 1 := by simp only [idx, hrow, ← h]; omega
      rwa [this] at hs
    · rcases h with h | h
      · left; right
        refine ⟨by rw [h]; exact q.row.isLt, ?_⟩
        have : idx q = idx p + n := by simp only [idx, hcol, ← h, Nat.succ_mul]; omega
        rwa [this] at hs
      · right
        refine ⟨by omega, ?_⟩
        have : idx q = idx p - n := by
          simp only [idx, hcol, ← h, Nat.succ_mul]; omega
        rwa [this] at hs

/-! ## Counting -/

/-- `count f S` is the number of bits below `f` that are set. -/
theorem count_eq_length (f S : Nat) :
    count f S = ((List.range f).filter (fun i => S.testBit i)).length := by
  induction f generalizing S with
  | zero => rfl
  | succ f ih =>
    simp only [count]
    rw [ih, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    have h1 : (List.filter ((fun i => (S / 2).testBit i)) (List.range f)) =
        List.filter ((fun i => S.testBit i) ∘ Nat.succ) (List.range f) := by
      congr 1; funext i
      simp only [Function.comp, Nat.succ_eq_add_one]
      rw [← Nat.testBit_div_two]
    rw [h1, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one S with h | h <;> simp [h, List.length_map] <;> omega

end Go.Bridge
