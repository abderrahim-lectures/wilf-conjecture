import Mathlib

/-!
# Boolean activation envelope for the concentrated Key Lemma

This file formalizes the Boolean activation calculation behind Theorem A of
`results/key-lemma.md` (large `n` band envelope).  The real-table threshold
reduction is not included here; the theorem below is the purely arithmetic
activation minimization.
-/

open scoped BigOperators
open Finset

namespace EnvelopeBoolean

/-! ## Binomial notation and identities -/

/-- `B_r = C(n + r - 2, r)` over `ℚ`. -/
noncomputable def B (n r : ℕ) : ℚ := ((n + r - 2).choose r : ℚ)

lemma B_zero {n : ℕ} (hn : 2 ≤ n) : B n 0 = 1 := by
  unfold B
  simp

lemma B_one {n : ℕ} (hn : 2 ≤ n) : B n 1 = (n : ℚ) - 1 := by
  unfold B
  rw [show n + 1 - 2 = n - 1 by omega, Nat.choose_one_right]
  rw [Nat.cast_sub (by omega : 1 ≤ n)]
  norm_num

lemma B_pos {n r : ℕ} (hn : 2 ≤ n) : 0 < B n r := by
  unfold B
  apply Nat.cast_pos.mpr
  apply Nat.choose_pos
  omega

lemma B_succ_mul {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    B n (r + 1) * ((r + 1 : ℕ) : ℚ) = B n r * ((n + r - 1 : ℕ) : ℚ) := by
  unfold B
  have h1 := Nat.choose_mul_succ_eq (n + r - 2) r
  have h2 := Nat.choose_succ_right_eq (n + r - 1) r
  have hsub : n + r - 1 - r = n - 1 := by omega
  have h1a : n + r - 2 + 1 = n + r - 1 := by omega
  rw [h1a] at h1
  rw [hsub] at h1 h2
  have h1' : ((n + r - 2).choose r : ℚ) * ((n + r - 1 : ℕ) : ℚ) =
      ((n + r - 1).choose r : ℚ) * ((n - 1 : ℕ) : ℚ) := by
    exact_mod_cast h1
  have h2' : ((n + r - 1).choose (r + 1) : ℚ) * ((r + 1 : ℕ) : ℚ) =
      ((n + r - 1).choose r : ℚ) * ((n - 1 : ℕ) : ℚ) := by
    exact_mod_cast h2
  have harg : n + (r + 1) - 2 = n + r - 1 := by omega
  rw [harg, h2']
  exact h1'.symm

/-- Hockey-stick sum `sum_{r=0}^l B_r = C(n+l-1, l)`. -/
lemma sum_B_range {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    (∑ r ∈ Finset.range (l + 1), B n r) = ((n + l - 1).choose l : ℚ) := by
  induction l with
  | zero =>
      have harg : n + 0 - 1 = n - 1 := by omega
      simp [B, harg]
  | succ l ih =>
      rw [Finset.sum_range_succ, ih]
      have harg2 : n + (l + 1) - 2 = n + l - 1 := by omega
      have hargR : n + (l + 1) - 1 = n + l := by omega
      unfold B
      rw [harg2, hargR]
      have hpascal := Nat.choose_succ_succ (n + l - 1) l
      have hL : (n + l - 1).succ = n + l := by omega
      rw [hL] at hpascal
      have hpascal' : ((n + l).choose (l + 1) : ℚ) =
          ((n + l - 1).choose l : ℚ) + ((n + l - 1).choose (l + 1) : ℚ) := by
        exact_mod_cast hpascal
      rw [hpascal']


/-- `H n l = sum_{r=0}^l B n r`. -/
noncomputable def H (n l : ℕ) : ℚ := ∑ r ∈ Finset.range (l + 1), B n r

lemma H_eq {n : ℕ} (hn : 2 ≤ n) (l : ℕ) :
    H n l = ((n + l - 1).choose l : ℚ) :=
  sum_B_range hn l

/-- `(N+1) B_{N+1} = (n-1) H_N`. -/
lemma succ_mul_B {n N : ℕ} (hn : 2 ≤ n) :
    ((N + 1 : ℕ) : ℚ) * B n (N + 1) = ((n - 1 : ℕ) : ℚ) * H n N := by
  rw [H_eq hn]
  unfold B
  have harg : n + (N + 1) - 2 = n + N - 1 := by omega
  rw [harg]
  have h := Nat.choose_succ_right_eq (n + N - 1) N
  have hsub : n + N - 1 - N = n - 1 := by omega
  rw [hsub] at h
  have hq : ((n + N - 1).choose (N + 1) : ℚ) * ((N + 1 : ℕ) : ℚ) =
      ((n + N - 1).choose N : ℚ) * ((n - 1 : ℕ) : ℚ) := by
    exact_mod_cast h
  simpa [mul_comm, mul_left_comm, mul_assoc] using hq

/-- Weighted hockey-stick identity `sum_{r=0}^N (N-r) B_r = (N/n) H_N`. -/
lemma sum_range_weighted {n : ℕ} (hn : 2 ≤ n) (N : ℕ) :
    (∑ r ∈ Finset.range (N + 1), ((N - r : ℕ) : ℚ) * B n r) =
      ((N : ℚ) / (n : ℚ)) * H n N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      have hlast : ((N + 1 - (N + 1) : ℕ) : ℚ) * B n (N + 1) = 0 := by simp
      rw [hlast, add_zero]
      -- split (N+1-r) = (N-r)+1 for r <= N
      have hsplit : (∑ r ∈ Finset.range (N + 1),
            ((N + 1 - r : ℕ) : ℚ) * B n r) =
          (∑ r ∈ Finset.range (N + 1), ((N - r : ℕ) : ℚ) * B n r) +
            (∑ r ∈ Finset.range (N + 1), B n r) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_range] at hr
        have hcast : ((N + 1 - r : ℕ) : ℚ) = ((N - r : ℕ) : ℚ) + 1 := by
          rw [Nat.cast_sub (by omega : r ≤ N + 1), Nat.cast_sub (by omega : r ≤ N)]
          push_cast
          ring
        rw [hcast]
        ring
      rw [hsplit, ih]
      have hH : H n (N + 1) = H n N + B n (N + 1) := by
        unfold H
        rw [Finset.sum_range_succ]
      rw [hH]
      have hsucc := succ_mul_B (n := n) hn (N := N)
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hHsum : (∑ r ∈ Finset.range (N + 1), B n r) = H n N := rfl
      rw [hHsum]
      have hsucc' : ((N : ℚ) + 1) * B n (N + 1) = ((n : ℚ) - 1) * H n N := by
        have h1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
        rw [← h1]
        simpa [Nat.cast_add, Nat.cast_one] using hsucc
      apply mul_left_cancel₀ hn0
      field_simp [hn0]
      push_cast
      nlinarith [hsucc']


/-- Splitting the bottom element off an `Icc` sum. -/
lemma sum_Icc_succ_bot_eq {M : Type*} [AddCommGroup M] (f : ℕ → M) {a b : ℕ}
    (hab : a ≤ b) :
    (∑ k ∈ Finset.Icc (a + 1) b, f k) = (∑ k ∈ Finset.Icc a b, f k) - f a := by
  have h : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : a ∉ Finset.Icc (a + 1) b := by
    simp only [Finset.mem_Icc]
    omega
  rw [h, Finset.sum_insert hnot]
  abel

/-- The cutoff function `F_s` of the large-`n` envelope proof. -/
noncomputable def F (n q s : ℕ) : ℚ :=
  H n (q - 2)
    + ((q : ℚ) / (n : ℚ)) * (∑ r ∈ Finset.Icc s (q - 2), B n r)
    - ((q - s : ℕ) : ℚ) * (∑ r ∈ Finset.Icc 3 (s - 1), B n r)
    - ∑ r ∈ Finset.Icc s (q - 2), ((q - r - 1 : ℕ) : ℚ) * B n r

/-- First finite difference of `F_s` for `3 ≤ s ≤ q-2`. -/
lemma F_succ_sub {n q s : ℕ} (hn : 2 ≤ n) (hs3 : 3 ≤ s) (hsq : s ≤ q - 2) :
    F n q (s + 1) - F n q s =
      (∑ r ∈ Finset.Icc 3 (s - 1), B n r) -
        ((q : ℚ) / (n : ℚ)) * B n s := by
  have hq4 : 4 ≤ q := by omega
  unfold F
  have hS1 : (∑ r ∈ Finset.Icc (s + 1) (q - 2), B n r) =
      (∑ r ∈ Finset.Icc s (q - 2), B n r) - B n s := by
    have := sum_Icc_succ_bot_eq (fun r => B n r) (a := s) (b := q - 2) (by omega)
    exact this
  have hS2 : (∑ r ∈ Finset.Icc 3 ((s + 1) - 1), B n r) =
      (∑ r ∈ Finset.Icc 3 (s - 1), B n r) + B n s := by
    have hs1 : (s + 1) - 1 = (s - 1) + 1 := by omega
    rw [hs1]
    have := Finset.sum_Icc_succ_top (a := 3) (b := s - 1)
      (by omega : 3 ≤ (s - 1) + 1) (fun r => B n r)
    have hs : s - 1 + 1 = s := by omega
    rw [hs] at this
    exact this
  have hS3 : (∑ r ∈ Finset.Icc (s + 1) (q - 2),
        ((q - r - 1 : ℕ) : ℚ) * B n r) =
      (∑ r ∈ Finset.Icc s (q - 2), ((q - r - 1 : ℕ) : ℚ) * B n r) -
        ((q - s - 1 : ℕ) : ℚ) * B n s := by
    have := sum_Icc_succ_bot_eq (fun r => ((q - r - 1 : ℕ) : ℚ) * B n r)
      (a := s) (b := q - 2) (by omega)
    exact this
  have hqcast : ((q - (s + 1) : ℕ) : ℚ) = ((q - s : ℕ) : ℚ) - 1 := by
    have hs1 : s + 1 ≤ q := by omega
    rw [Nat.cast_sub (by omega : s + 1 ≤ q),
      Nat.cast_sub (by omega : s ≤ q)]
    push_cast
    ring
  have hqcast2 : ((q - s : ℕ) : ℚ) = ((q - s - 1 : ℕ) : ℚ) + 1 := by
    have : q - s = (q - s - 1) + 1 := by omega
    rw [this]
    push_cast
    ring
  rw [hS1, hS2, hS3, hqcast, hqcast2]
  ring

/-- The exceptional first difference `F_3 - F_2` (where the lower sum is empty). -/
lemma F_three_sub_two {n q : ℕ} (hn : 2 ≤ n) (hq : 4 ≤ q) :
    F n q 3 - F n q 2 =
      (((q : ℚ) - 3) - (q : ℚ) / (n : ℚ)) * B n 2 := by
  unfold F
  have hempty1 : Finset.Icc 3 (2 - 1 : ℕ) = (∅ : Finset ℕ) := by
    ext r; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  have hempty2 : Finset.Icc 3 (3 - 1 : ℕ) = (∅ : Finset ℕ) := by
    ext r; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [hempty1, hempty2]
  simp only [Finset.sum_empty, mul_zero, sub_zero]
  have hS1 : (∑ r ∈ Finset.Icc 3 (q - 2), B n r) =
      (∑ r ∈ Finset.Icc 2 (q - 2), B n r) - B n 2 := by
    have := sum_Icc_succ_bot_eq (fun r => B n r) (a := 2) (b := q - 2) (by omega)
    exact this
  have hS3 : (∑ r ∈ Finset.Icc 3 (q - 2),
        ((q - r - 1 : ℕ) : ℚ) * B n r) =
      (∑ r ∈ Finset.Icc 2 (q - 2),
        ((q - r - 1 : ℕ) : ℚ) * B n r) - ((q - 3 : ℕ) : ℚ) * B n 2 := by
    have := sum_Icc_succ_bot_eq
      (fun r => ((q - r - 1 : ℕ) : ℚ) * B n r) (a := 2) (b := q - 2) (by omega)
    exact this
  have hqcast : ((q - 3 : ℕ) : ℚ) = (q : ℚ) - 3 := by
    rw [Nat.cast_sub (by omega : 3 ≤ q)]; norm_num
  have hqcast2 : ((q - (3 : ℕ) : ℕ) : ℚ) = (q : ℚ) - 3 := hqcast
  rw [hS1, hS3, hqcast]
  ring


/-- Sum over the two initial indices: `B_0 + B_1 = n`. -/
lemma B_zero_add_one {n : ℕ} (hn : 2 ≤ n) : B n 0 + B n 1 = (n : ℚ) := by
  rw [B_zero hn, B_one hn]
  ring

/-- Removing `r = 0, 1` from `H n (q-2)`. -/
lemma H_sub_first_two {n q : ℕ} (hn : 2 ≤ n) (hq : 4 ≤ q) :
    H n (q - 2) - (B n 0 + B n 1) =
      ∑ r ∈ Finset.Icc 2 (q - 2), B n r := by
  unfold H
  have hset : Finset.range ((q - 2) + 1) =
      ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 (q - 2) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 (q - 2)) := by
    rw [Finset.disjoint_left]
    intro r hr hr2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    simp only [Finset.mem_Icc] at hr2
    omega
  rw [show (q - 2) + 1 = q - 1 by omega] at *
  rw [hset, Finset.sum_union hdisj]
  have h01 : (∑ r ∈ ({0, 1} : Finset ℕ), B n r) = B n 0 + B n 1 := by
    simp [Finset.sum_insert]
  rw [h01]
  ring

/-- Weighted sum over `0..q-2` with coefficient `q-r-1`. -/
lemma weighted_range_eq {n q : ℕ} (hn : 2 ≤ n) (hq : 4 ≤ q) :
    (∑ r ∈ Finset.range (q - 1), ((q - r - 1 : ℕ) : ℚ) * B n r) =
      (((q - 2 : ℕ) : ℚ) / (n : ℚ) + 1) * H n (q - 2) := by
  have hrange : q - 1 = (q - 2) + 1 := by omega
  rw [hrange]
  have hsplit : (∑ r ∈ Finset.range ((q - 2) + 1), ((q - r - 1 : ℕ) : ℚ) * B n r) =
      (∑ r ∈ Finset.range ((q - 2) + 1), ((q - 2 - r : ℕ) : ℚ) * B n r) +
        (∑ r ∈ Finset.range ((q - 2) + 1), B n r) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    have hcast : ((q - r - 1 : ℕ) : ℚ) = ((q - 2 - r : ℕ) : ℚ) + 1 := by
      have hnat : q - r - 1 = (q - 2 - r) + 1 := by omega
      rw [hnat]
      push_cast
      ring
    rw [hcast]
    ring
  rw [hsplit, sum_range_weighted hn (q - 2)]
  unfold H
  ring

/-- The end value `F_2`. -/
lemma F_two_eq {n q : ℕ} (hn : 2 ≤ n) (hq : 4 ≤ q) :
    F n q 2 = 2 * H n (q - 2) / (n : ℚ) +
      ((q - 2 : ℕ) : ℚ) * (n : ℚ) - (q : ℚ) + 1 := by
  unfold F
  have hempty : Finset.Icc 3 (2 - 1 : ℕ) = (∅ : Finset ℕ) := by
    ext r; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [hempty]
  simp only [Finset.sum_empty, mul_zero, sub_zero]
  have hS := H_sub_first_two (n := n) (q := q) hn hq
  have hW := weighted_range_eq (n := n) (q := q) hn hq
  -- express the weighted `Icc 2 (q-2)` sum from the range sum
  have hwIcc : (∑ r ∈ Finset.Icc 2 (q - 2), ((q - r - 1 : ℕ) : ℚ) * B n r) =
      (∑ r ∈ Finset.range (q - 1), ((q - r - 1 : ℕ) : ℚ) * B n r) -
        (B n 0 * ((q - 1 : ℕ) : ℚ) + B n 1 * ((q - 2 : ℕ) : ℚ)) := by
    have hset : Finset.range (q - 1) =
        ({0, 1} : Finset ℕ) ∪ Finset.Icc 2 (q - 2) := by
      ext r
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, Finset.mem_Icc]
      omega
    have hdisj : Disjoint ({0, 1} : Finset ℕ) (Finset.Icc 2 (q - 2)) := by
      rw [Finset.disjoint_left]
      intro r hr hr2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      simp only [Finset.mem_Icc] at hr2
      omega
    rw [hset, Finset.sum_union hdisj]
    have h01 : (∑ r ∈ ({0, 1} : Finset ℕ), ((q - r - 1 : ℕ) : ℚ) * B n r) =
        B n 0 * ((q - 1 : ℕ) : ℚ) + B n 1 * ((q - 2 : ℕ) : ℚ) := by
      have hqsub : q - 1 - 1 = q - 2 := by omega
      simp [Finset.sum_insert, hqsub, mul_comm]
    rw [h01]
    ring
  have hB0 := B_zero (n := n) hn
  have hB1 := B_one (n := n) hn
  have hq1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]; norm_num
  have hq2 : ((q - 2 : ℕ) : ℚ) = (q : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ q)]; norm_num
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  rw [hwIcc, hW, ← hS, hB0, hB1, hq1, hq2]
  field_simp [hn0]
  ring


/-- The last value `F_{q-1} = B_0 + B_1 + B_2`. -/
lemma F_last_eq {n q : ℕ} (hn : 2 ≤ n) (hq : 4 ≤ q) :
    F n q (q - 1) = B n 0 + B n 1 + B n 2 := by
  unfold F
  have hempty : Finset.Icc (q - 1) (q - 2) = (∅ : Finset ℕ) := by
    ext r; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
  rw [hempty]
  simp only [Finset.sum_empty, mul_zero, sub_zero]
  have hq1 : ((q - (q - 1) : ℕ) : ℚ) = 1 := by
    have : q - (q - 1) = 1 := by omega
    rw [this]; norm_num
  rw [hq1, one_mul]
  have hset : Finset.range ((q - 2) + 1) =
      ({0, 1, 2} : Finset ℕ) ∪ Finset.Icc 3 (q - 2) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_Icc]
    omega
  have hdisj : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Icc 3 (q - 2)) := by
    rw [Finset.disjoint_left]
    intro r hr hr3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    simp only [Finset.mem_Icc] at hr3
    omega
  unfold H
  rw [show (q - 2) + 1 = q - 1 by omega] at *
  rw [hset, Finset.sum_union hdisj]
  have h012 : (∑ r ∈ ({0, 1, 2} : Finset ℕ), B n r) =
      B n 0 + B n 1 + B n 2 := by
    simp [Finset.sum_insert]
    ring
  have hqsub : q - 1 - 1 = q - 2 := by omega
  rw [hqsub, h012]
  ring

/-- The key ratio estimate `β B_{s+1} ≥ (1+β) B_s` for `3 ≤ s ≤ q-3`. -/
lemma ratio_ineq {n q s : ℕ} (hnq : q ≤ n) (hq : 4 ≤ q)
    (hs3 : 3 ≤ s) (hsq : s ≤ q - 3) :
    ((q : ℚ) / (n : ℚ)) * B n (s + 1) ≥
      (1 + (q : ℚ) / (n : ℚ)) * B n s := by
  have hn2 : 2 ≤ n := by omega
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hs0 : ((s : ℚ) + 1) ≠ 0 := by positivity
  have hBpos := B_pos (n := n) (r := s) hn2
  have hsucc := B_succ_mul (n := n) hn2 s
  have hsuccQ : B n (s + 1) * ((s : ℚ) + 1) =
      B n s * ((n : ℚ) + (s : ℚ) - 1) := by
    have h1 : ((n + s - 1 : ℕ) : ℚ) = (n : ℚ) + (s : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n + s)]
      push_cast
      ring
    rw [← h1]
    simpa [Nat.cast_add, Nat.cast_one] using hsucc
  have hnat : 2 * q ≤ n * (q - s - 1) := by
    have h1 : 2 ≤ q - s - 1 := by omega
    calc 2 * q ≤ 2 * n := by omega
      _ ≤ n * (q - s - 1) := by
        rw [mul_comm]
        exact Nat.mul_le_mul_left n (by omega)
  have hqQ : (q : ℚ) ≤ (n : ℚ) := by exact_mod_cast hnq
  have hbr : 0 ≤ (n : ℚ) * ((q : ℚ) - (s : ℚ) - 1) - 2 * (q : ℚ) := by
    have hsQ : (s : ℚ) ≤ (q : ℚ) - 3 := by
      have : s ≤ q - 3 := hsq
      have hcs : (s : ℚ) ≤ ((q - 3 : ℕ) : ℚ) := by exact_mod_cast this
      have hq3 : ((q - 3 : ℕ) : ℚ) = (q : ℚ) - 3 := by
        rw [Nat.cast_sub (by omega : 3 ≤ q)]; norm_num
      linarith
    -- from the natural inequality
    have hcast : (2 : ℚ) * (q : ℚ) ≤ (n : ℚ) * ((q - s - 1 : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hqsub : ((q - s - 1 : ℕ) : ℚ) = (q : ℚ) - (s : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q - s)]
      rw [Nat.cast_sub (by omega : s ≤ q)]
      push_cast
      ring
    rw [hqsub] at hcast
    linarith
  -- multiply the desired inequality by positive `n * (s+1)`
  have hmain : (n : ℚ) * ((s : ℚ) + 1) *
      (((q : ℚ) / (n : ℚ)) * B n (s + 1) -
        (1 + (q : ℚ) / (n : ℚ)) * B n s) =
      B n s * ((n : ℚ) * ((q : ℚ) - (s : ℚ) - 1) - 2 * (q : ℚ)) := by
    have hqcoef : B n (s + 1) * ((s : ℚ) + 1) = B n s * ((n : ℚ) + (s : ℚ) - 1) := hsuccQ
    field_simp [hn0, hs0]
    -- now polynomial identity, linear in hqcoef
    nlinarith [hqcoef]
  have hprod : 0 ≤ (n : ℚ) * ((s : ℚ) + 1) *
      (((q : ℚ) / (n : ℚ)) * B n (s + 1) -
        (1 + (q : ℚ) / (n : ℚ)) * B n s) := by
    rw [hmain]
    exact mul_nonneg hBpos.le hbr
  have hposfac : 0 < (n : ℚ) * ((s : ℚ) + 1) := by positivity
  nlinarith [hprod, hposfac]

/-- `d_2 ≥ 0`, i.e. `F_2 ≤ F_3`, for `n ≥ q ≥ 4`. -/
lemma F_two_le_three {n q : ℕ} (hnq : q ≤ n) (hq : 4 ≤ q) :
    F n q 2 ≤ F n q 3 := by
  have hn2 : 2 ≤ n := by omega
  have h := F_three_sub_two (n := n) (q := q) hn2 hq
  have hn0 : (n : ℚ) ≠ 0 := by positivity
  have hqQ : (q : ℚ) ≤ (n : ℚ) := by exact_mod_cast hnq
  have hBpos := B_pos (n := n) (r := 2) hn2
  have hcoef : 0 ≤ ((q : ℚ) - 3) - (q : ℚ) / (n : ℚ) := by
    have hdiv : (q : ℚ) / (n : ℚ) ≤ 1 := by
      rw [div_le_one (by positivity : (0:ℚ) < (n:ℚ))]
      exact hqQ
    have hq4 : (4 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    linarith
  have hnonneg : 0 ≤ F n q 3 - F n q 2 := by
    rw [h]
    exact mul_nonneg hcoef hBpos.le
  linarith

/-- `d_3 ≤ 0`, i.e. `F_4 ≤ F_3`, when `q ≥ 5`. -/
lemma F_four_le_three {n q : ℕ} (hn : 2 ≤ n) (hq : 5 ≤ q) :
    F n q 4 ≤ F n q 3 := by
  have h := F_succ_sub (n := n) (q := q) (s := 3) hn (by omega) (by omega)
  have hsum : (∑ r ∈ Finset.Icc 3 (3 - 1), B n r) = 0 := by
    have : Finset.Icc 3 (3 - 1 : ℕ) = (∅ : Finset ℕ) := by
      ext r; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [this]; simp
  rw [hsum, zero_sub] at h
  have hqpos : (0 : ℚ) < (q : ℚ) := by positivity
  have hnpos : (0 : ℚ) < (n : ℚ) := by positivity
  have hBpos := B_pos (n := n) (r := 3) hn
  have hnonpos : F n q 4 - F n q 3 ≤ 0 := by
    rw [h]
    have : 0 ≤ ((q : ℚ) / (n : ℚ)) * B n 3 := mul_nonneg (by positivity) hBpos.le
    linarith
  linarith


/-- Telescoping identity for differences on a finite interval. -/
lemma sub_eq_sum_diff (f : ℕ → ℚ) {a b : ℕ} (hab : a ≤ b) (hb1 : 1 ≤ b) :
    f b - f a = ∑ t ∈ Finset.Icc a (b - 1), (f (t + 1) - f t) := by
  have h := Finset.sum_range_sub (fun i => f (a + i)) (b - a)
  have hb : a + (b - a) = b := by omega
  rw [hb, add_zero] at h
  rw [← h]
  rw [show Finset.Icc a (b - 1) = (Finset.range (b - a)).image (fun i => a + i) by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨ht1, ht2⟩
      exact ⟨t - a, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro i hi
    ring
  · intro i hi j hj hij
    exact Nat.add_left_cancel hij

/-- Antitonicity of differences propagates along an interval. -/
lemma diff_antitone_apply {d : ℕ → ℚ} {t u : ℕ} (htu : t ≤ u)
    (h : ∀ v, t ≤ v → v < u → d (v + 1) ≤ d v) : d u ≤ d t := by
  induction u, htu using Nat.le_induction with
  | base => exact le_rfl
  | succ u htu ih =>
      have h1 : d (u + 1) ≤ d u := h u (by omega) (by omega)
      have h2 : d u ≤ d t := ih (fun v hv hvu => h v hv (by omega))
      exact h1.trans h2

/-- A sequence with nonincreasing differences attains its minimum at an
endpoint of the interval. -/
lemma concave_min_endpoints (f : ℕ → ℚ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hmono : ∀ t, a ≤ t → t + 1 < b →
      f (t + 2) - f (t + 1) ≤ f (t + 1) - f t) :
    ∀ s, a ≤ s → s ≤ b → min (f a) (f b) ≤ f s := by
  intro s has hsb
  by_cases hneg : ∃ t, a ≤ t ∧ t < s ∧ f (t + 1) - f t < 0
  · obtain ⟨t, hat, hts, hdt⟩ := hneg
    have hmin : min (f a) (f b) ≤ f b := min_le_right _ _
    have hbt : f b ≤ f s := by
      -- all differences from s onward are ≤ 0
      have hdiff_nonpos : ∀ u, s ≤ u → u < b → f (u + 1) - f u ≤ 0 := by
        intro u hsu hub
        have hle : f (u + 1) - f u ≤ f (t + 1) - f t := by
          let d : ℕ → ℚ := fun v => f (v + 1) - f v
          have hdt' := diff_antitone_apply (d := d) (t := t) (u := u) (by omega)
            (fun v htv hvu => ?_)
          · exact hdt'
          · -- v+1 ≤ u < b
            have hv2 : v + 1 < b := by omega
            have := hmono v (by omega) hv2
            unfold d
            exact this
        linarith
      have hsum_nonpos : (∑ u ∈ Finset.Icc s (b - 1), (f (u + 1) - f u)) ≤ 0 := by
        apply Finset.sum_nonpos
        intro u hu
        rw [Finset.mem_Icc] at hu
        exact hdiff_nonpos u hu.1 (by omega)
      have htel := sub_eq_sum_diff f (a := s) (b := b) (by omega) (by omega)
      linarith
    exact le_trans hmin hbt
  · push_neg at hneg
    have hfa : f a ≤ f s := by
      have hnn : ∀ u ∈ Finset.Icc a (s - 1), 0 ≤ f (u + 1) - f u := by
        intro u hu
        rw [Finset.mem_Icc] at hu
        have h := hneg u hu.1 (by omega)
        linarith
      have hsum_nonneg : 0 ≤ ∑ u ∈ Finset.Icc a (s - 1), (f (u + 1) - f u) :=
        Finset.sum_nonneg hnn
      have htel := sub_eq_sum_diff f (a := a) (b := s) has (by omega)
      linarith
    exact le_trans (min_le_left _ _) hfa

/-- `d_s ≥ d_{s+1}` for `3 ≤ s ≤ q-3`. -/
lemma F_diff_anti {n q s : ℕ} (hnq : q ≤ n) (hq : 4 ≤ q)
    (hs3 : 3 ≤ s) (hsq : s ≤ q - 3) :
    F n q (s + 2) - F n q (s + 1) ≤ F n q (s + 1) - F n q s := by
  have hn2 : 2 ≤ n := by omega
  have h1 := F_succ_sub (n := n) (q := q) (s := s + 1) hn2 (by omega) (by omega)
  have h0 := F_succ_sub (n := n) (q := q) (s := s) hn2 hs3 (by omega)
  rw [h1, h0]
  have hs1 : (s + 1) - 1 = s := by omega
  rw [hs1]
  have hsplit : (∑ r ∈ Finset.Icc 3 s, B n r) =
      (∑ r ∈ Finset.Icc 3 (s - 1), B n r) + B n s := by
    have := Finset.sum_Icc_succ_top (a := 3) (b := s - 1)
      (by omega : 3 ≤ (s - 1) + 1) (fun r => B n r)
    have hs : s - 1 + 1 = s := by omega
    rwa [hs] at this
  rw [hsplit]
  have hineq := ratio_ineq (n := n) (q := q) (s := s) hnq hq hs3 hsq
  linarith


lemma H_pos {n l : ℕ} (hn : 2 ≤ n) : 0 < H n l := by
  unfold H
  have hmem : 0 ∈ Finset.range (l + 1) := by simp
  have hnonneg : ∀ r ∈ Finset.range (l + 1), 0 ≤ B n r :=
    fun r _ => (B_pos hn).le
  have hle := Finset.single_le_sum (f := fun r => B n r) hnonneg hmem
  have hB0 : B n 0 = 1 := B_zero hn
  linarith

/-- Endpoint positivity: `F_2 > 0`. -/
lemma F_two_pos {n q : ℕ} (hnq : q ≤ n) (hq : 4 ≤ q) : 0 < F n q 2 := by
  have hn2 : 2 ≤ n := by omega
  rw [F_two_eq hn2 hq]
  have hH := H_pos (n := n) (l := q - 2) hn2
  have hn0 : (0 : ℚ) < (n : ℚ) := by positivity
  have hqQ : (q : ℚ) ≤ (n : ℚ) := by exact_mod_cast hnq
  have hq4 : (4 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  have hlin : 0 < ((q - 2 : ℕ) : ℚ) * (n : ℚ) - (q : ℚ) + 1 := by
    have hq2 : ((q - 2 : ℕ) : ℚ) = (q : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ q)]; norm_num
    rw [hq2]
    nlinarith
  have hfirst : 0 < 2 * H n (q - 2) / (n : ℚ) := by positivity
  linarith

/-- Endpoint positivity: `F_{q-1} > 0`. -/
lemma F_last_pos {n q : ℕ} (hn : 2 ≤ n) (hq : 4 ≤ q) : 0 < F n q (q - 1) := by
  rw [F_last_eq hn hq]
  have h0 := B_pos (n := n) (r := 0) hn
  have h1 := B_pos (n := n) (r := 1) hn
  have h2 := B_pos (n := n) (r := 2) hn
  linarith

/-- Nonnegativity of the cutoff values `F_s`, for all `2 ≤ s ≤ q-1`. -/
lemma F_nonneg {n q s : ℕ} (hnq : q ≤ n) (hq : 4 ≤ q)
    (hs2 : 2 ≤ s) (hsq : s ≤ q - 1) : 0 ≤ F n q s := by
  have hn2 : 2 ≤ n := by omega
  refine le_trans ?_ (concave_min_endpoints (fun t => F n q t) (by norm_num)
    (by omega) ?_ s hs2 hsq)
  · -- minimum of endpoints is nonnegative
    exact le_min (F_two_pos hnq hq).le (F_last_pos hn2 hq).le
  · intro t ht2 htq
    by_cases ht : t = 2
    · subst t
      have hq5 : 5 ≤ q := by omega
      have hd2 := F_two_le_three (n := n) (q := q) hnq hq
      have hd3 := F_four_le_three (n := n) (q := q) hn2 hq5
      linarith
    · have ht3 : 3 ≤ t := by omega
      have htq3 : t ≤ q - 3 := by omega
      exact F_diff_anti (n := n) (q := q) (s := t) hnq hq ht3 htq3

#print axioms F_nonneg


/-- The gap contribution `δ_r` of an activation value. -/
noncomputable def delta (n q r ax : ℕ) : ℚ :=
  if ax = 1 then (n : ℚ) * B n r
  else if ax = 2 then 0
  else if ax = q + 1 then
    ((q : ℚ) - (n : ℚ) * ((q - r - 1 : ℕ) : ℚ)) * B n r
  else -((n : ℚ) * ((ax - 2 : ℕ) : ℚ)) * B n r

/-- Total Boolean activation gap (relative to the shifted canonical table). -/
noncomputable def gap (n q : ℕ) (a : ℕ → ℕ) : ℚ :=
  (∑ r ∈ Finset.Icc 2 (q - 1), delta n q r (a r)) +
    (if a q = 1 then -(q : ℚ) * B n q else 0)

/-- The combinatorial hypotheses on an activation sequence; `q+1` encodes
`∞` (no activation). -/
structure IsActivation (q : ℕ) (a : ℕ → ℕ) : Prop where
  h1 : a 1 = 1
  hmono : ∀ r, 1 ≤ r → r < q → a r ≤ a (r + 1)
  hbound : ∀ r, 2 ≤ r → r ≤ q →
    a r ≤ q + 1 ∧ (a r = q + 1 ∨ a r ≤ min r (q - r + 1))

lemma activation_ge_one {q : ℕ} {a : ℕ → ℕ} (ha : IsActivation q a)
    {r : ℕ} (hr1 : 1 ≤ r) (hrq : r ≤ q) : 1 ≤ a r := by
  revert r
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
      intro hr1 hrq
      rcases r with _ | _ | m
      · omega
      · rw [ha.h1]
      · have hprev : 1 ≤ a (m + 1) := ih (m + 1) (by omega) (by omega) (by omega)
        have hle := ha.hmono (m + 1) (by omega) (by omega)
        omega

lemma activation_le_q_add_one {q : ℕ} {a : ℕ → ℕ} (ha : IsActivation q a)
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) : a r ≤ q + 1 :=
  (ha.hbound r hr2 hrq).1

/-- In case `a_{q-1} = ∞` the first dropped index exists. -/
lemma exists_first_dropped {q : ℕ} {a : ℕ → ℕ} (ha : IsActivation q a)
    (hq : 3 ≤ q) (hdrop : a (q - 1) = q + 1) :
    ∃ s, 2 ≤ s ∧ s ≤ q - 1 ∧ a s = q + 1 ∧
      ∀ r, 2 ≤ r → r < s → a r ≠ q + 1 := by
  let T := (Finset.Icc 2 (q - 1)).filter (fun r => a r = q + 1)
  have hT : T.Nonempty := by
    refine ⟨q - 1, ?_⟩
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, le_rfl⟩, hdrop⟩
  have hs_mem := Finset.min'_mem T hT
  have hs_le : T.min' hT ≤ q - 1 := by
    rw [Finset.mem_filter, Finset.mem_Icc] at hs_mem
    exact hs_mem.1.2
  have hs_ge : 2 ≤ T.min' hT := by
    rw [Finset.mem_filter, Finset.mem_Icc] at hs_mem
    exact hs_mem.1.1
  have hs_drop : a (T.min' hT) = q + 1 := by
    rw [Finset.mem_filter] at hs_mem
    exact hs_mem.2
  refine ⟨T.min' hT, hs_ge, hs_le, hs_drop, ?_⟩
  intro r hr2 hrs heq
  have hmem : r ∈ T := by
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hr2, by omega⟩, heq⟩
  have hle := Finset.min'_le T r hmem
  omega

/-- δ is nonnegative at a 1/2 activation (in particular for `r=2`). -/
lemma delta_nonneg_of_le_two {n q r ax : ℕ} (hnq : q ≤ n) (hn2 : 2 ≤ n)
    (hax1 : 1 ≤ ax) (hax2 : ax ≤ 2) : 0 ≤ delta n q r ax := by
  unfold delta
  have hq0 : (0 : ℚ) ≤ (q : ℚ) := by positivity
  have hB := (B_pos (n := n) (r := r) hn2).le
  by_cases h1 : ax = 1
  · rw [if_pos h1]
    positivity
  · rw [if_neg h1]
    have h2 : ax = 2 := by omega
    rw [if_pos h2]

/-- Lower bound on δ in the delayed-active regime. -/
lemma delta_delayed_lower {n q s r ax : ℕ} (hnq : q ≤ n) (hn2 : 2 ≤ n)
    (hr3 : 3 ≤ r) (hax1 : 1 ≤ ax) (haxne : ax ≠ q + 1)
    (haxle : ax ≤ q - s + 2) :
    -((n : ℚ) * ((q - s : ℕ) : ℚ)) * B n r ≤ delta n q r ax := by
  unfold delta
  have hB := (B_pos (n := n) (r := r) hn2).le
  have hnQ : (0 : ℚ) ≤ (n : ℚ) := by positivity
  by_cases h1 : ax = 1
  · rw [if_pos h1]
    have hqs : (0 : ℚ) ≤ ((q - s : ℕ) : ℚ) := by positivity
    have hterm : 0 ≤ (n : ℚ) * B n r := mul_nonneg hnQ hB
    have hR : 0 ≤ ((n : ℚ) * ((q - s : ℕ) : ℚ)) * B n r :=
      mul_nonneg (mul_nonneg hnQ hqs) hB
    linarith
  · rw [if_neg h1]
    by_cases h2 : ax = 2
    · rw [if_pos h2]
      have hqs : (0 : ℚ) ≤ ((q - s : ℕ) : ℚ) := by positivity
      have hR : 0 ≤ ((n : ℚ) * ((q - s : ℕ) : ℚ)) * B n r :=
        mul_nonneg (mul_nonneg hnQ hqs) hB
      linarith
    · rw [if_neg h2]
      rw [if_neg haxne]
      have hax3 : 3 ≤ ax := by omega
      have hcoef : ((ax - 2 : ℕ) : ℚ) ≤ ((q - s : ℕ) : ℚ) := by
        exact_mod_cast (by omega : ax - 2 ≤ q - s)
      have hax2nonneg : (0 : ℚ) ≤ ((ax - 2 : ℕ) : ℚ) := by positivity
      have hle : ((n : ℚ) * ((ax - 2 : ℕ) : ℚ)) * B n r ≤
          ((n : ℚ) * ((q - s : ℕ) : ℚ)) * B n r := by
        apply mul_le_mul_of_nonneg_right _ hB
        exact mul_le_mul_of_nonneg_left hcoef hnQ
      linarith

/-- δ on a dropped degree (`a_r = ∞`). -/
lemma delta_drop {n q r : ℕ} (hq : 2 ≤ q) :
    delta n q r (q + 1) =
      ((q : ℚ) - (n : ℚ) * ((q - r - 1 : ℕ) : ℚ)) * B n r := by
  unfold delta
  rw [if_neg (by omega : ¬ q + 1 = 1), if_neg (by omega : ¬ q + 1 = 2), if_pos rfl]


lemma choose_two_lower {n : ℕ} (hn : 1 ≤ n) :
    2 * n + 1 ≤ (n + 2).choose 2 := by
  rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega]
  rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 2)]
  nlinarith

lemma choose_three_lower {n : ℕ} (hn : 1 ≤ n) :
    n ^ 2 ≤ (n + 2).choose 3 := by
  induction n with
  | zero => omega
  | succ n ih =>
      by_cases hn0 : n = 0
      · subst n
        norm_num
      · have hn1 : 1 ≤ n := by omega
        have hih := ih hn1
        have hpascal := Nat.choose_succ_succ (n + 2) 2
        have h2 := choose_two_lower hn1
        have hpow : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
        rw [hpow]
        -- hpascal: (n+3).choose 3 = (n+2).choose 2 + (n+2).choose 3
        have hN : n + 1 + 2 = n + 3 := by omega
        have hpascal' : (n + 3).choose 3 =
            (n + 2).choose 2 + (n + 2).choose 3 := by
          simpa using hpascal
        rw [hN, hpascal']
        omega

lemma H_ge_sq {n q : ℕ} (hnq : q ≤ n) (hq : 4 ≤ q) :
    (n : ℚ) ^ 2 ≤ H n (q - 1) := by
  have hn2 : 2 ≤ n := by omega
  have hsub : Finset.range 4 ⊆ Finset.range q := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  have hsum_le : H n 3 ≤ H n (q - 1) := by
    unfold H
    rw [show 3 + 1 = 4 by norm_num, show (q - 1) + 1 = q by omega]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun r _ _ => (B_pos (n := n) (r := r) hn2).le)
  have hH3 : H n 3 = ((n + 2).choose 3 : ℚ) := by
    rw [H_eq hn2 3]
    have h : n + 3 - 1 = n + 2 := by omega
    rw [h]
  have hlow : ((n : ℚ) ^ 2) ≤ ((n + 2).choose 3 : ℚ) := by
    have := choose_three_lower (n := n) (by omega : 1 ≤ n)
    exact_mod_cast this
  linarith

/-- The all-ones activation gap is nonnegative. -/
lemma gap_all_ones {n q : ℕ} (hnq : q ≤ n) (hq : 4 ≤ q) :
    0 ≤ (n : ℚ) * (∑ r ∈ Finset.Icc 2 (q - 1), B n r) - (q : ℚ) * B n q := by
  have hn2 : 2 ≤ n := by omega
  have hS := H_sub_first_two (n := n) (q := q + 1) hn2 (by omega)
  have hsum : (∑ r ∈ Finset.Icc 2 (q - 1), B n r) =
      H n (q - 1) - (B n 0 + B n 1) := by
    have hq : q + 1 - 2 = q - 1 := by omega
    rw [hq] at hS
    exact hS.symm
  have hB01 := B_zero_add_one (n := n) hn2
  have hHdef : H n (q - 1) = H n (q - 2) + B n (q - 1) := by
    have h1 : (q - 2) + 1 = q - 1 := by omega
    calc H n (q - 1) = ∑ r ∈ Finset.range ((q - 1) + 1), B n r := rfl
      _ = (∑ r ∈ Finset.range (q - 1), B n r) + B n (q - 1) :=
            Finset.sum_range_succ _ _
      _ = H n (q - 2) + B n (q - 1) := by
            unfold H
            rw [← h1]
  -- `q B_q = (n-1) H_{q-1}`
  have hqB : (q : ℚ) * B n q = ((n : ℚ) - 1) * H n (q - 1) := by
    have h := succ_mul_B (n := n) hn2 (N := q - 1)
    have hq1 : q - 1 + 1 = q := by omega
    rw [hq1] at h
    have hn1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
    rw [← hn1, h]
  rw [hsum, hB01, hqB]
  have hnQ : (n : ℚ) = (n : ℚ) := rfl
  have hHs := H_ge_sq hnq hq
  nlinarith


lemma activation_mono_le {q : ℕ} {a : ℕ → ℕ} (ha : IsActivation q a) :
    ∀ {r t : ℕ}, 1 ≤ r → r ≤ t → t ≤ q → a r ≤ a t := by
  intro r t hr1 hrt
  induction t, hrt using Nat.le_induction with
  | base => intro _; exact le_rfl
  | succ t hrt ih =>
      intro htq
      have hle := ha.hmono t (by omega) (by omega)
      have ih' := ih (by omega)
      exact le_trans ih' hle

/-- The key inequality `q B_{q-1} ≥ n H_{q-2}` for `n ≥ q`. -/
lemma q_mul_B_pred_ge {n q : ℕ} (hnq : q ≤ n) (hq : 4 ≤ q) :
    (n : ℚ) * H n (q - 2) ≤ (q : ℚ) * B n (q - 1) := by
  have hn2 : 2 ≤ n := by omega
  have h := succ_mul_B (n := n) (N := q - 2) hn2
  have hqsub : q - 2 + 1 = q - 1 := by omega
  rw [hqsub] at h
  have hq1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]
    norm_num
  have hn1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  rw [hq1, hn1] at h
  have hq1pos : (0 : ℚ) < (q : ℚ) - 1 := by
    have : (4 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
    linarith
  have hnqQ : (q : ℚ) ≤ (n : ℚ) := by exact_mod_cast hnq
  have hHnonneg : 0 ≤ H n (q - 2) := (H_pos hn2).le
  -- multiply `n H ≤ q B` by the positive `q-1`
  have hmul : 0 ≤ ((q : ℚ) - 1) * ((q : ℚ) * B n (q - 1) -
      (n : ℚ) * H n (q - 2)) := by
    have : ((q : ℚ) - 1) * ((q : ℚ) * B n (q - 1) -
        (n : ℚ) * H n (q - 2)) = ((n : ℚ) - (q : ℚ)) * H n (q - 2) := by
      linear_combination (q : ℚ) * h
    rw [this]
    exact mul_nonneg (by linarith) hHnonneg
  nlinarith [hmul, hq1pos]


/-- Lower bound on the sum of δ's in the dropped-top case. -/
lemma sum_delta_case2_lower {n q s : ℕ} {a : ℕ → ℕ} (hnq : q ≤ n) (hq : 4 ≤ q)
    (ha : IsActivation q a) (hs2 : 2 ≤ s) (hsq : s ≤ q - 1)
    (hsdrop : a s = q + 1)
    (hsfirst : ∀ r, 2 ≤ r → r < s → a r ≠ q + 1) :
    (n : ℚ) * F n q s ≤ ∑ r ∈ Finset.Icc 2 (q - 1), delta n q r (a r) := by
  have hn2 : 2 ≤ n := by omega
  have hsplit : Finset.Icc 2 (q - 1) =
      Finset.Icc 2 (s - 1) ∪ Finset.Icc s (q - 1) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 2 (s - 1)) (Finset.Icc s (q - 1)) := by
    rw [Finset.disjoint_left]
    intro r h1 h2
    simp only [Finset.mem_Icc] at h1 h2
    omega
  have hI2 : (∑ r ∈ Finset.Icc s (q - 1), delta n q r (a r)) =
      (q : ℚ) * (∑ r ∈ Finset.Icc s (q - 1), B n r) -
        (n : ℚ) * (∑ r ∈ Finset.Icc s (q - 1),
          ((q - r - 1 : ℕ) : ℚ) * B n r) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    have har : a r = q + 1 := by
      have h1 := activation_mono_le ha (r := s) (t := r) (by omega) hr.1 (by omega)
      have h2 : a r ≤ q + 1 := activation_le_q_add_one (q := q) (a := a) ha (r := r) (by omega) (by omega)
      omega
    rw [har, delta_drop (by omega : 2 ≤ q)]
    ring
  have hI1 : -((n : ℚ) * ((q - s : ℕ) : ℚ)) *
        (∑ r ∈ Finset.Icc 3 (s - 1), B n r) ≤
      ∑ r ∈ Finset.Icc 2 (s - 1), delta n q r (a r) := by
    by_cases hs_eq : s = 2
    · subst s
      have hempty1 : Finset.Icc 2 (2 - 1 : ℕ) = (∅ : Finset ℕ) := by
        ext r; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      have hempty2 : Finset.Icc 3 (2 - 1 : ℕ) = (∅ : Finset ℕ) := by
        ext r; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hempty1, hempty2]
      simp
    · have hs3 : 3 ≤ s := by omega
      have hsplit2 : Finset.Icc 2 (s - 1) =
          ({2} : Finset ℕ) ∪ Finset.Icc 3 (s - 1) := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
        omega
      have hdisj2 : Disjoint ({2} : Finset ℕ) (Finset.Icc 3 (s - 1)) := by
        rw [Finset.disjoint_left]
        intro r h1 h2
        simp only [Finset.mem_singleton] at h1
        simp only [Finset.mem_Icc] at h2
        omega
      rw [hsplit2, Finset.sum_union hdisj2, Finset.sum_singleton]
      have hδ2 : 0 ≤ delta n q 2 (a 2) := by
        apply delta_nonneg_of_le_two hnq (by omega)
        · exact activation_ge_one ha (by omega) (by omega)
        · have hb := ha.hbound 2 (by omega) (by omega)
          have hne := hsfirst 2 (by omega) (by omega)
          have hmin : min 2 (q - 2 + 1) = 2 := by omega
          rcases hb.2 with h | h
          · exact absurd h hne
          · have h' : a 2 ≤ min 2 (q - 2 + 1) := h
            rwa [hmin] at h'
      have hI3 : (∑ r ∈ Finset.Icc 3 (s - 1),
            (-((n : ℚ) * ((q - s : ℕ) : ℚ))) * B n r) ≤
          ∑ r ∈ Finset.Icc 3 (s - 1), delta n q r (a r) := by
        apply Finset.sum_le_sum
        intro r hr
        rw [Finset.mem_Icc] at hr
        have hne := hsfirst r (by omega) (by omega)
        have hge1 := activation_ge_one ha (r := r) (by omega) (by omega)
        have hasle : a r ≤ q - s + 2 := by
          have h1 := activation_mono_le ha (r := r) (t := s - 1)
            (by omega) (by omega) (by omega)
          have hb := ha.hbound (s - 1) (by omega) (by omega)
          have hmin : min (s - 1) (q - (s - 1) + 1) =
              min (s - 1) (q - s + 2) := by congr 1; omega
          rcases hb.2 with h | h
          · exact absurd h (hsfirst (s - 1) (by omega) (by omega))
          · rw [hmin] at h
            have := min_le_right (s - 1) (q - s + 2)
            omega
        exact delta_delayed_lower hnq (by omega) (by omega) hge1 hne hasle
      have hconst : (∑ r ∈ Finset.Icc 3 (s - 1),
            (-((n : ℚ) * ((q - s : ℕ) : ℚ))) * B n r) =
          -((n : ℚ) * ((q - s : ℕ) : ℚ)) *
            (∑ r ∈ Finset.Icc 3 (s - 1), B n r) := by
        rw [Finset.mul_sum]
      rw [hconst] at hI3
      linarith
  have hcoefzero : (∑ r ∈ Finset.Icc s (q - 1),
        ((q - r - 1 : ℕ) : ℚ) * B n r) =
      ∑ r ∈ Finset.Icc s (q - 2), ((q - r - 1 : ℕ) : ℚ) * B n r := by
    have h := Finset.sum_Icc_succ_top (a := s) (b := q - 2)
      (by omega : s ≤ (q - 2) + 1) (fun r => ((q - r - 1 : ℕ) : ℚ) * B n r)
    have hqeq : q - 2 + 1 = q - 1 := by omega
    rw [hqeq] at h
    rw [h]
    have hzero : ((q - (q - 1) - 1 : ℕ) : ℚ) * B n (q - 1) = 0 := by
      have : q - (q - 1) - 1 = 0 := by omega
      rw [this]; simp
    rw [hzero, add_zero]
  have hsumsplit : (∑ r ∈ Finset.Icc s (q - 1), B n r) =
      B n (q - 1) + ∑ r ∈ Finset.Icc s (q - 2), B n r := by
    have h := Finset.sum_Icc_succ_top (a := s) (b := q - 2)
      (by omega : s ≤ (q - 2) + 1) (fun r => B n r)
    have hqeq : q - 2 + 1 = q - 1 := by omega
    rw [hqeq] at h
    rw [h]; ring
  have hRHS_eq : (n : ℚ) * F n q s +
      ((q : ℚ) * B n (q - 1) - (n : ℚ) * H n (q - 2)) =
      -((n : ℚ) * ((q - s : ℕ) : ℚ)) *
          (∑ r ∈ Finset.Icc 3 (s - 1), B n r) +
        ((q : ℚ) * (∑ r ∈ Finset.Icc s (q - 1), B n r) -
          (n : ℚ) * (∑ r ∈ Finset.Icc s (q - 1),
            ((q - r - 1 : ℕ) : ℚ) * B n r)) := by
    unfold F
    rw [hcoefzero, hsumsplit]
    have hn0 : (n : ℚ) ≠ 0 := by positivity
    field_simp [hn0]
    ring
  have hpred := q_mul_B_pred_ge hnq hq
  have hL : (n : ℚ) * F n q s ≤
      -((n : ℚ) * ((q - s : ℕ) : ℚ)) *
          (∑ r ∈ Finset.Icc 3 (s - 1), B n r) +
        ((q : ℚ) * (∑ r ∈ Finset.Icc s (q - 1), B n r) -
          (n : ℚ) * (∑ r ∈ Finset.Icc s (q - 1),
            ((q - r - 1 : ℕ) : ℚ) * B n r)) := by
    linarith
  have hI2' : (∑ r ∈ Finset.Icc s (q - 1), delta n q r (a r)) =
      (q : ℚ) * (∑ r ∈ Finset.Icc s (q - 1), B n r) -
        (n : ℚ) * (∑ r ∈ Finset.Icc s (q - 2),
          ((q - r - 1 : ℕ) : ℚ) * B n r) := by
    rw [hI2, hcoefzero]
  rw [hsplit, Finset.sum_union hdisj]
  linarith

/-- **Boolean activation envelope**: every feasible activation sequence has
nonnegative gap relative to the shifted canonical table, for `n ≥ q ≥ 4`. -/
theorem gap_nonneg {n q : ℕ} (hnq : q ≤ n) (hq : 4 ≤ q) {a : ℕ → ℕ}
    (ha : IsActivation q a) : 0 ≤ gap n q a := by
  have hn2 : 2 ≤ n := by omega
  by_cases hdrop : a (q - 1) = q + 1
  · obtain ⟨s, hs2, hsq, hsdrop, hsfirst⟩ :=
      exists_first_dropped ha (by omega) hdrop
    have hsum := sum_delta_case2_lower hnq hq ha hs2 hsq hsdrop hsfirst
    have hF := F_nonneg hnq hq hs2 hsq
    have hnn : (0 : ℚ) ≤ (n : ℚ) := by positivity
    have hnF : 0 ≤ (n : ℚ) * F n q s := mul_nonneg hnn hF
    have hdelta : 0 ≤ ∑ r ∈ Finset.Icc 2 (q - 1), delta n q r (a r) :=
      le_trans hnF hsum
    have haq : a q = q + 1 := by
      have h1 : a (q - 1) ≤ a q := by
        have h := ha.hmono (q - 1) (by omega) (by omega)
        simpa [show q - 1 + 1 = q by omega] using h
      have h2 : a q ≤ q + 1 :=
        activation_le_q_add_one (q := q) (a := a) ha (r := q) (by omega) le_rfl
      omega
    have hgap : gap n q a = ∑ r ∈ Finset.Icc 2 (q - 1), delta n q r (a r) := by
      unfold gap
      rw [if_neg (by omega : a q ≠ 1)]
      ring
    rw [hgap]
    exact hdelta
  · have haq1le : a (q - 1) ≤ 2 := by
      have hb := ha.hbound (q - 1) (by omega) (by omega)
      have hmin : min (q - 1) (q - (q - 1) + 1) = 2 := by omega
      rcases hb.2 with h | h
      · exact absurd h hdrop
      · rwa [hmin] at h
    have ha_le_two : ∀ r, 2 ≤ r → r ≤ q - 1 → a r ≤ 2 := by
      intro r hr2 hrq
      have h1 := activation_mono_le ha (r := r) (t := q - 1)
        (by omega) hrq (by omega)
      omega
    by_cases hqdrop : a q = q + 1
    · have hdelta_nonneg : 0 ≤ ∑ r ∈ Finset.Icc 2 (q - 1), delta n q r (a r) := by
        apply Finset.sum_nonneg
        intro r hr
        rw [Finset.mem_Icc] at hr
        apply delta_nonneg_of_le_two hnq hn2
          (activation_ge_one ha (by omega) (by omega))
        exact ha_le_two r hr.1 hr.2
      have hgap : gap n q a = ∑ r ∈ Finset.Icc 2 (q - 1), delta n q r (a r) := by
        unfold gap
        rw [if_neg (by omega : a q ≠ 1)]
        ring
      rw [hgap]
      exact hdelta_nonneg
    · have haq : a q = 1 := by
        have hb := ha.hbound q (by omega) (le_refl q)
        have hmin : min q (q - q + 1) = 1 := by omega
        rcases hb.2 with h | h
        · exact absurd h hqdrop
        · rw [hmin] at h
          have hge := activation_ge_one (q := q) (a := a) ha (r := q) (by omega) le_rfl
          omega
      have hall : ∀ r, 1 ≤ r → r ≤ q → a r = 1 := by
        intro r hr1 hrq
        have hge := activation_ge_one ha hr1 hrq
        have hle := activation_mono_le ha (r := r) (t := q) hr1 hrq le_rfl
        omega
      have hsum_eq : (∑ r ∈ Finset.Icc 2 (q - 1), delta n q r (a r)) =
          (n : ℚ) * (∑ r ∈ Finset.Icc 2 (q - 1), B n r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_Icc] at hr
        have har := hall r (by omega) (by omega)
        rw [har]
        unfold delta
        rw [if_pos rfl]
      have hgap_eq : gap n q a =
          (n : ℚ) * (∑ r ∈ Finset.Icc 2 (q - 1), B n r) -
            (q : ℚ) * B n q := by
        unfold gap
        rw [hsum_eq, if_pos haq]
        ring
      rw [hgap_eq]
      exact gap_all_ones hnq hq

#print axioms gap_nonneg

end EnvelopeBoolean
