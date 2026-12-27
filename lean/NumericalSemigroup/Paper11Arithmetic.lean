import NumericalSemigroup.Paper8Sharp

/-!
# Paper 11: arithmetic core for `prop:ties` and `lem:q2gap`

This module develops the exact integer arithmetic of the summands `bTerm`.
The finite divisibility box is an explicit decidable proposition and is proved
by kernel reduction; the reduction to that box is a general proof.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.Paper6Corrected

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper11

/-- The binomial coefficient `C_k = C(n+k-1,k)` as a natural number. -/
def tieC (n k : ℕ) : ℕ := Nat.choose (n + k - 1) k

/-- `k` is a minimizing index of the Paper 6 summands on `[1,q]`. -/
def IsBqMinimizer (q n k : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ q ∧ ∀ j, 1 ≤ j → j ≤ q → bTerm q n k ≤ bTerm q n j

/-- There are two distinct minimizing indices of the Paper 6 summands. -/
def HasBqTie (q n : ℕ) : Prop :=
  ∃ k l, IsBqMinimizer q n k ∧ IsBqMinimizer q n l ∧ k ≠ l

/-- The finite divisibility check in the proof of `prop:ties`.
Only the three displayed pairs `(n,k)` survive, with quotient `t = 3,2,1`. -/
def TieFiniteBoxCheck : Prop :=
  ∀ n ∈ Finset.Icc 3 20, ∀ k ∈ Finset.Icc 3 16,
    n ^ 2 < tieC n k → tieC n k ∣ n ^ 2 * (k + 1) →
      (n = 3 ∧ k = 4 ∧ n ^ 2 * (k + 1) / tieC n k = 3) ∨
      (n = 3 ∧ k = 7 ∧ n ^ 2 * (k + 1) / tieC n k = 2) ∨
      (n = 3 ∧ k = 16 ∧ n ^ 2 * (k + 1) / tieC n k = 1)

/-- The finite box is checked by exact kernel computation, without any added assumption. -/
theorem tieFiniteBoxCheck : TieFiniteBoxCheck := by
  -- Expose the bounded universal quantifiers before invoking kernel decision.
  unfold TieFiniteBoxCheck
  decide

/-- Binomial stepping in the parameter `n`:
`n*C(n+k,k) = (n+k)*C(n+k-1,k)`. -/
lemma tieC_n_step_mul (n k : ℕ) (hn : 1 ≤ n) :
    n * tieC (n + 1) k = (n + k) * tieC n k := by
  -- Apply `choose_mul_succ_eq` at upper index `n+k-1`.
  have h := Nat.choose_mul_succ_eq (n + k - 1) k
  -- The successor and complementary lower index simplify by `hn`.
  have hs : n + k - 1 + 1 = n + k := by omega
  have hsub : n + k - k = n := by omega
  rw [hs, hsub] at h
  -- Unfold the two occurrences of `tieC` and commute the products.
  unfold tieC
  have harg : n + 1 + k - 1 = n + k := by omega
  rw [harg]
  simpa [Nat.mul_comm] using h.symm

/-- One-step growth of `C_k(n)/n^2` for `k ≥ 3`. -/
lemma choose_sq_ratio_step (a n k : ℕ) (hn : 1 ≤ n) (hk : 3 ≤ k)
    (h : a * n ^ 2 < tieC n k) :
    a * (n + 1) ^ 2 < tieC (n + 1) k := by
  -- Multiply the induction hypothesis by the positive factor `n+k`.
  have hfac : 0 < n + k := by omega
  have hmul := Nat.mul_lt_mul_of_pos_left h hfac
  -- The binomial recurrence identifies the right side with `n*C_k(n+1)`.
  rw [← tieC_n_step_mul n k hn] at hmul
  -- The polynomial comparison follows from `n*(n+k) ≥ (n+1)^2`.
  have hpoly : n * (n + 1) ^ 2 ≤ n ^ 2 * (n + k) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    nlinarith [Nat.zero_le d, Nat.zero_le (n * d)]
  -- Multiply that comparison by the nonnegative factor `a`.
  have hpoly' := Nat.mul_le_mul_left a hpoly
  -- Cancel the positive common factor `n`.
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  calc
    n * (a * (n + 1) ^ 2) = a * (n * (n + 1) ^ 2) := by ring
    _ ≤ a * (n ^ 2 * (n + k)) := hpoly'
    _ = (n + k) * (a * n ^ 2) := by ring
    _ < n * tieC (n + 1) k := hmul

/-- Propagate a strict lower bound for `C_k(n)/n^2` in `n`. -/
lemma choose_sq_ratio_propagate (a n₀ k : ℕ) (hn₀ : 1 ≤ n₀) (hk : 3 ≤ k)
    (hbase : a * n₀ ^ 2 < tieC n₀ k) :
    ∀ n, n₀ ≤ n → a * n ^ 2 < tieC n k := by
  -- Induct from the base parameter `n₀`.
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact hbase
  | succ n hn ih =>
      exact choose_sq_ratio_step a n k (by omega) hk ih

/-- Cross-multiplied monotonicity of `C_k/(k+1)` for one step in `k`. -/
lemma choose_k_ratio_step (n k : ℕ) (hn : 2 ≤ n) :
    (k + 2) * tieC n k ≤ (k + 1) * tieC n (k + 1) := by
  -- Paper 8's stepping identity gives equality after replacing `k+2` by `n+k`.
  have hstep := Paper8.choose_step_mul (n := n) (k := k) (by omega : 1 ≤ n)
  -- Rewrite the stepping identity using `tieC`.
  have hstep' : (k + 1) * tieC n (k + 1) = (n + k) * tieC n k := by
    unfold tieC
    have harg : n + (k + 1) - 1 = n + k := by omega
    rw [harg]
    exact hstep
  rw [hstep']
  -- The remaining comparison is exactly `2 ≤ n`.
  exact Nat.mul_le_mul_right _ (by omega)

/-- Cross-multiplied monotonicity of `C_k/(k+1)` over an interval in `k`. -/
lemma choose_k_ratio_mono (n l k : ℕ) (hn : 2 ≤ n) (hlk : l ≤ k) :
    (k + 1) * tieC n l ≤ (l + 1) * tieC n k := by
  -- Induct upward from `l` to `k`.
  induction k, hlk using Nat.le_induction with
  | base => simp
  | succ k hlk ih =>
      -- Multiply the induction hypothesis by `k+2`.
      have h1 := Nat.mul_le_mul_left (k + 2) ih
      -- Multiply the one-step inequality by `l+1`.
      have h2 := Nat.mul_le_mul_left (l + 1) (choose_k_ratio_step n k hn)
      -- Cancel the common positive factor `k+1` after normalizing products.
      refine Nat.le_of_mul_le_mul_left (c := k + 1) ?_ (by omega)
      calc
        (k + 1) * ((k + 2) * tieC n l)
            = (k + 2) * ((k + 1) * tieC n l) := by ring
        _ ≤ (k + 2) * ((l + 1) * tieC n k) := h1
        _ = (l + 1) * ((k + 2) * tieC n k) := by ring
        _ ≤ (l + 1) * ((k + 1) * tieC n (k + 1)) := h2
        _ = (k + 1) * ((l + 1) * tieC n (k + 1)) := by ring

/-- If `C_k ≤ (k+1)n²`, then the same inequality holds at every `l ≤ k`. -/
lemma choose_ratio_le_at_lower (n l k : ℕ) (hn : 2 ≤ n) (hlk : l ≤ k)
    (hk : tieC n k ≤ (k + 1) * n ^ 2) :
    tieC n l ≤ (l + 1) * n ^ 2 := by
  -- Combine cross-multiplied monotonicity with the assumption at `k`.
  have hmono := choose_k_ratio_mono n l k hn hlk
  have hmul := Nat.mul_le_mul_left (l + 1) hk
  -- Cancel `k+1 > 0` from the resulting displayed products.
  refine Nat.le_of_mul_le_mul_left (c := k + 1) ?_ (by omega)
  calc
    (k + 1) * tieC n l ≤ (l + 1) * tieC n k := hmono
    _ ≤ (l + 1) * ((k + 1) * n ^ 2) := hmul
    _ = (k + 1) * ((l + 1) * n ^ 2) := by ring

/-- Any admissible tie parameter has `n ≤ 20`. -/
lemma tie_n_le_twenty {n k : ℕ} (hn : 3 ≤ n) (hk : 3 ≤ k)
    (h : tieC n k ≤ (k + 1) * n ^ 2) : n ≤ 20 := by
  -- Descend from `k` to `3` in the ratio `C_k/(k+1)`.
  have h3 : tieC n 3 ≤ 4 * n ^ 2 := by
    simpa using choose_ratio_le_at_lower n 3 k (by omega) hk h
  -- If `n ≥ 21`, the increasing ratio at `k=3` contradicts that inequality.
  by_contra hn20
  have hn21 : 21 ≤ n := by omega
  have hbase : 4 * 21 ^ 2 < tieC 21 3 := by norm_num [tieC, Nat.choose]
  have hlarge := choose_sq_ratio_propagate 4 21 3 (by norm_num) (by norm_num)
    hbase n hn21
  exact (not_lt_of_ge h3) hlarge

/-- If `n ≥ 4`, every admissible tie parameter has `k ≤ 7`. -/
lemma tie_k_le_seven_of_n_ge_four {n k : ℕ} (hn : 4 ≤ n) (hk : 3 ≤ k)
    (h : tieC n k ≤ (k + 1) * n ^ 2) : k ≤ 7 := by
  -- It suffices to rule out `k ≥ 8` using the ratio at index `8`.
  by_contra hk7
  have hk8 : 8 ≤ k := by omega
  have h8 : tieC n 8 ≤ 9 * n ^ 2 := by
    simpa using choose_ratio_le_at_lower n 8 k (by omega) hk8 h
  -- At `n=4`, `C_8=165 > 9*16`; ratio growth propagates this to all `n ≥ 4`.
  have hbase : 9 * 4 ^ 2 < tieC 4 8 := by norm_num [tieC, Nat.choose]
  have hlarge := choose_sq_ratio_propagate 9 4 8 (by norm_num) (by norm_num)
    hbase n (by omega)
  exact (not_lt_of_ge h8) hlarge

/-- The general ratio bound puts every admissible tie in the finite box. -/
lemma tie_finite_bounds {n k : ℕ} (hn : 3 ≤ n) (hk : 3 ≤ k)
    (h : tieC n k ≤ (k + 1) * n ^ 2) : n ≤ 20 ∧ k ≤ 16 := by
  -- The first component is the uniform bound at `k=3`.
  refine ⟨tie_n_le_twenty hn hk h, ?_⟩
  -- For `n ≥ 4`, the stronger bound `k ≤ 7` applies.
  by_cases hn4 : 4 ≤ n
  · have := tie_k_le_seven_of_n_ge_four hn4 hk h
    omega
  -- For `n=3`, `C_k=(k+1)(k+2)/2` and the assumed bound gives `k+2 ≤ 18`.
  · have hn3 : n = 3 := by omega
    subst n
    -- Prove the required bound by exact computation after rewriting `tieC`.
    by_contra hk16
    have hk17 : 17 ≤ k := by omega
    -- Monotonicity at lower index `17` reduces to the single failure at `k=17`.
    have h17 : tieC 3 17 ≤ 18 * 3 ^ 2 := by
      simpa using choose_ratio_le_at_lower 3 17 k (by norm_num) hk17 h
    norm_num [tieC, Nat.choose] at h17


/-! ## Values and the range of minimizing indices -/

/-- The first summand is strictly positive for `q,n ≥ 2`. -/
lemma bTerm_one_pos (q n : ℕ) (hq : 2 ≤ q) (hn : 2 ≤ n) :
    0 < bTerm q n 1 := by
  -- `C(n,1)=n`, so the product has positive factors `q-1` and `n²-n`.
  unfold bTerm
  simp only [Nat.add_sub_cancel, Nat.choose_one_right, Nat.cast_one]
  have hqpos : (0 : ℤ) < ((q - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hnpos : (0 : ℤ) < (n : ℤ) ^ 2 - (n : ℤ) := by
    have hnZ : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    nlinarith [sq_nonneg ((n : ℤ) - 1)]
  exact mul_pos hqpos hnpos

/-- The second summand is strictly positive for `q ≥ 3` and `n ≥ 2`. -/
lemma bTerm_two_pos (q n : ℕ) (hq : 3 ≤ q) (hn : 2 ≤ n) :
    0 < bTerm q n 2 := by
  -- The factorial identity `2*C(n+1,2)=n*(n+1)` gives `C(n+1,2)<n²`.
  have hchoose := Nat.two_mul_choose_two (n + 1)
  have hchooseZ : 2 * (Nat.choose (n + 1) 2 : ℤ) =
      ((n + 1 : ℕ) : ℤ) * (n : ℤ) := by exact_mod_cast hchoose
  have hnZ : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hlt : (Nat.choose (n + 1) 2 : ℤ) < (n : ℤ) ^ 2 := by
    push_cast at hchooseZ
    nlinarith
  unfold bTerm
  have hqpos : (0 : ℤ) < ((q - 2 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < q - 2)
  have harg : n + 2 - 1 = n + 1 := by omega
  rw [harg]
  exact mul_pos hqpos (sub_pos.mpr hlt)

/-- The last summand `k=q` vanishes. -/
lemma bTerm_q_eq_zero (q n : ℕ) : bTerm q n q = 0 := by
  -- The natural factor `q-q` is zero.
  unfold bTerm
  simp

/-- At `n ≥ 3`, the third summand is strictly negative for `q ≥ 4`. -/
lemma bTerm_three_neg (q n : ℕ) (hq : 4 ≤ q) (hn : 3 ≤ n) :
    bTerm q n 3 < 0 := by
  -- Use `C(n+2,3)=n²+C(n,3)` and positivity of `C(n,3)`.
  have hchoose := GeneralProfileBands.choose_add_two_three n
  have hchooseZ : (Nat.choose (n + 2) 3 : ℤ) =
      (n : ℤ) ^ 2 + (Nat.choose n 3 : ℤ) := by exact_mod_cast hchoose
  have hcposNat : 0 < Nat.choose n 3 := Nat.choose_pos (by omega)
  have hcpos : (0 : ℤ) < (Nat.choose n 3 : ℤ) := by exact_mod_cast hcposNat
  have hqpos : (0 : ℤ) < ((q - 3 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < q - 3)
  have hneg : (n : ℤ) ^ 2 - (Nat.choose (n + 2) 3 : ℤ) < 0 := by linarith
  unfold bTerm
  have harg : n + 3 - 1 = n + 2 := by omega
  rw [harg]
  exact mul_neg_of_pos_of_neg hqpos hneg

/-- At `n=2`, the fourth summand is strictly negative for `q ≥ 5`. -/
lemma bTerm_four_neg_n_two (q : ℕ) (hq : 5 ≤ q) : bTerm q 2 4 < 0 := by
  -- This is the exact value `-(q-4)`.
  have harg : 2 + 4 - 1 = 5 := by norm_num
  unfold bTerm
  rw [harg]
  have hqpos : (0 : ℤ) < ((q - 4 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < q - 4)
  norm_num [Nat.choose]
  omega

/-- There is always a strictly negative summand in the range of Paper 11. -/
lemma exists_bTerm_neg (q n : ℕ) (hq : 7 ≤ q) (hn : 2 ≤ n) :
    ∃ j, 1 ≤ j ∧ j ≤ q ∧ bTerm q n j < 0 := by
  -- Use the third summand except in the binary case, where the fourth works.
  by_cases hn3 : 3 ≤ n
  · exact ⟨3, by omega, by omega, bTerm_three_neg q n (by omega) hn3⟩
  · have hn2 : n = 2 := by omega
    subst n
    exact ⟨4, by omega, by omega, bTerm_four_neg_n_two q (by omega)⟩

/-- The summand at `q-2` lies strictly below the summand at `q-1`. -/
lemma bTerm_qsub2_lt_qsub1 (q n : ℕ) (hq : 7 ≤ q) (hn : 2 ≤ n)
    (hnq : n ≤ q - 1) : bTerm q n (q - 2) < bTerm q n (q - 1) := by
  -- Start with Paper 8's exact consecutive-difference identity.
  have hdiff := Paper8.bTerm_sub_succ_mul q n (q - 2) (by omega) (by omega)
  have hidx1 : q - (q - 2) - 1 = 1 := by omega
  rw [hidx1] at hdiff
  have hq1 : q - 2 + 1 = q - 1 := by omega
  rw [hq1] at hdiff
  -- Rewrite its right side using `(q-n)C(n+q-3,q-2)>n²(q-1)`.
  have hineq := Paper8.choose_ineq_q_ge_7 q n hq hn hnq
  have hdiff' : ((q - 1 : ℕ) : ℤ) * (bTerm q n (q - 2) - bTerm q n (q - 1)) =
      ((q - 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 -
        (Nat.choose (n + q - 3) (q - 2) : ℤ) * ((q - n : ℕ) : ℤ) := by
    rw [hdiff]
    have hchoose_idx : n + (q - 2) - 1 = n + q - 3 := by omega
    rw [hchoose_idx]
    have hsub : (q : ℤ) - (n : ℤ) = ((q - n : ℕ) : ℤ) := by
      rw [Nat.cast_sub (by omega : n ≤ q)]
    have hterm : (1 : ℤ) * (n : ℤ) - (q : ℤ) = -((q - n : ℕ) : ℤ) := by
      rw [← hsub]
      ring
    norm_num only [Nat.cast_one]
    rw [hterm]
    ring
  -- The product with positive `q-1` is negative, hence so is the difference.
  have hneg : ((q - 1 : ℕ) : ℤ) * (bTerm q n (q - 2) - bTerm q n (q - 1)) < 0 := by
    rw [hdiff']
    nlinarith
  have hqpos : (0 : ℤ) < ((q - 1 : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < q - 1)
  have hsubneg : bTerm q n (q - 2) - bTerm q n (q - 1) < 0 := by
    by_contra hge
    push_neg at hge
    exact (not_lt_of_ge (mul_nonneg (le_of_lt hqpos) hge)) hneg
  linarith

/-- Every minimizing index lies between `3` and `q-2`. -/
lemma minimizer_range {q n k : ℕ} (hq : 7 ≤ q) (hn : 2 ≤ n) (hnq : n ≤ q - 1)
    (hk : IsBqMinimizer q n k) : 3 ≤ k ∧ k ≤ q - 2 := by
  obtain ⟨hk1, hkq, hmin⟩ := hk
  obtain ⟨j, hj1, hjq, hjneg⟩ := exists_bTerm_neg q n hq hn
  have hkneg : bTerm q n k < 0 := lt_of_le_of_lt (hmin j hj1 hjq) hjneg
  -- The indices `1`, `2`, and `q` are excluded by their nonnegative values.
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with rfl | rfl
    · exact (not_lt_of_ge (le_of_lt (bTerm_one_pos q n (by omega) hn))) hkneg
    · exact (not_lt_of_ge (le_of_lt (bTerm_two_pos q n (by omega) hn))) hkneg
  have hkq1 : k ≤ q - 1 := by
    by_contra hgt
    have hkqeq : k = q := by omega
    subst k
    rw [bTerm_q_eq_zero] at hkneg
    exact (lt_irrefl 0) hkneg
  -- The index `q-1` is excluded by the strict descent from `q-2`.
  have hkq2 : k ≤ q - 2 := by
    by_contra hgt
    have hkqeq : k = q - 1 := by omega
    subst k
    exact (not_lt_of_ge (hmin (q - 2) (by omega) (by omega)))
      (bTerm_qsub2_lt_qsub1 q n hq hn hnq)
  exact ⟨hk3, hkq2⟩

/-- A minimizing summand in the interior has `n² < C_k`. -/
lemma choose_gt_sq_of_minimizer {q n k : ℕ} (hq : 7 ≤ q) (hn : 3 ≤ n)
    (hk : IsBqMinimizer q n k) : n ^ 2 < tieC n k := by
  obtain ⟨hk1, hkq, hmin⟩ := hk
  have hklt : bTerm q n k < 0 :=
    lt_of_le_of_lt (hmin 3 (by omega) (by omega)) (bTerm_three_neg q n (by omega) hn)
  have hkpos : k < q := by
    by_contra hnot
    have hkqeq : k = q := by omega
    subst k
    rw [bTerm_q_eq_zero] at hklt
    exact (lt_irrefl 0) hklt
  -- Since `q-k>0`, negativity of the product forces `n²-C_k<0`.
  unfold bTerm at hklt
  have hqkpos : (0 : ℤ) < ((q - k : ℕ) : ℤ) := by exact_mod_cast (by omega : 0 < q - k)
  have hfac : (n : ℤ) ^ 2 - (Nat.choose (n + k - 1) k : ℤ) < 0 := by
    by_contra hnonneg
    push_neg at hnonneg
    exact (not_lt_of_ge (mul_nonneg (le_of_lt hqkpos) hnonneg)) hklt
  have hZ : (n : ℤ) ^ 2 < (Nat.choose (n + k - 1) k : ℤ) := by linarith
  exact_mod_cast hZ

/-- Exact arithmetic attached to equality of two adjacent summands. -/
lemma adjacent_eq_data {q n k : ℕ} (hn : 1 ≤ n) (hk : k + 1 ≤ q)
    (heq : bTerm q n k = bTerm q n (k + 1)) :
    ∃ t : ℕ, 0 < t ∧ q = (q - k - 1) * n + t ∧
      (k + 1) * n ^ 2 = tieC n k * t := by
  -- Equality makes the left side of the consecutive-difference identity zero.
  have hdiff := Paper8.bTerm_sub_succ_mul q n k hn hk
  have hzero : bTerm q n k - bTerm q n (k + 1) = 0 := sub_eq_zero.mpr heq
  rw [hzero, mul_zero] at hdiff
  -- The coefficient `C_k` is positive.
  have hcposNat : 0 < tieC n k := by
    unfold tieC
    exact Nat.choose_pos (by omega)
  have hcpos : (0 : ℤ) < (tieC n k : ℤ) := by exact_mod_cast hcposNat
  -- If `(q-k-1)n ≥ q`, the identity would be strictly positive, not zero.
  have hAlt : (q - k - 1) * n < q := by
    by_contra hnot
    have hqle : q ≤ (q - k - 1) * n := by omega
    have hnonnegZ : (0 : ℤ) ≤ (((q - k - 1 : ℕ) : ℤ) * (n : ℤ)) - (q : ℤ) := by
      have hcast : ((q : ℕ) : ℤ) ≤ (((q - k - 1) * n : ℕ) : ℤ) := by exact_mod_cast hqle
      push_cast at hcast
      linarith
    have hprod : 0 ≤ (tieC n k : ℤ) *
        ((((q - k - 1 : ℕ) : ℤ) * (n : ℤ)) - (q : ℤ)) :=
      mul_nonneg (le_of_lt hcpos) hnonnegZ
    have hfirst : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 := by positivity
    change (0 : ℤ) = ((k + 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 +
      (tieC n k : ℤ) * ((((q - k - 1 : ℕ) : ℤ) * (n : ℤ)) - (q : ℤ)) at hdiff
    linarith
  -- Take the positive residual `t=q-(q-k-1)n`.
  refine ⟨q - (q - k - 1) * n, by omega, by omega, ?_⟩
  have htcast : ((q - (q - k - 1) * n : ℕ) : ℤ) =
      (q : ℤ) - (((q - k - 1 : ℕ) : ℤ) * (n : ℤ)) := by
    rw [Nat.cast_sub (by omega : (q - k - 1) * n ≤ q)]
    push_cast
    ring
  have hprodZ : ((k + 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 =
      (tieC n k : ℤ) * ((q - (q - k - 1) * n : ℕ) : ℤ) := by
    rw [htcast]
    change ((k + 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 =
      (tieC n k : ℤ) * ((q : ℤ) - (((q - k - 1 : ℕ) : ℤ) * (n : ℤ)))
    change (0 : ℤ) = ((k + 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 +
      (tieC n k : ℤ) * ((((q - k - 1 : ℕ) : ℤ) * (n : ℤ)) - (q : ℤ)) at hdiff
    linarith
  exact_mod_cast hprodZ

/-- An adjacent equality in the interior is one of exactly three triples. -/
lemma adjacent_eq_candidates {q n k : ℕ} (hn : 3 ≤ n) (hk3 : 3 ≤ k)
    (hkq : k + 1 ≤ q) (hC : n ^ 2 < tieC n k)
    (heq : bTerm q n k = bTerm q n (k + 1)) :
    (q = 6 ∧ n = 3 ∧ k = 4) ∨ (q = 11 ∧ n = 3 ∧ k = 7) ∨
      (q = 25 ∧ n = 3 ∧ k = 16) := by
  -- Extract the positive residual and the exact divisibility equation.
  obtain ⟨t, htpos, hqrel, hprod⟩ := adjacent_eq_data (q := q) (n := n) (k := k)
    (by omega) hkq heq
  -- Since `t ≥ 1`, the product equation gives the ratio bound for the box.
  have hCratio : tieC n k ≤ (k + 1) * n ^ 2 := by
    calc
      tieC n k ≤ tieC n k * t := by simpa using Nat.mul_le_mul_left (tieC n k) htpos
      _ = (k + 1) * n ^ 2 := hprod.symm
  obtain ⟨hn20, hk16⟩ := tie_finite_bounds hn hk3 hCratio
  -- The finite check applies to the displayed divisibility.
  have hdvd : tieC n k ∣ n ^ 2 * (k + 1) := by
    refine ⟨t, ?_⟩
    rw [Nat.mul_comm (n ^ 2) (k + 1), hprod]
  have hmemN : n ∈ Finset.Icc 3 20 := Finset.mem_Icc.mpr ⟨hn, hn20⟩
  have hmemK : k ∈ Finset.Icc 3 16 := Finset.mem_Icc.mpr ⟨hk3, hk16⟩
  have hbox := tieFiniteBoxCheck n hmemN k hmemK hC hdvd
  -- Identify the quotient with the residual `t`.
  have hcpos : 0 < tieC n k := by
    unfold tieC
    exact Nat.choose_pos (by omega)
  have hquot : n ^ 2 * (k + 1) / tieC n k = t := by
    calc
      n ^ 2 * (k + 1) / tieC n k = (tieC n k * t) / tieC n k := by
        rw [Nat.mul_comm (n ^ 2) (k + 1), hprod]
      _ = t := Nat.mul_div_cancel_left t hcpos
  rw [hquot] at hbox
  -- In each surviving case the residual equation is linear in `q`.
  rcases hbox with h4 | h7 | h16
  · obtain ⟨rfl, rfl, rfl⟩ := h4
    left
    refine ⟨?_, rfl, rfl⟩
    norm_num at hqrel
    omega
  · obtain ⟨rfl, rfl, rfl⟩ := h7
    right; left
    refine ⟨?_, rfl, rfl⟩
    norm_num at hqrel
    omega
  · obtain ⟨rfl, rfl, rfl⟩ := h16
    right; right
    refine ⟨?_, rfl, rfl⟩
    norm_num at hqrel
    omega


/-! ## Consecutive differences and consecutive minimizers -/

/-- Once a consecutive difference is nonpositive, the next difference is negative. -/
lemma bTerm_diff_neg_of_nonpos {q n k : ℕ} (hn : 2 ≤ n) (hk : k + 2 ≤ q)
    (hD : bTerm q n k - bTerm q n (k + 1) ≤ 0) :
    bTerm q n (k + 1) - bTerm q n (k + 2) < 0 := by
  -- Name the two binomial coefficients and the residual `X=q-(q-k-1)n`.
  let C : ℤ := (tieC n k : ℤ)
  let D : ℤ := (tieC n (k + 1) : ℤ)
  let a : ℤ := ((q - k - 1 : ℕ) : ℤ)
  let X : ℤ := (q : ℤ) - a * (n : ℤ)
  -- Rewrite the first exact difference identity with these abbreviations.
  have h1 := Paper8.bTerm_sub_succ_mul q n k (by omega) (by omega)
  have h1' : ((k + 1 : ℕ) : ℤ) * (bTerm q n k - bTerm q n (k + 1)) =
      ((k + 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 + C * (a * (n : ℤ) - (q : ℤ)) := by
    simpa [C, a, tieC] using h1
  have hleft : ((k + 1 : ℕ) : ℤ) * (bTerm q n k - bTerm q n (k + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) hD
  rw [h1'] at hleft
  -- The first nonpositive difference is equivalent to `(k+1)n² ≤ C X`.
  have hsign : C * (a * (n : ℤ) - (q : ℤ)) = -C * X := by
    dsimp [X]
    ring
  rw [hsign] at hleft
  have hupper : ((k + 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 ≤ C * X := by
    linarith
  -- Both `C` and `X` are positive in this situation.
  have hC : 0 < C := by
    dsimp [C]
    have : 0 < tieC n k := by
      unfold tieC
      exact Nat.choose_pos (by omega)
    exact_mod_cast this
  have hX : 0 < X := by
    by_contra hnot
    have hX0 : X ≤ 0 := le_of_not_gt hnot
    have hnonneg : 0 ≤ C * (a * (n : ℤ) - (q : ℤ)) := by
      apply mul_nonneg (le_of_lt hC)
      dsimp [X] at hX0
      linarith
    have hfirst : (0 : ℤ) < ((k + 1 : ℕ) : ℤ) * (n : ℤ) ^ 2 := by positivity
    linarith
  -- The binomial stepping identity in integer form.
  have hstepNat := Paper8.choose_step_mul (n := n) (k := k) (by omega : 1 ≤ n)
  have hstepZ : ((k + 1 : ℕ) : ℤ) * (tieC n (k + 1) : ℤ) =
      ((n + k : ℕ) : ℤ) * (tieC n k : ℤ) := by
    unfold tieC
    have harg : n + (k + 1) - 1 = n + k := by omega
    rw [harg]
    exact_mod_cast hstepNat
  have hstep : ((k + 1 : ℕ) : ℤ) * D =
      ((n : ℤ) + (k : ℤ)) * C := by
    simpa only [D, C, Nat.cast_add, Nat.cast_one] using hstepZ
  -- Algebraically, `(n+k)(X+n) > (k+2)X` for `n ≥ 2` and `X>0`.
  have hnZ : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hpoly : (((k + 2 : ℕ) : ℤ)) * X <
      ((n : ℤ) + (k : ℤ)) * (X + (n : ℤ)) := by
    have hnonneg : 0 ≤ ((n : ℤ) - 2) * X :=
      mul_nonneg (by linarith) (le_of_lt hX)
    have hpos : 0 < (n : ℤ) * ((n : ℤ) + (k : ℤ)) := by positivity
    push_cast
    nlinarith
  -- Multiply the two comparisons and combine them using the step identity.
  have hmul1 := mul_lt_mul_of_pos_left hpoly hC
  have hmul2 := mul_le_mul_of_nonneg_left hupper
    (show (0 : ℤ) ≤ ((k + 2 : ℕ) : ℤ) by positivity)
  have hbig : ((k + 1 : ℕ) : ℤ) *
      (((k + 2 : ℕ) : ℤ) * (n : ℤ) ^ 2) <
      ((k + 1 : ℕ) : ℤ) * (D * (X + (n : ℤ))) := by
    calc
      ((k + 1 : ℕ) : ℤ) * (((k + 2 : ℕ) : ℤ) * (n : ℤ) ^ 2)
          = ((k + 2 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) * (n : ℤ) ^ 2) := by ring
      _ ≤ ((k + 2 : ℕ) : ℤ) * (C * X) := hmul2
      _ = C * (((k + 2 : ℕ) : ℤ) * X) := by ring
      _ < C * (((n : ℤ) + (k : ℤ)) * (X + (n : ℤ))) := hmul1
      _ = (((k + 1 : ℕ) : ℤ) * D) * (X + (n : ℤ)) := by rw [hstep]; ring
      _ = ((k + 1 : ℕ) : ℤ) * (D * (X + (n : ℤ))) := by ring
  have hbracket : ((k + 2 : ℕ) : ℤ) * (n : ℤ) ^ 2 < D * (X + (n : ℤ)) := by
    exact (mul_lt_mul_iff_of_pos_left (show (0 : ℤ) < ((k + 1 : ℕ) : ℤ) by positivity)).mp hbig
  -- Rewrite the next difference identity; its right side is now negative.
  have h2 := Paper8.bTerm_sub_succ_mul q n (k + 1) (by omega) (by omega)
  rw [show k + 1 + 1 = k + 2 by omega] at h2
  have ha' : ((q - (k + 1) - 1 : ℕ) : ℤ) = a - 1 := by
    have hnat : q - (k + 1) - 1 = (q - k - 1) - 1 := by omega
    rw [hnat, Nat.cast_sub (by omega : 1 ≤ q - k - 1)]
    dsimp [a]
  have h2' : ((k + 2 : ℕ) : ℤ) * (bTerm q n (k + 1) - bTerm q n (k + 2)) =
      ((k + 2 : ℕ) : ℤ) * (n : ℤ) ^ 2 - D * (X + (n : ℤ)) := by
    calc
      ((k + 2 : ℕ) : ℤ) * (bTerm q n (k + 1) - bTerm q n (k + 2))
          = ((k + 2 : ℕ) : ℤ) * (n : ℤ) ^ 2 +
              D * (((q - (k + 1) - 1 : ℕ) : ℤ) * (n : ℤ) - (q : ℤ)) := by
                simpa [D, tieC] using h2
      _ = ((k + 2 : ℕ) : ℤ) * (n : ℤ) ^ 2 - D * (X + (n : ℤ)) := by
        rw [ha']
        dsimp [X]
        ring
  have hnext : ((k + 2 : ℕ) : ℤ) * (bTerm q n (k + 1) - bTerm q n (k + 2)) < 0 := by
    rw [h2']
    linarith
  -- Cancel the positive multiplier `k+2`.
  by_contra hnonneg
  have hnonneg' : 0 ≤ bTerm q n (k + 1) - bTerm q n (k + 2) := le_of_not_gt hnonneg
  exact (not_lt_of_ge (mul_nonneg (by positivity) hnonneg')) hnext

/-- Two minimizing indices are either equal or consecutive. -/
lemma minimizers_eq_or_consecutive {q n k l : ℕ} (hn : 2 ≤ n)
    (hk : IsBqMinimizer q n k) (hl : IsBqMinimizer q n l) : k = l ∨ k + 1 = l ∨ l + 1 = k := by
  -- It suffices to rule out a gap `k+2 ≤ l` when `k<l`; symmetry gives the other gap.
  have hforward : ∀ a b : ℕ, IsBqMinimizer q n a → IsBqMinimizer q n b → a < b →
      a + 1 = b := by
    intro a b ha hb hab
    by_contra hgap
    have hab2 : a + 2 ≤ b := by omega
    have hbq : b ≤ q := hb.2.1
    -- From `a` minimal, `D_a ≤ 0`; from `b` minimal, `D_{b-1} ≥ 0`.
    have hDa : bTerm q n a - bTerm q n (a + 1) ≤ 0 := by
      have hle := ha.2.2 (a + 1) (by omega) (by omega)
      linarith
    -- Propagate strict negativity from `a` up to `b-1`.
    have hprop : ∀ d : ℕ, d ≤ b - (a + 1) →
        bTerm q n (a + d) - bTerm q n (a + d + 1) < 0 ∨ d = 0 := by
      intro d
      induction d with
      | zero => intro _; right; rfl
      | succ d ih =>
          intro hd
          left
          have hd' : d ≤ b - (a + 1) := by omega
          rcases ih hd' with hprev | rfl
          · have hstep := bTerm_diff_neg_of_nonpos (q := q) (n := n)
              (k := a + d) hn (by omega) (le_of_lt hprev)
            have hidx1 : a + d + 1 = a + (d + 1) := by omega
            have hidx2 : a + d + 2 = a + (d + 1) + 1 := by omega
            simpa [hidx1, hidx2] using hstep
          · exact bTerm_diff_neg_of_nonpos (q := q) (n := n) (k := a) hn
              (by omega) hDa
    have hlast := hprop (b - (a + 1)) le_rfl
    have hpos : b - (a + 1) ≠ 0 := by omega
    have hneg : bTerm q n (a + (b - (a + 1))) -
        bTerm q n (a + (b - (a + 1)) + 1) < 0 := by
      rcases hlast with h | h
      · exact h
      · exact (hpos h).elim
    have hidx1 : a + (b - (a + 1)) = b - 1 := by omega
    have hidx2 : b - 1 + 1 = b := by omega
    rw [hidx1, hidx2] at hneg
    have hDb : 0 ≤ bTerm q n (b - 1) - bTerm q n b := by
      have hle := hb.2.2 (b - 1) (by omega) (by omega)
      linarith
    linarith
  by_cases hkl : k < l
  · exact Or.inr (Or.inl (hforward k l hk hl hkl))
  by_cases hlk : l < k
  · exact Or.inr (Or.inr (hforward l k hl hk hlk))
  · exact Or.inl (by omega)


/-! ## Exact finite minimizer tables and `prop:ties` -/

/-- At `(q,n)=(11,3)`, the minimizers are exactly `7` and `8`. -/
lemma minimizer_eleven_three_iff (k : ℕ) :
    IsBqMinimizer 11 3 k ↔ k = 7 ∨ k = 8 := by
  constructor
  · intro hk
    obtain ⟨hk1, hkq, hmin⟩ := hk
    have h7 := hmin 7 (by norm_num) (by norm_num)
    interval_cases k <;> norm_num [bTerm, Nat.choose] at h7 <;> norm_num
  · rintro (rfl | rfl) <;>
      refine ⟨by norm_num, by norm_num, ?_⟩ <;>
      intro j hj1 hjq <;> interval_cases j <;> norm_num [bTerm, Nat.choose]

/-- At `(q,n)=(25,3)`, the minimizers are exactly `16` and `17`. -/
lemma minimizer_twentyfive_three_iff (k : ℕ) :
    IsBqMinimizer 25 3 k ↔ k = 16 ∨ k = 17 := by
  constructor
  · intro hk
    obtain ⟨hk1, hkq, hmin⟩ := hk
    have h16 := hmin 16 (by norm_num) (by norm_num)
    interval_cases k <;> norm_num [bTerm, Nat.choose] at h16 <;> norm_num
  · rintro (rfl | rfl) <;>
      refine ⟨by norm_num, by norm_num, ?_⟩ <;>
      intro j hj1 hjq <;> interval_cases j <;> norm_num [bTerm, Nat.choose]

/-- At `(q,n)=(6,3)`, the minimizers are exactly `4` and `5`. -/
lemma minimizer_six_three_iff (k : ℕ) :
    IsBqMinimizer 6 3 k ↔ k = 4 ∨ k = 5 := by
  constructor
  · intro hk
    obtain ⟨hk1, hkq, hmin⟩ := hk
    have h4 := hmin 4 (by norm_num) (by norm_num)
    interval_cases k <;> norm_num [bTerm, Nat.choose] at h4 <;> norm_num
  · rintro (rfl | rfl) <;>
      refine ⟨by norm_num, by norm_num, ?_⟩ <;>
      intro j hj1 hjq <;> interval_cases j <;> norm_num [bTerm, Nat.choose]

/-- At `(q,n)=(4,3)`, the only minimizer is `3`. -/
lemma minimizer_four_three_eq {k : ℕ} (hk : IsBqMinimizer 4 3 k) : k = 3 := by
  obtain ⟨hk1, hkq, hmin⟩ := hk
  have h3 := hmin 3 (by norm_num) (by norm_num)
  interval_cases k <;> norm_num [bTerm, Nat.choose] at h3 <;> norm_num

/-- At `(q,n)=(5,3)`, the only minimizer is `4`. -/
lemma minimizer_five_three_eq {k : ℕ} (hk : IsBqMinimizer 5 3 k) : k = 4 := by
  obtain ⟨hk1, hkq, hmin⟩ := hk
  have h4 := hmin 4 (by norm_num) (by norm_num)
  interval_cases k <;> norm_num [bTerm, Nat.choose] at h4 <;> norm_num

/-- At `(q,n)=(5,4)`, the only minimizer is `4`. -/
lemma minimizer_five_four_eq {k : ℕ} (hk : IsBqMinimizer 5 4 k) : k = 4 := by
  obtain ⟨hk1, hkq, hmin⟩ := hk
  have h4 := hmin 4 (by norm_num) (by norm_num)
  interval_cases k <;> norm_num [bTerm, Nat.choose] at h4 <;> norm_num

/-- At `(q,n)=(6,4)`, the only minimizer is `5`. -/
lemma minimizer_six_four_eq {k : ℕ} (hk : IsBqMinimizer 6 4 k) : k = 5 := by
  obtain ⟨hk1, hkq, hmin⟩ := hk
  have h5 := hmin 5 (by norm_num) (by norm_num)
  interval_cases k <;> norm_num [bTerm, Nat.choose] at h5 <;> norm_num

/-- At `(q,n)=(6,5)`, the only minimizer is `5`. -/
lemma minimizer_six_five_eq {k : ℕ} (hk : IsBqMinimizer 6 5 k) : k = 5 := by
  obtain ⟨hk1, hkq, hmin⟩ := hk
  have h5 := hmin 5 (by norm_num) (by norm_num)
  interval_cases k <;> norm_num [bTerm, Nat.choose] at h5 <;> norm_num

/-- **Paper 11 `prop:ties`, case `q ≥ 7`**:
a tie occurs precisely at `(11,3)` and `(25,3)`. -/
theorem prop_ties_q_ge_7 {q n : ℕ} (hq : 7 ≤ q) (hn : 3 ≤ n) (hnq : n ≤ q - 1) :
    HasBqTie q n ↔ (q = 11 ∧ n = 3) ∨ (q = 25 ∧ n = 3) := by
  constructor
  · -- Order a pair of distinct minimizers so that its smaller member is `k`.
    rintro ⟨k, l, hk, hl, hkl⟩
    have hordered := minimizers_eq_or_consecutive (q := q) (n := n) (by omega) hk hl
    -- In either order, the adjacent minimizers have equal summands.
    have hmain : ∀ a : ℕ, IsBqMinimizer q n a → IsBqMinimizer q n (a + 1) →
        (q = 11 ∧ n = 3) ∨ (q = 25 ∧ n = 3) := by
      intro a ha ha1
      have heq : bTerm q n a = bTerm q n (a + 1) := by
        apply le_antisymm
        · exact ha.2.2 (a + 1) (by omega) ha1.2.1
        · exact ha1.2.2 a ha.1 ha.2.1
      have hrange := minimizer_range hq (by omega) hnq ha
      have hC := choose_gt_sq_of_minimizer hq hn ha
      have hcand := adjacent_eq_candidates hn hrange.1 (by omega) hC heq
      rcases hcand with h6 | h11 | h25
      · exfalso; omega
      · exact Or.inl ⟨h11.1, h11.2.1⟩
      · exact Or.inr ⟨h25.1, h25.2.1⟩
    rcases hordered with heq | hnext | hprev
    · exact (hkl heq).elim
    · subst l
      exact hmain k hk hl
    · subst k
      exact hmain l hl hk
  · -- The computed tables provide the two distinct minimizers in each case.
    rintro (h | h)
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨7, 8, (minimizer_eleven_three_iff 7).2 (Or.inl rfl),
        (minimizer_eleven_three_iff 8).2 (Or.inr rfl), by norm_num⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨16, 17, (minimizer_twentyfive_three_iff 16).2 (Or.inl rfl),
        (minimizer_twentyfive_three_iff 17).2 (Or.inr rfl), by norm_num⟩

/-- **Paper 11 `prop:ties`, all depths**:
the only ties are `(6,3,4)`, `(11,3,7)`, and `(25,3,16)`. -/
theorem prop_ties {q n : ℕ} (hn : 3 ≤ n) (hnq : n ≤ q - 1) :
    HasBqTie q n ↔
      (q = 6 ∧ n = 3) ∨ (q = 11 ∧ n = 3) ∨ (q = 25 ∧ n = 3) := by
  constructor
  · intro htie
    by_cases hq7 : 7 ≤ q
    · have h := (prop_ties_q_ge_7 hq7 hn hnq).1 htie
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · -- Only five small `(q,n)` pairs remain; their tables have unique minima
      -- except for `(6,3)`.
      have hq4 : 4 ≤ q := by omega
      obtain ⟨k, l, hk, hl, hkl⟩ := htie
      have hqcases : q = 4 ∨ q = 5 ∨ q = 6 := by omega
      rcases hqcases with rfl | rfl | rfl
      · have hn3 : n = 3 := by omega
        subst n
        exact (hkl ((minimizer_four_three_eq hk).trans (minimizer_four_three_eq hl).symm)).elim
      · have hncases : n = 3 ∨ n = 4 := by omega
        rcases hncases with rfl | rfl
        · exact (hkl ((minimizer_five_three_eq hk).trans (minimizer_five_three_eq hl).symm)).elim
        · exact (hkl ((minimizer_five_four_eq hk).trans (minimizer_five_four_eq hl).symm)).elim
      · have hncases : n = 3 ∨ n = 4 ∨ n = 5 := by omega
        rcases hncases with rfl | rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact (hkl ((minimizer_six_four_eq hk).trans (minimizer_six_four_eq hl).symm)).elim
        · exact (hkl ((minimizer_six_five_eq hk).trans (minimizer_six_five_eq hl).symm)).elim
  · -- The reverse implication uses the three exact computed tables.
    rintro (h | h | h)
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨4, 5, (minimizer_six_three_iff 4).2 (Or.inl rfl),
        (minimizer_six_three_iff 5).2 (Or.inr rfl), by norm_num⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨7, 8, (minimizer_eleven_three_iff 7).2 (Or.inl rfl),
        (minimizer_eleven_three_iff 8).2 (Or.inr rfl), by norm_num⟩
    · obtain ⟨rfl, rfl⟩ := h
      exact ⟨16, 17, (minimizer_twentyfive_three_iff 16).2 (Or.inl rfl),
        (minimizer_twentyfive_three_iff 17).2 (Or.inr rfl), by norm_num⟩


/-! ## Paper 11 `lem:q2gap` -/

/-- The integer gap `Phi_q(n)-B_q^(q-2)(n)`. -/
def q2Gap (q n : ℕ) : ℤ := FinalConditional.Phi q n - bTerm q n (q - 2)

/-- The summand at `q-2` is `2(n²-H_{q-2})`. -/
lemma bTerm_qsub2_eq (q n : ℕ) (hq : 3 ≤ q) :
    bTerm q n (q - 2) = 2 * ((n : ℤ) ^ 2 -
      (Nat.choose (n + q - 3) (q - 2) : ℤ)) := by
  -- Simplify the two natural indices in `bTerm`.
  unfold bTerm
  have hq' : q - (q - 2) = 2 := by omega
  have hn' : n + (q - 2) - 1 = n + q - 3 := by omega
  rw [hq', hn']
  norm_num

/-- Cross-multiplied closed form of the gap, entirely in integers. -/
lemma q2Gap_mul_pred (q n : ℕ) (hq : 4 ≤ q) (hnq : n ≤ q) :
    ((q - 1 : ℕ) : ℤ) * q2Gap q n =
      ((q - n : ℕ) : ℤ) * (Nat.choose (n + q - 3) (q - 2) : ℤ) -
        (n : ℤ) ^ 2 * ((q - 1 : ℕ) : ℤ) := by
  -- The standard recurrence relates `C(n+q-2,q-1)` to `H_{q-2}`.
  have hrec := Nat.add_one_mul_choose_eq (n + q - 3) (q - 2)
  have harg : n + q - 3 + 1 = n + q - 2 := by omega
  have hk : q - 2 + 1 = q - 1 := by omega
  rw [harg, hk] at hrec
  have hrecZ : (((n + q - 2 : ℕ) : ℤ)) *
      (Nat.choose (n + q - 3) (q - 2) : ℤ) =
      (Nat.choose (n + q - 2) (q - 1) : ℤ) * ((q - 1 : ℕ) : ℤ) := by
    exact_mod_cast hrec
  -- Expand `Phi` and the `q-2` summand, then apply the recurrence.
  unfold q2Gap
  rw [GeneralProfileBands.Phi_closed_form q n hq]
  rw [bTerm_qsub2_eq q n (by omega)]
  have hqn : ((q - n : ℕ) : ℤ) = (q : ℤ) - (n : ℤ) := by
    rw [Nat.cast_sub hnq]
  rw [hqn]
  have hargcast : ((n + q - 2 : ℕ) : ℤ) =
      (n : ℤ) + (q : ℤ) - 2 := by
    rw [show n + q - 2 = n + (q - 2) by omega]
    push_cast
    rw [Nat.cast_sub (by omega : 2 ≤ q)]
    ring
  rw [hargcast] at hrecZ
  have hq1cast : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]
    norm_num
  rw [hq1cast] at hrecZ ⊢
  push_cast
  linear_combination hrecZ

/-- The rational closed form stated in Paper 11. -/
lemma q2Gap_closed_form (q n : ℕ) (hq : 4 ≤ q) (hnq : n ≤ q) :
    (q2Gap q n : ℚ) =
      (Nat.choose (n + q - 3) (q - 2) : ℚ) *
        (((q - n : ℕ) : ℚ) / ((q - 1 : ℕ) : ℚ)) - (n : ℚ) ^ 2 := by
  -- Cast the integer cross-multiplied identity to `ℚ`.
  have h := q2Gap_mul_pred q n hq hnq
  have hQ : ((q - 1 : ℕ) : ℚ) * (q2Gap q n : ℚ) =
      ((q - n : ℕ) : ℚ) * (Nat.choose (n + q - 3) (q - 2) : ℚ) -
        (n : ℚ) ^ 2 * ((q - 1 : ℕ) : ℚ) := by
    exact_mod_cast h
  have hqpos : (0 : ℚ) < ((q - 1 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < q - 1)
  have hqne : ((q - 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hqpos
  -- Cancel the positive denominator after clearing the displayed division.
  apply mul_left_cancel₀ hqne
  rw [hQ]
  field_simp [hqne]

/-- Positivity of the gap in the Paper 11 range. -/
lemma q2Gap_pos (q n : ℕ) (hq : 7 ≤ q) (hn : 2 ≤ n) (hnq : n ≤ q - 1) :
    0 < q2Gap q n := by
  -- Paper 8's central inequality is exactly positivity after cross-multiplication.
  have hineq := Paper8.choose_ineq_q_ge_7 q n hq hn hnq
  have hmul := q2Gap_mul_pred q n (by omega) (by omega)
  have hqpos : (0 : ℤ) < ((q - 1 : ℕ) : ℤ) := by
    exact_mod_cast (by omega : 0 < q - 1)
  by_contra hnot
  have hgap : q2Gap q n ≤ 0 := le_of_not_gt hnot
  have hnonpos : ((q - 1 : ℕ) : ℤ) * q2Gap q n ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hqpos) hgap
  rw [hmul] at hnonpos
  nlinarith

/-- `H_{q-2}` in its fixed-lower-index form. -/
lemma q2H_eq_symm (q n : ℕ) (hq : 4 ≤ q) (hn : 1 ≤ n) :
    Nat.choose (n + q - 3) (q - 2) = Nat.choose (n + q - 3) (n - 1) := by
  -- Apply binomial symmetry and simplify the complementary lower index.
  have h := Nat.choose_symm (show n - 1 ≤ n + q - 3 by omega)
  have hsub : n + q - 3 - (n - 1) = q - 2 := by omega
  rw [hsub] at h
  exact h

/-- Strict growth of `H_{q-2}` in `q`. -/
lemma q2H_lt_succ (q n : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n) :
    Nat.choose (n + q - 3) (q - 2) <
      Nat.choose (n + (q + 1) - 3) (q + 1 - 2) := by
  -- Rewrite both coefficients with fixed lower index `n-1`.
  rw [q2H_eq_symm q n hq (by omega),
    q2H_eq_symm (q + 1) n (by omega) (by omega)]
  -- Pascal adds the positive term `C(n+q-3,n-2)`.
  have hp := Nat.choose_succ_succ' (n + q - 3) (n - 2)
  have harg : n + q - 3 + 1 = n + (q + 1) - 3 := by omega
  have hk : n - 2 + 1 = n - 1 := by omega
  rw [harg, hk] at hp
  rw [hp]
  have hpos : 0 < Nat.choose (n + q - 3) (n - 2) := Nat.choose_pos (by omega)
  omega

/-- One-step strict monotonicity of the gap in `q`. -/
lemma q2Gap_lt_succ (q n : ℕ) (hq : 7 ≤ q) (hn : 2 ≤ n) (hnq : n ≤ q - 1) :
    q2Gap q n < q2Gap (q + 1) n := by
  -- Work with the rational closed forms.
  have hform := q2Gap_closed_form q n (by omega) (by omega)
  have hform1 := q2Gap_closed_form (q + 1) n (by omega) (by omega)
  -- The factor `(q-n)/(q-1)` is positive and nondecreasing.
  have hratio : ((q - n : ℕ) : ℚ) / ((q - 1 : ℕ) : ℚ) ≤
      ((q + 1 - n : ℕ) : ℚ) / ((q + 1 - 1 : ℕ) : ℚ) := by
    have hden0 : (0 : ℚ) < ((q - 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 0 < q - 1)
    have hden1 : (0 : ℚ) < ((q + 1 - 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : 0 < q + 1 - 1)
    rw [div_le_div_iff₀ hden0 hden1]
    have hc0 : ((q - n : ℕ) : ℚ) = (q : ℚ) - (n : ℚ) := by
      exact_mod_cast (Nat.cast_sub (show n ≤ q by omega) :
        ((q - n : ℕ) : ℤ) = (q : ℤ) - (n : ℤ))
    have hc1 : ((q + 1 - n : ℕ) : ℚ) = (q : ℚ) + 1 - (n : ℚ) := by
      rw [Nat.cast_sub (by omega : n ≤ q + 1)]
      push_cast
      ring
    have hd0 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q)]
      norm_num
    have hd1 : ((q + 1 - 1 : ℕ) : ℚ) = (q : ℚ) := by
      have : q + 1 - 1 = q := by omega
      rw [this]
    rw [hc0, hc1, hd0, hd1]
    have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    nlinarith
  have hratio_pos : (0 : ℚ) < ((q - n : ℕ) : ℚ) / ((q - 1 : ℕ) : ℚ) := by
    apply div_pos
    · exact_mod_cast (by omega : 0 < q - n)
    · exact_mod_cast (by omega : 0 < q - 1)
  have hH : (Nat.choose (n + q - 3) (q - 2) : ℚ) <
      (Nat.choose (n + (q + 1) - 3) (q + 1 - 2) : ℚ) := by
    exact_mod_cast q2H_lt_succ q n (by omega) hn
  have hH1nonneg : (0 : ℚ) ≤
      (Nat.choose (n + (q + 1) - 3) (q + 1 - 2) : ℚ) := by positivity
  have hprod := mul_lt_mul_of_pos_of_nonneg hratio hH hratio_pos hH1nonneg
  -- Rearrange the product and subtract the common `n²`.
  have hQ : (q2Gap q n : ℚ) < (q2Gap (q + 1) n : ℚ) := by
    have hidx : q + 1 - 1 = q := by omega
    rw [hform, hform1, hidx]
    rw [hidx] at hprod
    have hcomm : ((q + 1 - n : ℕ) : ℚ) / (q : ℚ) *
        (Nat.choose (n + (q + 1) - 3) (q + 1 - 2) : ℚ) =
        (Nat.choose (n + (q + 1) - 3) (q + 1 - 2) : ℚ) *
          (((q + 1 - n : ℕ) : ℚ) / (q : ℚ)) := by ring
    have hcomm0 : ((q - n : ℕ) : ℚ) / ((q - 1 : ℕ) : ℚ) *
        (Nat.choose (n + q - 3) (q - 2) : ℚ) =
        (Nat.choose (n + q - 3) (q - 2) : ℚ) *
          (((q - n : ℕ) : ℚ) / ((q - 1 : ℕ) : ℚ)) := by ring
    rw [hcomm, hcomm0] at hprod
    linarith
  exact_mod_cast hQ

/-- Monotonicity of the gap over an interval of depths. -/
lemma q2Gap_le_of_le (q n r : ℕ) (hq : 7 ≤ q) (hn : 2 ≤ n)
    (hnq : n ≤ q - 1) (hqr : q ≤ r) : q2Gap q n ≤ q2Gap r n := by
  -- Iterate the one-step inequality from `q` to `r`.
  induction r, hqr using Nat.le_induction with
  | base => exact le_rfl
  | succ r hqr ih =>
      exact le_trans ih (le_of_lt (q2Gap_lt_succ r n (by omega) hn (by omega)))

/-- Strict monotonicity over any strict interval of depths. -/
lemma q2Gap_lt_of_lt (q n r : ℕ) (hq : 7 ≤ q) (hn : 2 ≤ n)
    (hnq : n ≤ q - 1) (hqr : q < r) : q2Gap q n < q2Gap r n := by
  -- Separate the first strict step from the remaining nonstrict steps.
  have hfirst := q2Gap_lt_succ q n hq hn hnq
  have hrest := q2Gap_le_of_le (q + 1) n r (by omega) hn (by omega) (by omega)
  exact lt_of_lt_of_le hfirst hrest

/-- The four small base values listed in `lem:q2gap`. -/
lemma q2Gap_small_base_values :
    q2Gap 7 2 = 1 ∧ q2Gap 7 3 = 5 ∧ q2Gap 7 4 = 12 ∧ q2Gap 7 5 = 17 := by
  -- Each follows by exact rational evaluation of the closed form.
  have h2 := q2Gap_closed_form 7 2 (by norm_num) (by norm_num)
  have h3 := q2Gap_closed_form 7 3 (by norm_num) (by norm_num)
  have h4 := q2Gap_closed_form 7 4 (by norm_num) (by norm_num)
  have h5 := q2Gap_closed_form 7 5 (by norm_num) (by norm_num)
  norm_num [Nat.choose] at h2 h3 h4 h5
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h3,
    by exact_mod_cast h4, by exact_mod_cast h5⟩


/-- Strengthened central-binomial lower bound used for the `n ≥ 6` base gap. -/
lemma central_choose_ge_mul_add_six (n : ℕ) (hn : 6 ≤ n) :
    n * (n ^ 2 + 6) ≤ Nat.choose (2 * n - 2) (n - 1) := by
  -- Induct from `n=6`, where both sides equal `252`.
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.choose]
  | succ n hn ih =>
      -- Rewrite the successor indices and Paper 8's exact central recurrence.
      have hstep := Paper8.central_choose_step_mul n (by omega : 1 ≤ n)
      have hidx1 : 2 * (n + 1) - 2 = 2 * n := by omega
      have hidx2 : n + 1 - 1 = n := by omega
      rw [hidx1, hidx2]
      -- Multiply the induction hypothesis by the positive recurrence factor.
      have hmul := Nat.mul_le_mul_left ((2 * n) * (2 * n - 1)) ih
      -- Cancel `n²`; the remaining polynomial inequality follows from `n ≥ 6`.
      refine Nat.le_of_mul_le_mul_left (c := n ^ 2) ?_ (by positivity)
      calc
        n ^ 2 * ((n + 1) * ((n + 1) ^ 2 + 6))
            ≤ (2 * n) * (2 * n - 1) * (n * (n ^ 2 + 6)) := by
              zify [show 1 ≤ 2 * n by omega]
              have hnZ : (6 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
              have hpos1 : 0 ≤ (n : ℤ) ^ 2 * (3 * (n : ℤ) - 5) :=
                mul_nonneg (sq_nonneg _) (by linarith)
              have hpos2 : 0 ≤ 15 * (n : ℤ) - 19 := by linarith
              have hpos := mul_nonneg (sq_nonneg (n : ℤ)) (add_nonneg hpos1 hpos2)
              nlinarith [hpos]
        _ ≤ (2 * n) * (2 * n - 1) * Nat.choose (2 * n - 2) (n - 1) := hmul
        _ = n ^ 2 * Nat.choose (2 * n) n := hstep.symm

/-- At `q=n+1` and `n ≥ 6`, the gap is at least `6`. -/
lemma q2Gap_base_large (n : ℕ) (hn : 6 ≤ n) : 6 ≤ q2Gap (n + 1) n := by
  -- Specialize the rational closed form to `q=n+1`.
  have hform := q2Gap_closed_form (n + 1) n (by omega) (by omega)
  have harg : n + (n + 1) - 3 = 2 * n - 2 := by omega
  have hk : n + 1 - 2 = n - 1 := by omega
  have hnum : n + 1 - n = 1 := by omega
  have hden : n + 1 - 1 = n := by omega
  rw [harg, hk, hnum, hden] at hform
  -- The strengthened central-binomial bound gives `A/n ≥ n²+6`.
  have hcentral := central_choose_ge_mul_add_six n hn
  have hcentralQ : (n : ℚ) * ((n : ℚ) ^ 2 + 6) ≤
      (Nat.choose (2 * n - 2) (n - 1) : ℚ) := by
    exact_mod_cast hcentral
  have hnpos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
  have hdiv : (n : ℚ) ^ 2 + 6 ≤
      (Nat.choose (2 * n - 2) (n - 1) : ℚ) / (n : ℚ) := by
    apply (le_div_iff₀ hnpos).2
    calc
      ((n : ℚ) ^ 2 + 6) * (n : ℚ) = (n : ℚ) * ((n : ℚ) ^ 2 + 6) := by ring
      _ ≤ (Nat.choose (2 * n - 2) (n - 1) : ℚ) := hcentralQ
  have hQ : (6 : ℚ) ≤ (q2Gap (n + 1) n : ℚ) := by
    rw [hform]
    norm_num only [Nat.cast_one]
    have hrewrite : (Nat.choose (2 * n - 2) (n - 1) : ℚ) * ((1 : ℚ) / (n : ℚ)) =
        (Nat.choose (2 * n - 2) (n - 1) : ℚ) / (n : ℚ) := by ring
    rw [hrewrite]
    linarith
  exact_mod_cast hQ

/-- The gap at `q₀=max(7,n+1)` is always at least one. -/
lemma q2Gap_base_one_le (n : ℕ) (hn : 2 ≤ n) : 1 ≤ q2Gap (max 7 (n + 1)) n := by
  -- For `n ≥ 6`, use the stronger lower bound six.
  by_cases hn6 : 6 ≤ n
  · have hmax : max 7 (n + 1) = n + 1 := by apply max_eq_right; omega
    rw [hmax]
    exact le_trans (by norm_num : (1 : ℤ) ≤ 6) (q2Gap_base_large n hn6)
  -- Otherwise `q₀=7` and the four exact values are all at least one.
  · have hmax : max 7 (n + 1) = 7 := by apply max_eq_left; omega
    rw [hmax]
    obtain ⟨h2, h3, h4, h5⟩ := q2Gap_small_base_values
    have hncases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases hncases with rfl | rfl | rfl | rfl <;> omega

/-- Uniform lower bound `g(q,n) ≥ 1` in the Paper 11 range. -/
lemma q2Gap_one_le (q n : ℕ) (hq : 7 ≤ q) (hn : 2 ≤ n) (hnq : n ≤ q - 1) :
    1 ≤ q2Gap q n := by
  -- Start at `q₀=max(7,n+1)` and apply monotonicity up to `q`.
  let q₀ := max 7 (n + 1)
  have hq₀7 : 7 ≤ q₀ := by exact le_max_left _ _
  have hnq₀ : n ≤ q₀ - 1 := by
    have h := le_max_right 7 (n + 1)
    dsimp [q₀]
    omega
  have hq₀q : q₀ ≤ q := by
    dsimp [q₀]
    exact max_le hq (by omega)
  exact le_trans (q2Gap_base_one_le n hn)
    (q2Gap_le_of_le q₀ n q hq₀7 hn hnq₀ hq₀q)

/-- Equality `g(q,n)=1` occurs exactly at `(q,n)=(7,2)`. -/
lemma q2Gap_eq_one_iff (q n : ℕ) (hq : 7 ≤ q) (hn : 2 ≤ n) (hnq : n ≤ q - 1) :
    q2Gap q n = 1 ↔ q = 7 ∧ n = 2 := by
  constructor
  · intro heq
    let q₀ := max 7 (n + 1)
    have hq₀7 : 7 ≤ q₀ := by exact le_max_left _ _
    have hnq₀ : n ≤ q₀ - 1 := by
      have h := le_max_right 7 (n + 1)
      dsimp [q₀]
      omega
    have hq₀q : q₀ ≤ q := by
      dsimp [q₀]
      exact max_le hq (by omega)
    -- If `q>q₀`, strict monotonicity and the base lower bound force `g>1`.
    by_cases hqeq : q₀ = q
    · -- At the base, `n ≥ 6` is impossible; the four small values leave only `n=2`.
      dsimp [q₀] at hqeq
      have heq0 : q2Gap (max 7 (n + 1)) n = 1 := by rw [hqeq]; exact heq
      by_cases hn6 : 6 ≤ n
      · have hmax : max 7 (n + 1) = n + 1 := by apply max_eq_right; omega
        have hlarge := q2Gap_base_large n hn6
        rw [← hmax, heq0] at hlarge
        exfalso
        omega
      · have hmax : max 7 (n + 1) = 7 := by apply max_eq_left; omega
        have hq7 : q = 7 := by calc
          q = max 7 (n + 1) := hqeq.symm
          _ = 7 := hmax
        rw [hmax] at heq0
        obtain ⟨h2, h3, h4, h5⟩ := q2Gap_small_base_values
        have hncases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
        refine ⟨hq7, ?_⟩
        rcases hncases with rfl | rfl | rfl | rfl
        · rfl
        · rw [h3] at heq0; norm_num at heq0
        · rw [h4] at heq0; norm_num at heq0
        · rw [h5] at heq0; norm_num at heq0
    · have hlt : q₀ < q := by omega
      have hgrowth := q2Gap_lt_of_lt q₀ n q hq₀7 hn hnq₀ hlt
      have hbase := q2Gap_base_one_le n hn
      dsimp [q₀] at hbase hgrowth
      omega
  · rintro ⟨rfl, rfl⟩
    exact q2Gap_small_base_values.1


/-- **Paper 11 `lem:q2gap`**, with all its stated components bundled.
The gap is the integer `Phi_q(n)-B_q^(q-2)(n)`, cast to `ℚ` only in the
closed-form display. -/
theorem lem_q2gap (q n : ℕ) (hq : 7 ≤ q) (hn : 2 ≤ n) (hnq : n ≤ q - 1) :
    (q2Gap q n : ℚ) =
        (Nat.choose (n + q - 3) (q - 2) : ℚ) *
          (((q - n : ℕ) : ℚ) / ((q - 1 : ℕ) : ℚ)) - (n : ℚ) ^ 2 ∧
      0 < q2Gap q n ∧
      (∀ r : ℕ, q ≤ r → q2Gap q n ≤ q2Gap r n) ∧
      (n = 2 → q2Gap (max 7 (n + 1)) n = 1) ∧
      (n = 3 → q2Gap (max 7 (n + 1)) n = 5) ∧
      (n = 4 → q2Gap (max 7 (n + 1)) n = 12) ∧
      (n = 5 → q2Gap (max 7 (n + 1)) n = 17) ∧
      (6 ≤ n → 6 ≤ q2Gap (max 7 (n + 1)) n) := by
  -- The first three components are the proved closed form, positivity and monotonicity.
  refine ⟨q2Gap_closed_form q n (by omega) (by omega), q2Gap_pos q n hq hn hnq,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hqr
    exact q2Gap_le_of_le q n r hq hn hnq hqr
  · -- The small cases all have `q₀=7`.
    intro hn2
    subst n
    exact q2Gap_small_base_values.1
  · intro hn3
    subst n
    exact q2Gap_small_base_values.2.1
  · intro hn4
    subst n
    exact q2Gap_small_base_values.2.2.1
  · intro hn5
    subst n
    exact q2Gap_small_base_values.2.2.2
  · -- In the large case `q₀=n+1`.
    intro hn6
    have hmax : max 7 (n + 1) = n + 1 := by apply max_eq_right; omega
    rw [hmax]
    exact q2Gap_base_large n hn6


end NumericalSemigroup.Paper11
