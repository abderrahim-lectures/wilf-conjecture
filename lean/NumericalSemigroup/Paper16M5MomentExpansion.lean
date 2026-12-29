import NumericalSemigroup.Paper16M5Moments

open scoped BigOperators

namespace Paper16.Moments

/-- Weight of all length-`c` compositions of `n`, where a part `j`
contributes `C j` and has degree `j+1`. -/
def compositionWeight (C : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, n => if n = 0 then 1 else 0
  | c + 1, n => ∑ j ∈ Finset.range n, C j * compositionWeight C c (n - 1 - j)

@[simp] lemma compositionWeight_zero_zero (C : ℕ → ℤ) :
    compositionWeight C 0 0 = 1 := by simp [compositionWeight]

@[simp] lemma compositionWeight_zero_succ (C : ℕ → ℤ) (n : ℕ) :
    compositionWeight C 0 (n + 1) = 0 := by simp [compositionWeight]

lemma compositionWeight_eq_zero_of_lt (C : ℕ → ℤ) {c n : ℕ} (h : n < c) :
    compositionWeight C c n = 0 := by
  induction c generalizing n with
  | zero => simp at h
  | succ c ih =>
    simp only [compositionWeight]
    apply Finset.sum_eq_zero
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hlt : n - 1 - j < c := by omega
    rw [ih hlt, mul_zero]

/-- Coefficients of `-(1+u)^(-1)` before the outer factor `t`. -/
def expansionCoeff (C : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ c ∈ Finset.range (n + 1), (-1 : ℤ) ^ (c + 1) * compositionWeight C c n

lemma expansionCoeff_eq_sum_range_of_le (C : ℕ → ℤ) {n N : ℕ} (h : n ≤ N) :
    expansionCoeff C n =
      ∑ c ∈ Finset.range (N + 1), (-1 : ℤ) ^ (c + 1) * compositionWeight C c n := by
  unfold expansionCoeff
  apply Finset.sum_subset
  · exact Finset.range_mono (Nat.add_le_add_right h 1)
  · intro c hcN hcn
    have hc : n < c := by
      simp only [Finset.mem_range] at hcN hcn
      omega
    rw [compositionWeight_eq_zero_of_lt C hc, mul_zero]

lemma expansionCoeff_zero (C : ℕ → ℤ) : expansionCoeff C 0 = -1 := by
  norm_num [expansionCoeff]

lemma expansionCoeff_recurrence (C : ℕ → ℤ) {n : ℕ} (hn : 0 < n) :
    expansionCoeff C n =
      -∑ j ∈ Finset.range n, C j * expansionCoeff C (n - 1 - j) := by
  have hE (j : ℕ) (hj : j < n) :
      expansionCoeff C (n - 1 - j) =
        ∑ k ∈ Finset.range n, (-1 : ℤ) ^ (k + 1) * compositionWeight C k (n - 1 - j) := by
    rw [expansionCoeff_eq_sum_range_of_le C (N := n - 1) (by omega)]
    congr 2
    omega
  calc
    expansionCoeff C n =
        ∑ c ∈ Finset.range (n + 1), (-1 : ℤ) ^ (c + 1) * compositionWeight C c n := rfl
    _ = ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * compositionWeight C (k + 1) n := by
      rw [Finset.sum_range_succ']
      have hzero : (-1 : ℤ) ^ (0 + 1) * compositionWeight C 0 n = 0 := by
        rw [show n = (n - 1) + 1 by omega, compositionWeight_zero_succ, mul_zero]
      rw [hzero, add_zero]
      apply Finset.sum_congr rfl
      intro k hk
      rw [show k + 1 + 1 = k + 2 by omega, pow_add]
      norm_num
    _ = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n,
        C j * ((-1 : ℤ) ^ k * compositionWeight C k (n - 1 - j)) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [compositionWeight, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        C j * ((-1 : ℤ) ^ k * compositionWeight C k (n - 1 - j)) := by
      rw [Finset.sum_comm]
    _ = -∑ j ∈ Finset.range n, C j * expansionCoeff C (n - 1 - j) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      rw [hE j hjn, Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      rw [pow_succ]
      ring

/-- `lem:momentseries`, in a finite composition form that avoids infinite
sums in the formal power-series API. -/
theorem tau_succ_eq_expansionCoeff (C : ℕ → ℤ) (n : ℕ) :
    tau C (n + 1) = expansionCoeff C n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      rw [tau_one, expansionCoeff_zero]
    · have hrec := tau_recurrence C n
      have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [if_neg hn] at hrec
      rw [expansionCoeff_recurrence C hnpos]
      have hsum : (∑ j ∈ Finset.range n, C j * tau C (n - j)) =
          ∑ j ∈ Finset.range n, C j * expansionCoeff C (n - 1 - j) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjn : j < n := Finset.mem_range.mp hj
        have hlt : n - 1 - j < n := by omega
        have heq : n - j = n - 1 - j + 1 := by omega
        rw [heq, ih (n - 1 - j) hlt]
      rw [← hsum]
      linear_combination hrec


/-- The coefficient form of `lem:momentseries`: for `k ≥ 2`, the sum is over
`c = 1, …, k-1`.  `compositionWeight C c (k-1)` is precisely the sum of
`C j₁ * … * C j_c` with `j₁ + … + j_c = k-c-1`, as its recursion shows. -/
theorem tau_eq_composition_sum (C : ℕ → ℤ) {k : ℕ} (hk : 2 ≤ k) :
    tau C k = ∑ c ∈ Finset.Ico 1 k,
      (-1 : ℤ) ^ (c + 1) * compositionWeight C c (k - 1) := by
  have hkn : k - 1 + 1 = k := by omega
  rw [← hkn, tau_succ_eq_expansionCoeff, expansionCoeff, hkn]
  rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < k)]
  have hzero : (-1 : ℤ) ^ (0 + 1) * compositionWeight C 0 (k - 1) = 0 := by
    simp [compositionWeight, show k - 1 ≠ 0 by omega]
  rw [hzero, zero_add]

end Paper16.Moments
