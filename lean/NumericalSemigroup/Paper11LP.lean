import NumericalSemigroup.Paper8Equality
import NumericalSemigroup.GeneralTruncation
import NumericalSemigroup.TopLayerGeneral

/-!
# Paper 11: exact depth-eleven/twelve arithmetic

This module proves the finite arithmetic used by `lem:slack12` and
`thm:strictq1112`.  All `Bq` values are obtained from the existing finite
minimum, not asserted as certificate data.
-/

open scoped BigOperators
open NumericalSemigroup
open NumericalSemigroup.Paper6Corrected

set_option maxHeartbeats 1000000

noncomputable section

namespace NumericalSemigroup.Paper11.LP

set_option maxHeartbeats 1000000

/-- The two existing implementations of `Phi_q` agree definitionally up to the
range-versus-interval presentation of the same finite sum. -/
lemma truncPhi_eq_final (q n : ℕ) :
    GeneralTruncation.Phi q n = FinalConditional.Phi q n := by
  unfold GeneralTruncation.Phi FinalConditional.Phi
  congr 1
  rw [← Finset.sum_filter]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- Evaluate `Bq` from one minimizing term and a proof that every term in the
finite index range is bounded below by its value. -/
lemma Bq_eq_of_min {q n k : ℕ} (v : ℤ) (hq : 1 ≤ q) (hk1 : 1 ≤ k) (hkq : k ≤ q)
    (hterm : bTerm q n k = v) (hmin : ∀ j ∈ Finset.Icc 1 q, v ≤ bTerm q n j) :
    Bq q n = v := by
  apply le_antisymm
  · rw [← hterm]
    exact Bq_le_bTerm hq hk1 hkq
  · rw [Bq_eq_inf hq]
    exact Finset.le_inf' _ _ hmin
/-- Exact values of `Bq 11 n` for `1 ≤ n ≤ 11`; zero outside the table. -/
def Bq11Table (n : ℕ) : ℤ :=
  match n with
  | 0 => 0
  | 1 => 0
  | 2 => -16
  | 3 => -108
  | 4 => -447
  | 5 => -1410
  | 6 => -3932
  | 7 => -9912
  | 8 => -22752
  | 9 => -48458
  | 10 => -97040
  | 11 => -184635
  | _ => 0

/-- The table `Bq11Table` is the actual finite minimum defining `Bq 11`. -/
theorem Bq11_eq_table {n : ℕ} (hn1 : 1 ≤ n) (hn11 : n ≤ 11) :
    Bq 11 n = Bq11Table n := by
  interval_cases n
  · simpa [Bq11Table] using Bq_one 11 (by norm_num : 1 ≤ 11)
  · apply Bq_eq_of_min (q := 11) (n := 2) (k := 7) (-16)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq11Table]
  · apply Bq_eq_of_min (q := 11) (n := 3) (k := 7) (-108)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq11Table]
  · apply Bq_eq_of_min (q := 11) (n := 4) (k := 8) (-447)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq11Table]
  · apply Bq_eq_of_min (q := 11) (n := 5) (k := 8) (-1410)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq11Table]
  · apply Bq_eq_of_min (q := 11) (n := 6) (k := 9) (-3932)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq11Table]
  · apply Bq_eq_of_min (q := 11) (n := 7) (k := 9) (-9912)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq11Table]
  · apply Bq_eq_of_min (q := 11) (n := 8) (k := 9) (-22752)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq11Table]
  · apply Bq_eq_of_min (q := 11) (n := 9) (k := 9) (-48458)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq11Table]
  · apply Bq_eq_of_min (q := 11) (n := 10) (k := 9) (-97040)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq11Table]
  · apply Bq_eq_of_min (q := 11) (n := 11) (k := 10) (-184635)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq11Table]

/-- Exact values of `Bq 12 n` for `1 ≤ n ≤ 11`; zero outside the table. -/
def Bq12Table (n : ℕ) : ℤ :=
  match n with
  | 0 => 0
  | 1 => 0
  | 2 => -20
  | 3 => -144
  | 4 => -612
  | 5 => -2070
  | 6 => -5934
  | 7 => -15918
  | 8 => -38768
  | 9 => -87354
  | 10 => -184556
  | 11 => -369270
  | _ => 0

/-- The table `Bq12Table` is the actual finite minimum defining `Bq 12`. -/
theorem Bq12_eq_table {n : ℕ} (hn1 : 1 ≤ n) (hn11 : n ≤ 11) :
    Bq 12 n = Bq12Table n := by
  interval_cases n
  · simpa [Bq12Table] using Bq_one 12 (by norm_num : 1 ≤ 12)
  · apply Bq_eq_of_min (q := 12) (n := 2) (k := 7) (-20)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq12Table]
  · apply Bq_eq_of_min (q := 12) (n := 3) (k := 8) (-144)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq12Table]
  · apply Bq_eq_of_min (q := 12) (n := 4) (k := 9) (-612)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq12Table]
  · apply Bq_eq_of_min (q := 12) (n := 5) (k := 9) (-2070)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq12Table]
  · apply Bq_eq_of_min (q := 12) (n := 6) (k := 10) (-5934)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq12Table]
  · apply Bq_eq_of_min (q := 12) (n := 7) (k := 10) (-15918)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq12Table]
  · apply Bq_eq_of_min (q := 12) (n := 8) (k := 10) (-38768)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq12Table]
  · apply Bq_eq_of_min (q := 12) (n := 9) (k := 10) (-87354)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq12Table]
  · apply Bq_eq_of_min (q := 12) (n := 10) (k := 10) (-184556)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq12Table]
  · apply Bq_eq_of_min (q := 12) (n := 11) (k := 10) (-369270)
      (by norm_num) (by norm_num) (by norm_num)
    · norm_num [bTerm, Nat.choose]
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rcases hj with ⟨hj1, hjq⟩
      interval_cases j <;> norm_num [bTerm, Nat.choose, Bq12Table]

/-- The top-increment sum `alpha(lambda)` of the defect functional. -/
noncomputable def tableAlpha (q n : ℕ) (lam : ℕ → ℕ → ℚ) : ℚ :=
  ∑ r ∈ Finset.Icc 2 q, GeneralProfileBands.gB n r *
    (lam r (rowW q r) - lam r (q - r))

/-- The mass `C(lambda) = n + sum B_r lambda_(r,W_r-1)`. -/
noncomputable def tableC (q n : ℕ) (lam : ℕ → ℕ → ℚ) : ℚ :=
  (n : ℚ) + ∑ r ∈ Finset.Icc 2 (q - 1),
    GeneralProfileBands.gB n r * lam r (q - r)

/-- The defect functional `F_q(n;lambda) = q alpha - (n-1)C - choose`. -/
noncomputable def defectF (q n : ℕ) (lam : ℕ → ℕ → ℚ) : ℚ :=
  (q : ℚ) * tableAlpha q n lam - ((n : ℚ) - 1) * tableC q n lam -
    (Nat.choose (n + q - 3) (q - 1) : ℚ)

/-- The semigroup truncation defect is minus the normalized-table defect. -/
theorem truncDefect_cast_eq_neg_defectF (S : NS) (hq : 4 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) :
    (GeneralTruncation.truncDefect S : ℚ) =
      -defectF S.q S.Pleft.card (GeneralProfileBands.gLam S) := by
  have hC := GeneralProfileBands.C_eq_n_add_sum_B_lambda S hq hn
  push_cast at hC
  unfold GeneralTruncation.truncDefect defectF tableAlpha tableC rowW
  push_cast
  rw [GeneralProfileBands.alpha_q_eq_sum_B_lambda S hq hn, hC]
  ring

/-- A rational upper bound on the table defect gives the corresponding integer
lower bound on the truncation defect. -/
theorem truncDefect_ge_neg_of_defectF_le (S : NS) (bound : ℤ)
    (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    (h : defectF S.q S.Pleft.card (GeneralProfileBands.gLam S) ≤ (bound : ℚ)) :
    -bound ≤ GeneralTruncation.truncDefect S := by
  have hid := truncDefect_cast_eq_neg_defectF S hq hn
  have hQ : (-bound : ℚ) ≤ (GeneralTruncation.truncDefect S : ℚ) := by
    linarith
  exact_mod_cast hQ

/-- `Δ_q(n) = Phi_q(n) - B_q(n)`, the nonattainment margin needed by the
truncation argument. -/
noncomputable def profileDelta (q n : ℕ) : ℤ := FinalConditional.Phi q n - Bq q n

/-- `Slack_12(n) = Δ_12(n) - Δ_11(n)`. -/
noncomputable def slack12 (n : ℕ) : ℤ := profileDelta 12 n - profileDelta 11 n
/-- Exact value `Slack_12(7) = 1638`. -/
theorem slack12_7 : slack12 7 = 1638 := by
  unfold slack12 profileDelta
  rw [Bq12_eq_table (n := 7) (by norm_num) (by norm_num),
    Bq11_eq_table (n := 7) (by norm_num) (by norm_num),
    GeneralProfileBands.Phi_closed_form 12 7 (by norm_num),
    GeneralProfileBands.Phi_closed_form 11 7 (by norm_num)]
  norm_num [Bq12Table, Bq11Table, Nat.choose]

/-- Exact value `Slack_12(8) = 3640`. -/
theorem slack12_8 : slack12 8 = 3640 := by
  unfold slack12 profileDelta
  rw [Bq12_eq_table (n := 8) (by norm_num) (by norm_num),
    Bq11_eq_table (n := 8) (by norm_num) (by norm_num),
    GeneralProfileBands.Phi_closed_form 12 8 (by norm_num),
    GeneralProfileBands.Phi_closed_form 11 8 (by norm_num)]
  norm_num [Bq12Table, Bq11Table, Nat.choose]

/-- Exact value `Slack_12(9) = 7072`. -/
theorem slack12_9 : slack12 9 = 7072 := by
  unfold slack12 profileDelta
  rw [Bq12_eq_table (n := 9) (by norm_num) (by norm_num),
    Bq11_eq_table (n := 9) (by norm_num) (by norm_num),
    GeneralProfileBands.Phi_closed_form 12 9 (by norm_num),
    GeneralProfileBands.Phi_closed_form 11 9 (by norm_num)]
  norm_num [Bq12Table, Bq11Table, Nat.choose]

/-- Exact value `Slack_12(10) = 11934`. -/
theorem slack12_10 : slack12 10 = 11934 := by
  unfold slack12 profileDelta
  rw [Bq12_eq_table (n := 10) (by norm_num) (by norm_num),
    Bq11_eq_table (n := 10) (by norm_num) (by norm_num),
    GeneralProfileBands.Phi_closed_form 12 10 (by norm_num),
    GeneralProfileBands.Phi_closed_form 11 10 (by norm_num)]
  norm_num [Bq12Table, Bq11Table, Nat.choose]

/-- Exact value `Slack_12(11) = 16675`. -/
theorem slack12_11 : slack12 11 = 16675 := by
  unfold slack12 profileDelta
  rw [Bq12_eq_table (n := 11) (by norm_num) (by norm_num),
    Bq11_eq_table (n := 11) (by norm_num) (by norm_num),
    GeneralProfileBands.Phi_closed_form 12 11 (by norm_num),
    GeneralProfileBands.Phi_closed_form 11 11 (by norm_num)]
  norm_num [Bq12Table, Bq11Table, Nat.choose]

/-- The Boolean defect summand `F_q^(k)(n)` from `lem:booleandefect`. -/
def boolDefect (q n k : ℕ) : ℤ :=
  (q : ℤ) * (Nat.choose (n + k - 2) k : ℤ) -
    ((n : ℤ) - 1) * (Nat.choose (n + k - 2) (k - 1) : ℤ) -
    (Nat.choose (n + q - 3) (q - 1) : ℤ)

/-- The defect of a Boolean table with no B-row. -/
def noBDefect (q n : ℕ) : ℤ :=
  -((n : ℤ) - 1) * (n : ℤ) - (Nat.choose (n + q - 3) (q - 1) : ℤ)

/-- In a Boolean suffix row, the top entry is one exactly when the suffix
length is at least one. -/
lemma bool_top_of_cutoff {q : ℕ} {b : ℕ → ℕ → ℚ} (hb : IsBoolStair q b)
    {t : ℕ → ℕ}
    (ht : ∀ r, 2 ≤ r → r ≤ q → t r ≤ rowW q r ∧
      ∀ w, 1 ≤ w → w ≤ rowW q r → (b r w = 1 ↔ rowW q r - t r < w))
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) :
    b r (rowW q r) = if 1 ≤ t r then 1 else 0 := by
  have hW : 1 ≤ rowW q r := by unfold rowW; omega
  have hspec := (ht r hr2 hrq).2 (rowW q r) hW le_rfl
  by_cases htr : 1 ≤ t r
  · simp only [htr, ite_true]
    exact hspec.mpr (by have := (ht r hr2 hrq).1; omega)
  · have ht0 : t r = 0 := by omega
    simp only [htr, ite_false]
    rcases hb.bool r (rowW q r) hr2 hrq hW le_rfl with h0 | h1
    · exact h0
    · exfalso
      have hlt := hspec.mp h1
      rw [ht0] at hlt
      omega

/-- In a Boolean suffix row, the penultimate entry `b_(r,W_r-1)` is one
exactly when the suffix length is at least two. -/
lemma bool_penult_of_cutoff {q : ℕ} {b : ℕ → ℕ → ℚ} (hb : IsBoolStair q b)
    {t : ℕ → ℕ}
    (ht : ∀ r, 2 ≤ r → r ≤ q → t r ≤ rowW q r ∧
      ∀ w, 1 ≤ w → w ≤ rowW q r → (b r w = 1 ↔ rowW q r - t r < w))
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) :
    b r (q - r) = if 2 ≤ t r then 1 else 0 := by
  by_cases hreq : r = q
  · subst r
    have hW : rowW q q = 1 := by unfold rowW; omega
    have ht1 : t q ≤ 1 := by
      have := (ht q hr2 hrq).1
      rwa [hW] at this
    have hnot : ¬ 2 ≤ t q := by omega
    simp [hnot, hb.zero q]
  · have hrlt : r < q := by omega
    have hw1 : 1 ≤ q - r := by omega
    have hwW : q - r ≤ rowW q r := by unfold rowW; omega
    have hspec := (ht r hr2 hrq).2 (q - r) hw1 hwW
    by_cases htr : 2 ≤ t r
    · simp only [htr, ite_true]
      apply hspec.mpr
      have := (ht r hr2 hrq).1
      unfold rowW
      omega
    · simp only [htr, ite_false]
      rcases hb.bool r (q - r) hr2 hrq hw1 hwW with h0 | h1
      · exact h0
      · exfalso
        have hlt := hspec.mp h1
        have := (ht r hr2 hrq).1
        unfold rowW at hlt
        omega


/-- The defect depends only on staircase entries, including the dummy zero
column. -/
lemma defectF_congr {q n : ℕ} {lam mu : ℕ → ℕ → ℚ}
    (h : ∀ r w, 2 ≤ r → r ≤ q → w ≤ rowW q r → lam r w = mu r w) :
    defectF q n lam = defectF q n mu := by
  have hA : tableAlpha q n lam = tableAlpha q n mu := by
    unfold tableAlpha
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [h r (rowW q r) hr.1 hr.2 le_rfl,
      h r (q - r) hr.1 hr.2 (by unfold rowW; omega)]
  have hC : tableC q n lam = tableC q n mu := by
    unfold tableC
    congr 1
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [h r (q - r) hr.1 (by omega) (by unfold rowW; omega)]
  unfold defectF
  rw [hA, hC]

/-- Affine linearity of the defect along a convex combination of tables. -/
lemma defectF_affine {q n : ℕ} (a c : ℚ) (hac : a + c = 1)
    (b d lam : ℕ → ℕ → ℚ)
    (hrel : ∀ r w, 2 ≤ r → r ≤ q → w ≤ rowW q r →
      lam r w = a * b r w + c * d r w) :
    defectF q n lam = a * defectF q n b + c * defectF q n d := by
  have hA : tableAlpha q n lam =
      a * tableAlpha q n b + c * tableAlpha q n d := by
    unfold tableAlpha
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [hrel r (rowW q r) hr.1 hr.2 le_rfl,
      hrel r (q - r) hr.1 hr.2 (by unfold rowW; omega)]
    ring
  have hsumC : (∑ r ∈ Finset.Icc 2 (q - 1),
      (GeneralProfileBands.gB n r : ℚ) * lam r (q - r)) =
      a * (∑ r ∈ Finset.Icc 2 (q - 1),
        (GeneralProfileBands.gB n r : ℚ) * b r (q - r)) +
      c * (∑ r ∈ Finset.Icc 2 (q - 1),
        (GeneralProfileBands.gB n r : ℚ) * d r (q - r)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Icc] at hr
    rw [hrel r (q - r) hr.1 (by omega) (by unfold rowW; omega)]
    ring
  have hC : tableC q n lam = a * tableC q n b + c * tableC q n d := by
    unfold tableC
    rw [hsumC]
    linear_combination -(n : ℚ) * hac
  unfold defectF
  rw [hA, hC]
  linear_combination (Nat.choose (n + q - 3) (q - 1) : ℚ) * hac


/-- Peeling induction for a uniform Boolean upper bound on any affine table functional. -/
private lemma affineTable_le_aux (q : ℕ) (F : (ℕ → ℕ → ℚ) → ℚ) (M : ℚ)
    (hcong : ∀ {lam mu : ℕ → ℕ → ℚ},
      (∀ r w, 2 ≤ r → r ≤ q → w ≤ rowW q r → lam r w = mu r w) → F lam = F mu)
    (haffine : ∀ a c : ℚ, a + c = 1 → ∀ b d lam : ℕ → ℕ → ℚ,
      (∀ r w, 2 ≤ r → r ≤ q → w ≤ rowW q r →
        lam r w = a * b r w + c * d r w) →
      F lam = a * F b + c * F d)
    (hbool : ∀ b : ℕ → ℕ → ℚ, IsBoolStair q b → F b ≤ M) :
    ∀ K : ℕ, ∀ (T : Finset ℚ) (lam : ℕ → ℕ → ℚ),
      T.card = K → IsStairTable q lam →
      (∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
        0 < lam r w → lam r w ∈ T) →
      (∀ v ∈ T, 0 < v ∧ v ≤ 1) → F lam ≤ M := by
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro T lam hTcard hlam hmem hTpos
    classical
    by_cases hTempty : T = ∅
    · have hzero : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
          lam r w = 0 := by
        intro r w hr2 hrq hw1 hwW
        have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
        by_contra hne
        have hpos : 0 < lam r w := lt_of_le_of_ne hnonneg (Ne.symm hne)
        have hmemT := hmem r w hr2 hrq hw1 hwW hpos
        rw [hTempty] at hmemT
        exact (Finset.notMem_empty (lam r w)) hmemT
      let z : ℕ → ℕ → ℚ := fun _ _ => 0
      have hz : IsBoolStair q z := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;> simp [z]
      have hbound : F z ≤ M := hbool z hz
      have hF : F lam = F z := by
        apply hcong
        intro r w hr2 hrq hwW
        by_cases hw0 : w = 0
        · subst w
          rw [hlam.zero]
        · exact hzero r w hr2 hrq (by omega) hwW
      rwa [hF]
    · have hTne : T.Nonempty := Finset.ne_empty_iff_nonempty.mp hTempty
      let v := T.min' hTne
      have hv_mem : v ∈ T := Finset.min'_mem T hTne
      have hv_pos : 0 < v := (hTpos v hv_mem).1
      have hv_le1 : v ≤ 1 := (hTpos v hv_mem).2
      have hv_min : ∀ t ∈ T, v ≤ t := fun t ht => Finset.min'_le T t ht
      let b := thresh lam v
      have hb : IsBoolStair q b := thresh_isBoolStair hlam hv_pos
      have hbbound : F b ≤ M := hbool b hb
      by_cases hv1 : v = 1
      · have hlam_b : ∀ r w, 2 ≤ r → r ≤ q → w ≤ rowW q r →
            lam r w = b r w := by
          intro r w hr2 hrq hwW
          by_cases hw0 : w = 0
          · subst w
            rw [hlam.zero, hb.zero]
          · have hw1 : 1 ≤ w := by omega
            dsimp [b, thresh]
            have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
            have hle1 := hlam.le_one r w hr2 hrq hw1 hwW
            by_cases hpos : 0 < lam r w
            · have hmemT := hmem r w hr2 hrq hw1 hwW hpos
              have hvle := hv_min (lam r w) hmemT
              have hlam1 : lam r w = 1 := by
                have hge : (1 : ℚ) ≤ lam r w := by rwa [hv1] at hvle
                exact le_antisymm hle1 hge
              rw [hlam1]
              simp only [hv1, le_refl, ite_true]
            · have hlam0 : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
              rw [hlam0]
              have hnot : ¬ v ≤ (0 : ℚ) := not_le.mpr hv_pos
              simp only [hnot, ite_false]
        have hFeq : F lam = F b := hcong hlam_b
        rwa [hFeq]
      · have hv_lt1 : v < 1 := lt_of_le_of_ne hv_le1 hv1
        let den := 1 - v
        have hden_pos : 0 < den := by dsimp [den]; linarith
        let phi : ℚ → ℚ := fun t => (t - v) / den
        let T' : Finset ℚ := (T.erase v).image phi
        let lam' : ℕ → ℕ → ℚ :=
          fun r w => if 0 < lam r w then (lam r w - v) / den else 0
        have hT'pos : ∀ u ∈ T', 0 < u ∧ u ≤ 1 := by
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨t, ht, rfl⟩
          rw [Finset.mem_erase] at ht
          obtain ⟨hnev, htT⟩ := ht
          have htpos := (hTpos t htT).1
          have htle := (hTpos t htT).2
          have hvlt : v < t := lt_of_le_of_ne (hv_min t htT) (Ne.symm hnev)
          dsimp [phi]
          constructor
          · exact div_pos (by linarith) hden_pos
          · rw [div_le_one hden_pos]
            linarith
        have hmem' : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
            0 < lam' r w → lam' r w ∈ T' := by
          intro r w hr2 hrq hw1 hwW hpos'
          have hpos : 0 < lam r w := by
            by_contra hnot
            have hz : lam r w = 0 := le_antisymm (le_of_not_gt hnot)
              (hlam.nonneg r w hr2 hrq hw1 hwW)
            simp [lam', hz] at hpos'
          have hmemT := hmem r w hr2 hrq hw1 hwW hpos
          have hne : lam r w ≠ v := by
            intro heq
            have hval : lam' r w = 0 := by
              dsimp [lam']
              simp only [hpos, ite_true]
              rw [heq]
              simp
            rw [hval] at hpos'
            exact lt_irrefl 0 hpos'
          have hmemE : lam r w ∈ T.erase v := Finset.mem_erase.mpr ⟨hne, hmemT⟩
          refine Finset.mem_image.mpr ⟨lam r w, hmemE, ?_⟩
          dsimp [phi, lam']
          simp only [hpos, ite_true]
        have hlam' : IsStairTable q lam' := by
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro r
            dsimp [lam']
            rw [hlam.zero r]
            norm_num
          · intro r w hr2 hrq hw1 hwW
            have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
            dsimp [lam']
            by_cases hpos : 0 < lam r w
            · have hmemT := hmem r w hr2 hrq hw1 hwW hpos
              have hvle := hv_min (lam r w) hmemT
              have hval : (if 0 < lam r w then (lam r w - v) / den else 0) =
                  (lam r w - v) / den := by simp only [hpos, ite_true]
              rw [hval]
              exact div_nonneg (by linarith) (le_of_lt hden_pos)
            · have hz : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
              simp [hz]
          · intro r w hr2 hrq hw1 hwW
            have hle1 := hlam.le_one r w hr2 hrq hw1 hwW
            dsimp [lam']
            by_cases hpos : 0 < lam r w
            · have hval : (if 0 < lam r w then (lam r w - v) / den else 0) =
                  (lam r w - v) / den := by simp only [hpos, ite_true]
              rw [hval, div_le_one hden_pos]
              linarith
            · have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
              have hz : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
              simp [hz]
          · intro r w hr2 hrq hw1 hw2
            have hmono := hlam.wmono r w hr2 hrq hw1 hw2
            have hnonneg_w := hlam.nonneg r w hr2 hrq hw1 (by omega)
            have hxv : 0 < lam r w → v ≤ lam r w := by
              intro hpos
              exact hv_min (lam r w) (hmem r w hr2 hrq hw1 (by omega) hpos)
            have hyv : 0 < lam r (w + 1) → v ≤ lam r (w + 1) := by
              intro hpos
              exact hv_min (lam r (w + 1))
                (hmem r (w + 1) hr2 hrq (by omega) hw2 hpos)
            dsimp [lam']
            exact phi_mono hv_pos hv_lt1 hnonneg_w hmono hyv
          · intro r w hr3 hrq hw1 hwW
            have hr2 : 2 ≤ r := by omega
            have hmono := hlam.rmono r w hr3 hrq hw1 hwW
            have hnonneg_w := hlam.nonneg r w hr2 hrq hw1 hwW
            have hxv : 0 < lam r w → v ≤ lam r w := by
              intro hpos
              exact hv_min (lam r w) (hmem r w hr2 hrq hw1 hwW hpos)
            have hyv : 0 < lam (r - 1) w → v ≤ lam (r - 1) w := by
              intro hpos
              exact hv_min (lam (r - 1) w)
                (hmem (r - 1) w (by omega) (by omega) hw1
                  (by unfold rowW at hwW ⊢; omega) hpos)
            dsimp [lam']
            exact phi_mono hv_pos hv_lt1 hnonneg_w hmono hyv
        have hT'card_lt : T'.card < K := by
          have hle : T'.card ≤ (T.erase v).card := Finset.card_image_le
          have herase : (T.erase v).card = T.card - 1 := Finset.card_erase_of_mem hv_mem
          have hTposcard : 1 ≤ T.card := Finset.card_pos.mpr ⟨v, hv_mem⟩
          omega
        have hlam'_bound : F lam' ≤ M :=
          ih T'.card hT'card_lt T' lam' rfl hlam' hmem' hT'pos
        have hrel : ∀ r w, 2 ≤ r → r ≤ q → w ≤ rowW q r →
            lam r w = v * b r w + (1 - v) * lam' r w := by
          intro r w hr2 hrq hwW
          by_cases hw0 : w = 0
          · subst w
            simp [hlam.zero, hb.zero, hlam'.zero]
          · have hw1 : 1 ≤ w := by omega
            have hnonneg := hlam.nonneg r w hr2 hrq hw1 hwW
            by_cases hpos : 0 < lam r w
            · have hmemT := hmem r w hr2 hrq hw1 hwW hpos
              have hvle := hv_min (lam r w) hmemT
              dsimp [b, thresh, lam']
              have hb1 : (if v ≤ lam r w then (1 : ℚ) else 0) = 1 := by
                simp only [hvle, ite_true]
              have hl1 : (if 0 < lam r w then (lam r w - v) / den else 0) =
                  (lam r w - v) / den := by simp only [hpos, ite_true]
              rw [hb1, hl1]
              have hden_ne : (1 : ℚ) - v ≠ 0 := by linarith
              field_simp [hden_ne]
              ring
            · have hz : lam r w = 0 := le_antisymm (le_of_not_gt hpos) hnonneg
              dsimp [b, thresh, lam']
              have hnot : ¬ v ≤ lam r w := by rw [hz]; exact not_le.mpr hv_pos
              have hnotpos : ¬ 0 < lam r w := hpos
              simp only [hnot, hnotpos, ite_false]
              rw [hz]
              ring
        have haffine : F lam =
            v * F b + (1 - v) * F lam' :=
          haffine v (1 - v) (by ring) b lam' lam hrel
        rw [haffine]
        have hv0 : 0 ≤ v := le_of_lt hv_pos
        have h1v0 : 0 ≤ 1 - v := by linarith
        have h1 := mul_le_mul_of_nonneg_left hbbound hv0
        have h2 := mul_le_mul_of_nonneg_left hlam'_bound h1v0
        have hcomb := add_le_add h1 h2
        have hright : v * M + (1 - v) * M = M := by ring
        rwa [hright] at hcomb

/-- A uniform Boolean bound lifts to every real staircase for any functional
with the staircase congruence and convex-linearity properties. -/
theorem affineTable_le_of_boolean (q : ℕ) (F : (ℕ → ℕ → ℚ) → ℚ) (M : ℚ)
    (hcong : ∀ {lam mu : ℕ → ℕ → ℚ},
      (∀ r w, 2 ≤ r → r ≤ q → w ≤ rowW q r → lam r w = mu r w) → F lam = F mu)
    (haffine : ∀ a c : ℚ, a + c = 1 → ∀ b d lam : ℕ → ℕ → ℚ,
      (∀ r w, 2 ≤ r → r ≤ q → w ≤ rowW q r →
        lam r w = a * b r w + c * d r w) →
      F lam = a * F b + c * F d)
    (hbool : ∀ b : ℕ → ℕ → ℚ, IsBoolStair q b → F b ≤ M)
    (lam : ℕ → ℕ → ℚ) (hlam : IsStairTable q lam) : F lam ≤ M := by
  classical
  let S : Finset (ℕ × ℕ) :=
    (Finset.Icc 2 q ×ˢ Finset.Icc 1 q).filter
      (fun p => p.2 ≤ rowW q p.1 ∧ 0 < lam p.1 p.2)
  let T : Finset ℚ := S.image (fun p => lam p.1 p.2)
  have hmem : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ rowW q r →
      0 < lam r w → lam r w ∈ T := by
    intro r w hr2 hrq hw1 hwW hpos
    apply Finset.mem_image.mpr
    refine ⟨(r, w), ?_, rfl⟩
    rw [Finset.mem_filter]
    constructor
    · rw [Finset.mem_product]
      constructor
      · exact Finset.mem_Icc.mpr ⟨hr2, hrq⟩
      · exact Finset.mem_Icc.mpr ⟨hw1, by
          have hrowq : rowW q r ≤ q := by unfold rowW; omega
          exact le_trans hwW hrowq⟩
    · exact ⟨hwW, hpos⟩
  have hTpos : ∀ u ∈ T, 0 < u ∧ u ≤ 1 := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    obtain ⟨hpair, hwle, hpos⟩ := hp
    rw [Finset.mem_product] at hpair
    obtain ⟨hrI, hwI⟩ := hpair
    rw [Finset.mem_Icc] at hrI hwI
    refine ⟨hpos, ?_⟩
    exact hlam.le_one p.1 p.2 hrI.1 hrI.2 hwI.1 hwle
  exact affineTable_le_aux q F M hcong haffine hbool T.card T lam rfl hlam hmem hTpos

/-- Specialization of the affine threshold lift to the defect functional. -/
theorem defectF_le_of_boolean (q n : ℕ) (M : ℚ)
    (hbool : ∀ b : ℕ → ℕ → ℚ, IsBoolStair q b → defectF q n b ≤ M)
    (lam : ℕ → ℕ → ℚ) (hlam : IsStairTable q lam) : defectF q n lam ≤ M := by
  exact affineTable_le_of_boolean q (defectF q n) M
    (fun h => defectF_congr h)
    (fun a c hac b d lam hrel => defectF_affine a c hac b d lam hrel)
    hbool lam hlam

/-- Exact A/B/C classification of the defect on a Boolean staircase: with no
B-row it is at most `noBDefect`; otherwise a unique B-row index `k` gives
exactly `boolDefect q n k`. -/
theorem defectF_bool_cases {q n : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n)
    (b : ℕ → ℕ → ℚ) (hb : IsBoolStair q b) :
    defectF q n b ≤ (noBDefect q n : ℚ) ∨
      ∃ k ∈ Finset.Icc 2 q, defectF q n b = (boolDefect q n k : ℚ) ∧
        b k (rowW q k) = 1 ∧ b k (q - k) = 0 := by
  classical
  obtain ⟨t, ht⟩ := exists_bool_cutoffs hb
  by_cases hB : ∃ r, 2 ≤ r ∧ r ≤ q ∧ t r = 1
  · right
    obtain ⟨r, hr2, hrq, htr⟩ := hB
    have hstep : ∀ r, 3 ≤ r → r ≤ q → 1 ≤ t r → t r + 1 ≤ t (r - 1) := by
      intro r hr3 hrq' hpos
      exact bool_cutoff_step hb ht hr3 hrq' hpos
    obtain ⟨k, hk1, hkq, hkpos, hklow⟩ := cutoff_class q (by omega) t hstep
    have hrk : r ≤ k := (hkpos r hr2 hrq).mp (by omega)
    have hre : r = k := by
      by_contra hne
      have hrlt : r < k := by omega
      have hlow := hklow r hr2 hrk
      omega
    subst r
    have hk2 : 2 ≤ k := hr2
    have hbefore : ∀ s, 2 ≤ s → s ≤ q → s < k → 2 ≤ t s := by
      intro s hs2 hsq hsk
      have hlow := hklow s hs2 (by omega)
      omega
    have hafter : ∀ s, 2 ≤ s → s ≤ q → k < s → t s = 0 := by
      intro s hs2 hsq hks
      have hnot : ¬ 1 ≤ t s := by
        intro hpos
        have hle := (hkpos s hs2 hsq).mp hpos
        omega
      omega
    have halpha : tableAlpha q n b = (GeneralProfileBands.gB n k : ℚ) := by
      unfold tableAlpha
      rw [Finset.sum_eq_single k]
      · rw [bool_top_of_cutoff hb ht hk2 hkq,
          bool_penult_of_cutoff hb ht hk2 hkq, htr]
        norm_num
      · intro s hs hsk
        rw [Finset.mem_Icc] at hs
        rw [bool_top_of_cutoff hb ht hs.1 hs.2,
          bool_penult_of_cutoff hb ht hs.1 hs.2]
        by_cases hslt : s < k
        · have hs2 := hbefore s hs.1 hs.2 hslt
          simp [hs2, show 1 ≤ t s by omega]
        · have hks : k < s := by omega
          have hs0 := hafter s hs.1 hs.2 hks
          simp [hs0]
      · intro hkmem
        exact (hkmem (Finset.mem_Icc.mpr ⟨hk2, hkq⟩)).elim
    have hsum : (∑ r ∈ Finset.Icc 2 (q - 1),
        (GeneralProfileBands.gB n r : ℚ) * b r (q - r)) =
        ∑ r ∈ Finset.Icc 2 (k - 1), (GeneralProfileBands.gB n r : ℚ) := by
      have hterm : ∀ r ∈ Finset.Icc 2 (q - 1),
          (GeneralProfileBands.gB n r : ℚ) * b r (q - r) =
            if r < k then (GeneralProfileBands.gB n r : ℚ) else 0 := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        rw [bool_penult_of_cutoff hb ht hr.1 (by omega)]
        by_cases hrk : r < k
        · have hr2t := hbefore r hr.1 (by omega) hrk
          simp [hrk, hr2t]
        · have hkr : k ≤ r := by omega
          by_cases hkeq : r = k
          · subst r
            simp [htr]
          · have hkr' : k < r := by omega
            have hr0 := hafter r hr.1 (by omega) hkr'
            simp [hrk, hr0]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    have hC : tableC q n b = U n (k - 1) := by
      unfold tableC
      rw [hsum]
      simp only [GeneralProfileBands.gB_cast_eq_B]
      by_cases hk2eq : k = 2
      · subst k
        simp [U]
      · have hk3 : 3 ≤ k := by omega
        have hhock := sum_B_Icc_two n (k - 1) hn (by omega)
        rw [hhock]
        ring
    refine ⟨k, Finset.mem_Icc.mpr ⟨hk2, hkq⟩, ?_, ?_, ?_⟩
    · unfold defectF boolDefect
      rw [halpha]
      unfold U at hC
      rw [hC]
      have harg : n + (k - 1) - 1 = n + k - 2 := by omega
      rw [harg]
      unfold GeneralProfileBands.gB
      push_cast
      ring
    · rw [bool_top_of_cutoff hb ht hk2 hkq, htr]
      norm_num
    · rw [bool_penult_of_cutoff hb ht hk2 hkq, htr]
      norm_num
  · left
    have hzero : tableAlpha q n b = 0 := by
      unfold tableAlpha
      apply Finset.sum_eq_zero
      intro r hr
      rw [Finset.mem_Icc] at hr
      rw [bool_top_of_cutoff hb ht hr.1 hr.2,
        bool_penult_of_cutoff hb ht hr.1 hr.2]
      by_cases ht0 : t r = 0
      · simp [ht0]
      · have ht2 : 2 ≤ t r := by
          by_contra hnot
          have ht1 : t r = 1 := by omega
          exact hB ⟨r, hr.1, hr.2, ht1⟩
        simp [ht2, show 1 ≤ t r by omega]
    have hCge : (n : ℚ) ≤ tableC q n b := by
      unfold tableC
      have hsum0 : 0 ≤ ∑ r ∈ Finset.Icc 2 (q - 1),
          (GeneralProfileBands.gB n r : ℚ) * b r (q - r) := by
        apply Finset.sum_nonneg
        intro r hr
        rw [Finset.mem_Icc] at hr
        rw [bool_penult_of_cutoff hb ht hr.1 (by omega)]
        split_ifs <;> positivity
      linarith
    have hn1 : (0 : ℚ) ≤ (n : ℚ) - 1 := by
      have : (1 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hmul := mul_le_mul_of_nonneg_left hCge hn1
    unfold defectF noBDefect
    rw [hzero]
    push_cast
    linarith

/-- At `n = 7`, every Boolean B-row value is at most `Slack_12(7)`. -/
theorem boolDefect_12_7_le (k : ℕ) (hk : k ∈ Finset.Icc 2 12) :
    boolDefect 12 7 k ≤ slack12 7 := by
  rw [Finset.mem_Icc] at hk
  rcases hk with ⟨hk2, hk12⟩
  rw [slack12_7]
  interval_cases k <;> norm_num [boolDefect, Nat.choose]

/-- The no-B-row value at `n = 7` is also below the Slack bound. -/
theorem noBDefect_12_7_le : noBDefect 12 7 ≤ slack12 7 := by
  rw [slack12_7]
  norm_num [noBDefect, Nat.choose]

/-- At `n = 8`, every Boolean B-row value is at most `Slack_12(8)`. -/
theorem boolDefect_12_8_le (k : ℕ) (hk : k ∈ Finset.Icc 2 12) :
    boolDefect 12 8 k ≤ slack12 8 := by
  rw [Finset.mem_Icc] at hk
  rcases hk with ⟨hk2, hk12⟩
  rw [slack12_8]
  interval_cases k <;> norm_num [boolDefect, Nat.choose]

/-- The no-B-row value at `n = 8` is also below the Slack bound. -/
theorem noBDefect_12_8_le : noBDefect 12 8 ≤ slack12 8 := by
  rw [slack12_8]
  norm_num [noBDefect, Nat.choose]

/-- At `n = 9`, every Boolean B-row value is at most `Slack_12(9)`. -/
theorem boolDefect_12_9_le (k : ℕ) (hk : k ∈ Finset.Icc 2 12) :
    boolDefect 12 9 k ≤ slack12 9 := by
  rw [Finset.mem_Icc] at hk
  rcases hk with ⟨hk2, hk12⟩
  rw [slack12_9]
  interval_cases k <;> norm_num [boolDefect, Nat.choose]

/-- The no-B-row value at `n = 9` is also below the Slack bound. -/
theorem noBDefect_12_9_le : noBDefect 12 9 ≤ slack12 9 := by
  rw [slack12_9]
  norm_num [noBDefect, Nat.choose]

/-- At `n = 10`, every Boolean B-row value is at most `Slack_12(10)`. -/
theorem boolDefect_12_10_le (k : ℕ) (hk : k ∈ Finset.Icc 2 12) :
    boolDefect 12 10 k ≤ slack12 10 := by
  rw [Finset.mem_Icc] at hk
  rcases hk with ⟨hk2, hk12⟩
  rw [slack12_10]
  interval_cases k <;> norm_num [boolDefect, Nat.choose]

/-- The no-B-row value at `n = 10` is also below the Slack bound. -/
theorem noBDefect_12_10_le : noBDefect 12 10 ≤ slack12 10 := by
  rw [slack12_10]
  norm_num [noBDefect, Nat.choose]


/-- Uniform Boolean Slack bound at depth twelve for `7 ≤ n ≤ 10`. -/
theorem boolean_defectF_le_slack12 {n : ℕ}
    (hn : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10)
    (b : ℕ → ℕ → ℚ) (hb : IsBoolStair 12 b) :
    defectF 12 n b ≤ (slack12 n : ℚ) := by
  have hnoZ : noBDefect 12 n ≤ slack12 n := by
    rcases hn with rfl | rfl | rfl | rfl
    · exact noBDefect_12_7_le
    · exact noBDefect_12_8_le
    · exact noBDefect_12_9_le
    · exact noBDefect_12_10_le
  have htermZ : ∀ k ∈ Finset.Icc 2 12, boolDefect 12 n k ≤ slack12 n := by
    intro k hk
    rcases hn with rfl | rfl | rfl | rfl
    · exact boolDefect_12_7_le k hk
    · exact boolDefect_12_8_le k hk
    · exact boolDefect_12_9_le k hk
    · exact boolDefect_12_10_le k hk
  have hn2 : 2 ≤ n := by omega
  rcases defectF_bool_cases (q := 12) (n := n) (by norm_num) hn2 b hb with hno | hB
  · exact le_trans hno (by exact_mod_cast hnoZ)
  · obtain ⟨k, hk, hval, htop, hpen⟩ := hB
    rw [hval]
    exact_mod_cast htermZ k hk

/-- The real-table Slack bound at depth twelve for `7 ≤ n ≤ 10`. -/
theorem real_defectF_le_slack12 {n : ℕ}
    (hn : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10)
    (lam : ℕ → ℕ → ℚ) (hlam : IsStairTable 12 lam) :
    defectF 12 n lam ≤ (slack12 n : ℚ) := by
  exact defectF_le_of_boolean 12 n (slack12 n : ℚ)
    (fun b hb => boolean_defectF_le_slack12 hn b hb) lam hlam

/-- **Lemma `lem:slack12`, unconditional range `7 ≤ n ≤ 10`**: the
truncation defect is at least `-Slack_12(n)`. -/
theorem lem_slack12_7_to_10 (S : NS) (hq : S.q = 12) (_hp11 : S.p 11 = 0)
    {n : ℕ} (hn : S.Pleft.card = n)
    (hnrange : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10) :
    -slack12 n ≤ GeneralTruncation.truncDefect S := by
  subst n
  apply truncDefect_ge_neg_of_defectF_le S (slack12 S.Pleft.card)
    (by omega) (by omega)
  rw [hq]
  have hlam := Paper8.isStairTable_gLam S (by omega : 4 ≤ S.q)
    (by omega : 2 ≤ S.Pleft.card)
  rw [hq] at hlam
  exact real_defectF_le_slack12 hnrange (GeneralProfileBands.gLam S) hlam

/-- Depth-twelve strictness propagates from depth eleven through the exact
gap recurrence, throughout the unconditional Slack range `7 ≤ n ≤ 10`. -/
theorem strict_q12_of_strict_q11 (S : NS) (hq : S.q = 12) (hp11 : S.p 11 = 0)
    {n : ℕ} (hn : S.Pleft.card = n) (hn7 : 7 ≤ n) (hn10 : n ≤ 10)
    (h11 : ∀ T : NS, T.q = 11 → 7 ≤ T.Pleft.card → T.Pleft.card ≤ 11 →
      Bq 11 T.Pleft.card + 1 ≤ T.W0) :
    Bq 12 n + 1 ≤ S.W0 := by
  have hq4 : 4 ≤ S.q := by omega
  have hplast : S.p (S.q - 1) = 0 := by simpa [hq] using hp11
  let T := GeneralTruncation.truncNS S hq4
  have hTq : T.q = 11 := by
    dsimp [T]
    rw [GeneralTruncation.truncNS_q S hq4, hq]
  have hTP : T.Pleft.card = n := by
    dsimp [T]
    rw [GeneralTruncation.truncNS_Pleft S hq4 hplast, hn]
  have hTbound := h11 T hTq (by omega) (by omega)
  rw [hTP] at hTbound
  have hnrange : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  have hR := lem_slack12_7_to_10 S hq hp11 hn hnrange
  have hrec : GeneralTruncation.gapG S =
      GeneralTruncation.gapG T + GeneralTruncation.truncDefect S := by
    simpa [T] using GeneralTruncation.truncNS_gap_rec S (by omega : 5 ≤ S.q) hplast
  unfold GeneralTruncation.gapG at hrec
  simp only [hTq, hTP, hq, hn, truncPhi_eq_final] at hrec
  unfold slack12 profileDelta at hR
  linarith

/-- The exceptional large Boolean value at depth twelve and `n = 11`. -/
theorem boolDefect_12_11_10 : boolDefect 12 11 10 = 16796 := by
  norm_num [boolDefect, Nat.choose]

/-- The B-row eleven value at depth twelve and `n = 11` vanishes. -/
theorem boolDefect_12_11_11 : boolDefect 12 11 11 = 0 := by
  norm_num [boolDefect, Nat.choose]

/-- Every other Boolean B-row value at `n = 11` is at most `-22100`. -/
theorem boolDefect_12_11_le_neg_of_ne (k : ℕ) (hk : k ∈ Finset.Icc 2 12)
    (hk10 : k ≠ 10) (hk11 : k ≠ 11) : boolDefect 12 11 k ≤ -22100 := by
  rw [Finset.mem_Icc] at hk
  rcases hk with ⟨hk2, hk12⟩
  interval_cases k <;> norm_num [boolDefect, Nat.choose] at *

/-- The no-B-row value at `n = 11` is below the same negative bound. -/
theorem noBDefect_12_11_le_neg : noBDefect 12 11 ≤ -22100 := by
  norm_num [noBDefect, Nat.choose]

/-- The first vertex value `LB_2(k,s)` in `lem:toplayermargin`. -/
noncomputable def topLB2 (q k s : ℕ) : ℤ :=
  Bq q k - (k : ℤ) * ((k : ℤ) - 1) +
    (s : ℤ) * ((s : ℤ) + 2 - (k : ℤ))

/-- The second vertex value `LB_(q-2)(k,s)` in `lem:toplayermargin`. -/
noncomputable def topLBLast (q k s : ℕ) : ℤ :=
  Bq q k - (k : ℤ) * ((q : ℤ) - 3) * ((k : ℤ) - 1) +
    (s : ℤ) * (3 * (k : ℤ) - 2 + (s : ℤ))

/-- The exact minimum margins over `1 ≤ s ≤ n-1`, for `q = 11,12` and
`7 ≤ n ≤ 11`, with zero outside that finite table. -/
def topMarginTarget (q n : ℕ) : ℤ :=
  match q, n with
  | 11, 7 => 5757
  | 11, 8 => 12524
  | 11, 9 => 25281
  | 11, 10 => 48032
  | 11, 11 => 86904
  | 12, 7 => 9731
  | 12, 8 => 22492
  | 12, 9 => 48105
  | 12, 10 => 96580
  | 12, 11 => 183933
  | _, _ => 0

/-- Exact finite evaluation of the top-layer margins used in
`thm:strictq1112`. -/
theorem topLayer_margin_lower {q n k s : ℕ}
    (hq : q = 11 ∨ q = 12) (hn7 : 7 ≤ n) (hn11 : n ≤ 11)
    (hsum : k + s = n) (hk : 1 ≤ k) (hs : 1 ≤ s) :
    topMarginTarget q n ≤ min (topLB2 q k s) (topLBLast q k s) - Bq q n := by
  have hn : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 := by omega
  have hk' : k = n - s := by omega
  rcases hq with rfl | rfl
  · have hBn : Bq 11 n = Bq11Table n := Bq11_eq_table (by omega) hn11
    rw [hBn]
    rcases hn with rfl | rfl | rfl | rfl | rfl
    all_goals
      have hsle : s ≤ 10 := by omega
      interval_cases s <;>
        (norm_num at hk'
         subst k
         norm_num [topLB2, topLBLast, topMarginTarget,
           Bq11_eq_table (by omega) (by omega), Bq11Table])
  · have hBn : Bq 12 n = Bq12Table n := Bq12_eq_table (by omega) hn11
    rw [hBn]
    rcases hn with rfl | rfl | rfl | rfl | rfl
    all_goals
      have hsle : s ≤ 10 := by omega
      interval_cases s <;>
        (norm_num at hk'
         subst k
         norm_num [topLB2, topLBLast, topMarginTarget,
           Bq12_eq_table (by omega) (by omega), Bq12Table])


/-- The profile `(4,6,0,...)` from `prop:profile460`. -/
def IsProfile460NS (S : NS) : Prop :=
  S.p 1 = 4 ∧ S.p 2 = 6 ∧ ∀ j, 3 ≤ j → S.p j = 0

/-- Every semigroup with profile `(4,6,0,...)` has `n = |P ∩ L| = 10`. -/
lemma Pleft_card_eq_10_of_profile460 (S : NS) (hq : 3 ≤ S.q)
    (hp : IsProfile460NS S) : S.Pleft.card = 10 := by
  rcases hp with ⟨hp1, hp2, hp0⟩
  rw [GeneralProfileBands.Pleft_card_eq_sum_p S (by omega : 2 ≤ S.q)]
  have hset : Finset.Icc 1 (S.q - 1) = {1, 2} ∪ Finset.Icc 3 (S.q - 1) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  have hdisj : Disjoint ({1, 2} : Finset ℕ) (Finset.Icc 3 (S.q - 1)) := by
    rw [Finset.disjoint_left]
    intro j hj1 hj3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj1
    rw [Finset.mem_Icc] at hj3
    omega
  rw [hset, Finset.sum_union hdisj]
  have hz : (∑ j ∈ Finset.Icc 3 (S.q - 1), S.p j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact hp0 j (Finset.mem_Icc.mp hj).1
  rw [hz]
  simp [hp1, hp2]

/-- The ten positive cell-`[0,0]` margins `L_11,...,L_20`. -/
def profile460Margin (q : ℕ) : ℚ :=
  match q with
  | 11 => 13715706 / 221
  | 12 => 2055984 / 17
  | 13 => 945755002 / 4199
  | 14 => 296966366 / 741
  | 15 => 511761710 / 741
  | 16 => 1112116411 / 969
  | 17 => 41363418691 / 22287
  | 18 => 2831101568 / 969
  | 19 => 33464935422 / 7429
  | 20 => 1968316734404 / 289731
  | _ => 0

/-- Every listed cell-`[0,0]` margin is strictly positive. -/
theorem profile460Margin_pos {q : ℕ} (hq11 : 11 ≤ q) (hq20 : q ≤ 20) :
    0 < profile460Margin q := by
  interval_cases q <;> norm_num [profile460Margin]


/-! ## Finite cell-free LP data -/

/-- A finite multiplicity type: `τ u` counts summands of level `u+1`. -/
abbrev Tau := Fin 10 → Fin 13

/-- Total size `r(τ)` of a type. -/
def tauR (τ : Tau) : ℕ := ∑ u : Fin 10, (τ u : ℕ)

/-- Weighted level sum `Sτ = ∑ (u+1)τu`. -/
def tauS (τ : Tau) : ℕ := ∑ u : Fin 10, (u.1 + 1) * (τ u : ℕ)

/-- Number of level-one summands in a type. -/
def tauN1 (τ : Tau) : ℕ := (τ 0 : ℕ)

/-- The total profile size `n = ∑ p_u`. -/
def profileSum (p : Fin 10 → ℕ) : ℕ := ∑ u : Fin 10, p u

/-- The ten-entry profile obtained from a numerical semigroup. -/
def pOf (S : NS) : Fin 10 → ℕ := fun u => S.p (u.1 + 1)

/-- Profile side conditions for the uniform depth-eleven/twelve model. -/
def IsFreeProfile (q : ℕ) (p : Fin 10 → ℕ) : Prop :=
  (q = 11 ∨ q = 12) ∧ 1 ≤ p 0 ∧ (q = 11 → p 9 = 0)

/-- The number of available non-multiplicity primitives at level `u+1`. -/
def bOf (p : Fin 10 → ℕ) (u : Fin 10) : ℕ :=
  if u.1 = 0 then p 0 - 1 else p u

/-- Admissible types have size `2,…,q` and support in nonempty levels. -/
def IsType (q : ℕ) (p : Fin 10 → ℕ) (τ : Tau) : Prop :=
  2 ≤ tauR τ ∧ tauR τ ≤ q ∧
    ∀ u : Fin 10, 0 < (τ u : ℕ) → 0 < bOf p u

/-- Symmetric-power capacity of a type. -/
def cap (p : Fin 10 → ℕ) (τ : Tau) : ℕ :=
  ∏ u : Fin 10, if (τ u : ℕ) = 0 then 1 else
    Nat.choose (bOf p u + (τ u : ℕ) - 1) (τ u : ℕ)

/-- The integer correction `c₁ = n₁+1-r`. -/
def c1 (τ : Tau) : ℤ := (tauN1 τ : ℤ) + 1 - (tauR τ : ℤ)

/-- Lower endpoint `max(r,Sτ+min(0,c₁),2)` of the free window. -/
def lo (τ : Tau) : ℤ :=
  max (max (tauR τ : ℤ) ((tauS τ : ℤ) + min 0 (c1 τ))) 2

/-- Upper endpoint `min(q,Sτ+r-1)` of the free window. -/
def hi (q : ℕ) (τ : Tau) : ℤ :=
  min (q : ℤ) ((tauS τ : ℤ) + (tauR τ : ℤ) - 1)

/-- Membership of a natural level in the free window. -/
def levelOK (q : ℕ) (τ : Tau) (j : ℕ) : Prop :=
  lo τ ≤ (j : ℤ) ∧ (j : ℤ) ≤ hi q τ

/-- The profile weight `Lₚ = ∑ u·p_{u+1}`. -/
def Lp (p : Fin 10 → ℕ) : ℕ := ∑ u : Fin 10, u.1 * p u

/-- Exact-`r` counts at level `j`, restricted to supported window variables. -/
def beta (q : ℕ) (p : Fin 10 → ℕ) (x : Tau → ℕ → ℕ) (j r : ℕ) : ℕ := by
  classical
  exact ∑ τ : Tau, if IsType q p τ ∧ tauR τ = r ∧ levelOK q τ j then x τ j else 0

/-- Degree-one condensed band `h₁^(w)`. -/
def h1 (q : ℕ) (p : Fin 10 → ℕ) (w : ℕ) : ℕ :=
  (∑ u : Fin 10, if u.1 + 1 ≤ min w (q - 1) then p u else 0) - 1

/-- Condensed band `hᵣ^(w)`, including the degree-one case. -/
def hbar (q : ℕ) (p : Fin 10 → ℕ) (x : Tau → ℕ → ℕ) (r w : ℕ) : ℕ :=
  if r = 1 then h1 q p w else
    ∑ j ∈ Finset.Icc r (min q (r + w - 1)), beta q p x j r

/-- The integer cell-free objective `L₀`. -/
def L0 (q : ℕ) (p : Fin 10 → ℕ) (x : Tau → ℕ → ℕ) : ℤ :=
  Paper6Corrected.Kq q (profileSum p) - (profileSum p : ℤ) * (Lp p : ℤ) +
    ∑ τ : Tau, ∑ j ∈ Finset.Icc 2 q,
      ((profileSum p : ℤ) * ((q : ℤ) - (j : ℤ)) - (q : ℤ)) * (x τ j : ℤ)

/-- **Finite cell-free feasibility.**  Every clause is arithmetic over the
finite type `Tau` and natural-valued variables; no semigroup occurs. -/
def FreeFeasible (q : ℕ) (p : Fin 10 → ℕ) (x : Tau → ℕ → ℕ) : Prop :=
  IsFreeProfile q p ∧
  (∀ τ j, ¬ (IsType q p τ ∧ levelOK q τ j) → x τ j = 0) ∧
  (∀ τ, IsType q p τ →
    (∑ j ∈ Finset.range (q + 1), x τ j) ≤ cap p τ) ∧
  (∀ r ∈ Finset.Icc 2 q,
    (∑ j ∈ Finset.range (q + 1), beta q p x j r) ≤
      Nat.choose (profileSum p + r - 2) r) ∧
  (∀ r ∈ Finset.Icc 2 q, ∀ w ∈ Finset.Icc 1 (q + 1 - r),
    r * hbar q p x r w ≤ (h1 q p w + r - 1) * hbar q p x (r - 1) w)

/-- **Certificate-strength cell-free feasibility.**  It extends the public
predicate with every Macaulay row `1≤w≤q`; these are the rows used by the
exact dual certificates. -/
def FreeFeasibleAll (q : ℕ) (p : Fin 10 → ℕ) (x : Tau → ℕ → ℕ) : Prop :=
  IsFreeProfile q p ∧
  (∀ τ j, ¬ (IsType q p τ ∧ levelOK q τ j) → x τ j = 0) ∧
  (∀ τ, IsType q p τ →
    (∑ j ∈ Finset.range (q + 1), x τ j) ≤ cap p τ) ∧
  (∀ r ∈ Finset.Icc 2 q,
    (∑ j ∈ Finset.range (q + 1), beta q p x j r) ≤
      Nat.choose (profileSum p + r - 2) r) ∧
  (∀ r ∈ Finset.Icc 2 q, ∀ w ∈ Finset.Icc 1 q,
    r * hbar q p x r w ≤ (h1 q p w + r - 1) * hbar q p x (r - 1) w)

/-- The all-width predicate implies the shorter public predicate. -/
lemma freeFeasible_of_all {q : ℕ} {p : Fin 10 → ℕ} {x : Tau → ℕ → ℕ}
    (h : FreeFeasibleAll q p x) : FreeFeasible q p x := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  intro r hr w hw
  apply h.2.2.2.2 r hr w
  rw [Finset.mem_Icc] at hr hw ⊢
  omega

/-- Multiplicity types with entries below `N`; levels `0,…,9` encode
primitive levels `1,…,10`.  Instantiating `N=13` covers depths eleven and
twelve, while `N=25` covers the `(4,6)` proposition through depth 24. -/
abbrev TauN (N : ℕ) := Fin 10 → Fin N

/-- The total multiplicity `r(τ)=∑_u τ_u`. -/
def tauRN {N : ℕ} (τ : TauN N) : ℕ := ∑ u : Fin 10, (τ u : ℕ)

/-- The level sum `Sτ=∑_u (u+1)τ_u`. -/
def tauSN {N : ℕ} (τ : TauN N) : ℕ :=
  ∑ u : Fin 10, (u.1 + 1) * (τ u : ℕ)

/-- The number `n₁(τ)` of level-one summands. -/
def tauN1N {N : ℕ} (τ : TauN N) : ℕ := (τ 0 : ℕ)

/-- The integer correction `c₁=n₁(τ)+1-r(τ)`. -/
def c1N {N : ℕ} (τ : TauN N) : ℤ :=
  (tauN1N τ : ℤ) + 1 - (tauRN τ : ℤ)

/-- The profile weight `L_p=∑_{u=0}^9 u·p_{u+1}`. -/
def profileLp (p : Fin 10 → ℕ) : ℕ := ∑ u : Fin 10, u.1 * p u

/-- A type has size between two and `q` and is supported where `bᵤ>0`. -/
def IsTypeN (q : ℕ) {N : ℕ} (p : Fin 10 → ℕ) (τ : TauN N) : Prop :=
  2 ≤ tauRN τ ∧ tauRN τ ≤ q ∧
    ∀ u : Fin 10, 0 < (τ u : ℕ) → 0 < bOf p u

/-- The multiset capacity
`capN p τ=∏ᵤ C(bᵤ+τᵤ-1,τᵤ)`, with empty factors equal to one. -/
def capN {N : ℕ} (p : Fin 10 → ℕ) (τ : TauN N) : ℕ :=
  ∏ u : Fin 10, if (τ u : ℕ) = 0 then 1
    else Nat.choose (bOf p u + (τ u : ℕ) - 1) (τ u : ℕ)

/-- The cell-free lower endpoint
`max(r,Sτ+min(0,c₁),2)`, written over `ℤ` to preserve negative `c₁`. -/
def freeLo {N : ℕ} (τ : TauN N) : ℤ :=
  max (max (tauRN τ : ℤ) ((tauSN τ : ℤ) + min 0 (c1N τ))) 2

/-- The common upper endpoint `min(q,Sτ+r-1)`. -/
def typeHi (q : ℕ) {N : ℕ} (τ : TauN N) : ℤ :=
  min (q : ℤ) ((tauSN τ : ℤ) + (tauRN τ : ℤ) - 1)

/-- Membership in the cell-free window of a type. -/
def FreeLevelOK (q : ℕ) {N : ℕ} (τ : TauN N) (j : ℕ) : Prop :=
  freeLo τ ≤ (j : ℤ) ∧ (j : ℤ) ≤ typeHi q τ

/-- The stratum count at level `j` and degree `r`, including only variables
in their type's cell-free window. -/
def freeBeta (q : ℕ) {N : ℕ} (p : Fin 10 → ℕ) (x : TauN N → ℕ → ℕ)
    (j r : ℕ) : ℕ := by
  classical
  exact ∑ τ : TauN N,
    if IsTypeN q p τ ∧ tauRN τ = r ∧ FreeLevelOK q τ j then x τ j else 0

/-- The degree-one band `h₁^(w)=∑_{j≤min(w,q-1)}p_j-1`. -/
def bandOne (q : ℕ) (p : Fin 10 → ℕ) (w : ℕ) : ℕ :=
  (∑ u : Fin 10, if u.1 + 1 ≤ min w (q - 1) then p u else 0) - 1

/-- The band `h_r^(w)` associated with a cell-free vector, with the
degree-one case included for the condensed Macaulay inequalities. -/
def freeBand (q : ℕ) {N : ℕ} (p : Fin 10 → ℕ) (x : TauN N → ℕ → ℕ)
    (r w : ℕ) : ℕ :=
  if r = 1 then bandOne q p w
  else ∑ j ∈ Finset.Icc r (min q (r + w - 1)), freeBeta q p x j r

/-- The integer cell-free objective
`K_q(n)-nL_p+∑_{τ,j}(n(q-j)-q)x_{τ,j}`. -/
def L0N (q : ℕ) {N : ℕ} (p : Fin 10 → ℕ) (x : TauN N → ℕ → ℕ) : ℤ :=
  Paper6Corrected.Kq q (profileSum p) - (profileSum p : ℤ) * (profileLp p : ℤ) +
    ∑ τ : TauN N, ∑ j ∈ Finset.Icc 2 q,
      (((profileSum p : ℤ) * ((q : ℤ) - (j : ℤ)) - (q : ℤ)) * (x τ j : ℤ))

/-- The finite cell-free feasibility predicate.  Macaulay rows are retained
for every `1≤w≤q`, exactly as in the exact certificate checker; the actual
semigroup bands satisfy these inequalities at every positive width. -/
def FreeFeasibleN (q : ℕ) {N : ℕ} (p : Fin 10 → ℕ)
    (x : TauN N → ℕ → ℕ) : Prop :=
  (∀ τ j, ¬(IsTypeN q p τ ∧ FreeLevelOK q τ j) → x τ j = 0) ∧
  (∀ τ, IsTypeN q p τ →
    (∑ j ∈ Finset.range (q + 1), x τ j) ≤ capN p τ) ∧
  (∀ r ∈ Finset.Icc 2 q,
    (∑ j ∈ Finset.range (q + 1), freeBeta q p x j r) ≤
      Nat.choose (profileSum p + r - 2) r) ∧
  (∀ r ∈ Finset.Icc 2 q, ∀ w ∈ Finset.Icc 1 q,
    r * freeBand q p x r w ≤
      (bandOne q p w + r - 1) * freeBand q p x (r - 1) w)

/-- The finite profile `(4,6,0,…)`. -/
def IsProfile460 (p : Fin 10 → ℕ) : Prop :=
  p 0 = 4 ∧ p 1 = 6 ∧ ∀ u : Fin 10, 2 ≤ u.1 → p u = 0

/-- The finite concentrated profile on level one, specialized to `n=11`. -/
def IsConcentrated11P (p : Fin 10 → ℕ) : Prop :=
  p 0 = 11 ∧ ∀ u : Fin 10, 1 ≤ u.1 → p u = 0

/-- A support-`{1,2}` profile at `n=11`, with `p₂≥1`; this is equivalent to
`P₃=11`, `p₃=0` after the total profile sum is fixed. -/
def IsSupport12P (p : Fin 10 → ℕ) : Prop :=
  p 0 + p 1 = 11 ∧ 1 ≤ p 1 ∧ ∀ u : Fin 10, 2 ≤ u.1 → p u = 0

/-- The cases for which Paper 11 has an exact cell-free certificate. -/
def FreeCertificateCase (q : ℕ) (p : Fin 10 → ℕ) : Prop :=
  (q = 11 ∧ 7 ≤ profileSum p ∧ profileSum p ≤ 11) ∨
  (q = 12 ∧ (profileSum p = 7 ∨ profileSum p = 8 ∨
    (profileSum p = 11 ∧ IsSupport12P p)))

/-- The exact certified margin on `W₀-B_q(n)` for each finite profile.
The zero entries are intentional: they are the two zero-margin profiles and
the `ρ`-sharpened `(4,6)` bound. -/
def cellFreeMargin (q : ℕ) (p : Fin 10 → ℕ) : ℚ := by
  classical
  exact if q = 11 then
    if profileSum p = 7 then 21
    else if profileSum p = 8 then 16
    else if profileSum p = 9 then 9
    else if profileSum p = 10 then if IsProfile460 p then 0 else 1
    else if profileSum p = 11 then if IsConcentrated11P p then 0 else 1
    else 0
  else if q = 12 then
    if profileSum p = 7 then 21
    else if profileSum p = 8 then 16
    else if profileSum p = 11 ∧ IsSupport12P p then 1211449857 / 167960
    else 0
  else 0

/-- The finite LP lower bound on `W₀-B_q(n)`, namely
`L₀(x)+Φ_q(n)-B_q(n)`. -/
def freeBound (q : ℕ) (p : Fin 10 → ℕ) (x : Tau → ℕ → ℕ) : ℚ :=
  (L0 q p x : ℚ) + (FinalConditional.Phi q (profileSum p) : ℚ) -
    (Bq q (profileSum p) : ℚ)

/-- **The finite q=11/12 cell-free certificate.**  Every integer feasible
vector in every required profile satisfies the exact margin used by Paper 11.
This is an arithmetic proposition over finite multiplicity types and their
finite level windows, not a predicate on numerical semigroups. -/
def Q1112CellFreeBounds : Prop :=
  ∀ q : ℕ, ∀ p : Fin 10 → ℕ, IsFreeProfile q p → FreeCertificateCase q p →
    ∀ x : Tau → ℕ → ℕ, FreeFeasibleAll q p x →
      cellFreeMargin q p ≤ freeBound q p x


/-! ## The closed cell `[0,0]` and profile `(4,6)` -/

/-- The zero-cell lower endpoint `max(r,Sτ,2)`, obtained by setting
`λ=μ=0` in the cell-window formula. -/
def cell00Lo {N : ℕ} (τ : TauN N) : ℤ :=
  max (max (tauRN τ : ℤ) (tauSN τ : ℤ)) 2

/-- Membership in a type's level window on the closed cell `[0,0]`. -/
def Cell00LevelOK (q : ℕ) {N : ℕ} (τ : TauN N) (j : ℕ) : Prop :=
  cell00Lo τ ≤ (j : ℤ) ∧ (j : ℤ) ≤ typeHi q τ

/-- The degree-`r` stratum count on the closed zero cell. -/
def cell00Beta (q : ℕ) {N : ℕ} (p : Fin 10 → ℕ) (x : TauN N → ℕ → ℕ)
    (j r : ℕ) : ℕ := by
  classical
  exact ∑ τ : TauN N,
    if IsTypeN q p τ ∧ tauRN τ = r ∧ Cell00LevelOK q τ j then x τ j else 0

/-- The band counts on the closed zero cell. -/
def cell00Band (q : ℕ) {N : ℕ} (p : Fin 10 → ℕ) (x : TauN N → ℕ → ℕ)
    (r w : ℕ) : ℕ :=
  if r = 1 then bandOne q p w
  else ∑ j ∈ Finset.Icc r (min q (r + w - 1)), cell00Beta q p x j r

/-- Feasibility on the closed cell `[0,0]`.  The constraints are the same
finite type, degree, and all-width Macaulay constraints, but with the sharper
zero-cell windows. -/
def Cell00FeasibleN (q : ℕ) {N : ℕ} (p : Fin 10 → ℕ)
    (x : TauN N → ℕ → ℕ) : Prop :=
  (∀ τ j, ¬(IsTypeN q p τ ∧ Cell00LevelOK q τ j) → x τ j = 0) ∧
  (∀ τ, IsTypeN q p τ →
    (∑ j ∈ Finset.range (q + 1), x τ j) ≤ capN p τ) ∧
  (∀ r ∈ Finset.Icc 2 q,
    (∑ j ∈ Finset.range (q + 1), cell00Beta q p x j r) ≤
      Nat.choose (profileSum p + r - 2) r) ∧
  (∀ r ∈ Finset.Icc 2 q, ∀ w ∈ Finset.Icc 1 q,
    r * cell00Band q p x r w ≤
      (bandOne q p w + r - 1) * cell00Band q p x (r - 1) w)

/-- The zero-cell feasibility predicate on the `Fin 13` type space. -/
abbrev Cell00Feasible (q : ℕ) (p : Fin 10 → ℕ) (x : Tau → ℕ → ℕ) : Prop :=
  Cell00FeasibleN q p x

/-- The cell objective specialized to `λ=μ=0` on a closed cell.  Thus
`λn=0`, the openness correction is zero, and every variable coefficient is
unchanged; the `ρ=0` semantic term is retained in the reduction below. -/
def L0cell (q : ℕ) {N : ℕ} (p : Fin 10 → ℕ) (x : TauN N → ℕ → ℕ) : ℤ :=
  L0N q p x

/-- Multiplicity types through depth 24.  On the fixed `(4,6)` profile only
levels one and two can occur, so the apparently ten-level type space
collapses to pairs `(n₁,n₂)` with `n₁+n₂≤24`. -/
abbrev Tau460 := TauN 25

/-- The explicit finite profile `(4,6,0,…)`. -/
def profile460 : Fin 10 → ℕ := fun u =>
  if u.1 = 0 then 4 else if u.1 = 1 then 6 else 0

/-- The explicit `(4,6)` profile has sum ten. -/
lemma profileSum_profile460 : profileSum profile460 = 10 := by
  decide

/-- The explicit `(4,6)` profile has weight `L_p=6`. -/
lemma profileLp_profile460 : profileLp profile460 = 6 := by
  decide

/-- Cell-free feasibility for the fixed `(4,6)` profile through depth 24. -/
abbrev Free460Feasible (q : ℕ) (x : Tau460 → ℕ → ℕ) : Prop :=
  FreeFeasibleN q profile460 x

/-- The fixed-profile cell-free objective. -/
abbrev L0460 (q : ℕ) (x : Tau460 → ℕ → ℕ) : ℤ := L0N q profile460 x

/-- The fixed-profile finite bound on `W₀-B_q(10)`. -/
def freeBound460 (q : ℕ) (x : Tau460 → ℕ → ℕ) : ℚ :=
  (L0460 q x : ℚ) + (FinalConditional.Phi q 10 : ℚ) - (Bq q 10 : ℚ)

/-- The certified cell-free margin is zero through depth 20 and `340` at
depths 21–24. -/
def profile460FreeMargin (q : ℕ) : ℚ := if 21 ≤ q then 340 else 0

/-- **Finite profile-(4,6) cell-free LP certificate.** -/
def Profile460FreeLP : Prop :=
  ∀ q : ℕ, 11 ≤ q → q ≤ 24 → ∀ x : Tau460 → ℕ → ℕ,
    Free460Feasible q x → profile460FreeMargin q ≤ freeBound460 q x

/-- Zero-cell feasibility for the fixed `(4,6)` profile. -/
abbrev Cell00460Feasible (q : ℕ) (x : Tau460 → ℕ → ℕ) : Prop :=
  Cell00FeasibleN q profile460 x

/-- The fixed-profile zero-cell bound on `W₀-B_q(10)`. -/
def cell00Bound460 (q : ℕ) (x : Tau460 → ℕ → ℕ) : ℚ :=
  (L0cell q profile460 x : ℚ) + (FinalConditional.Phi q 10 : ℚ) - (Bq q 10 : ℚ)

/-- **Finite profile-(4,6) cell-[0,0] LP certificate.**  The margins are
exactly the ten positive rationals `L₁₁,…,L₂₀` listed in Paper 11. -/
def Profile460Cell00LP : Prop :=
  ∀ q : ℕ, 11 ≤ q → q ≤ 20 → ∀ x : Tau460 → ℕ → ℕ,
    Cell00460Feasible q x → profile460Margin q ≤ cell00Bound460 q x


/-! ## Semantic reduction interfaces and finite-to-semigroup bridges -/

/-- **Cell-free semantic reduction interface.**  The actual semigroup vector
is feasible, its padded profile has the right sum, and the exact objective
identity gives `ρ+L₀≤W₀-Φ_q(n)`.  The `ρ` term is essential at zero finite
margin; no semigroup-level LP bound is assumed here. -/
def FreeSemanticReduction : Prop :=
  ∀ S : NS, (S.q = 11 ∨ S.q = 12) → S.p (S.q - 1) = 0 →
    7 ≤ S.Pleft.card → S.Pleft.card ≤ 11 →
    ∃ x : Tau → ℕ → ℕ,
      IsFreeProfile S.q (pOf S) ∧
      profileSum (pOf S) = S.Pleft.card ∧
      FreeFeasibleAll S.q (pOf S) x ∧
        (S.rho : ℚ) + (L0 S.q (pOf S) x : ℚ) ≤
          ((S.W0 - FinalConditional.Phi S.q S.Pleft.card : ℤ) : ℚ)

/-- The finite certificate and semantic reduction together give the exact
`ρ`-sharpened margin on `W₀-B_q(n)`. -/
theorem free_margin_of_semantic (hsem : FreeSemanticReduction)
    (hcert : Q1112CellFreeBounds) (S : NS)
    (hq : S.q = 11 ∨ S.q = 12) (hp : S.p (S.q - 1) = 0)
    (hn7 : 7 ≤ S.Pleft.card) (hn11 : S.Pleft.card ≤ 11)
    (hcase : profileSum (pOf S) = S.Pleft.card →
      FreeCertificateCase S.q (pOf S)) :
    profileSum (pOf S) = S.Pleft.card ∧
      (Bq S.q S.Pleft.card : ℚ) + (S.rho : ℚ) +
        cellFreeMargin S.q (pOf S) ≤ (S.W0 : ℚ) := by
  obtain ⟨x, hprof, hsum, hfeas, hobj⟩ := hsem S hq hp hn7 hn11
  have hfin := hcert S.q (pOf S) hprof (hcase hsum) x hfeas
  unfold freeBound at hfin
  rw [hsum] at hfin
  push_cast at hobj
  exact ⟨hsum, by linarith⟩

/-- Semantic construction of the fixed-profile cell-free vector at every
`11≤q≤24`. -/
def Profile460FreeSemanticReduction : Prop :=
  ∀ S : NS, 11 ≤ S.q → S.q ≤ 24 → IsProfile460NS S →
    ∃ x : Tau460 → ℕ → ℕ, Free460Feasible S.q x ∧
      (S.rho : ℚ) + (L0460 S.q x : ℚ) ≤
        ((S.W0 - FinalConditional.Phi S.q 10 : ℤ) : ℚ)

/-- The fixed-profile finite free certificate transported to a semigroup. -/
theorem profile460_free_margin_of_semantic
    (hsem : Profile460FreeSemanticReduction) (hcert : Profile460FreeLP)
    (S : NS) (hq11 : 11 ≤ S.q) (hq24 : S.q ≤ 24) (hp : IsProfile460NS S) :
    (Bq S.q 10 : ℚ) + (S.rho : ℚ) + profile460FreeMargin S.q ≤
      (S.W0 : ℚ) := by
  obtain ⟨x, hfeas, hobj⟩ := hsem S hq11 hq24 hp
  have hfin := hcert S.q hq11 hq24 x hfeas
  unfold freeBound460 at hfin
  push_cast at hobj
  linarith

/-- Semantic construction of the actual zero-cell vector at `ρ=0`.  Its
support must satisfy the sharper `[0,0]` windows, and the objective keeps
the (here vanishing) `ρ=0` term. -/
def Profile460Cell00SemanticReduction : Prop :=
  ∀ S : NS, 11 ≤ S.q → S.q ≤ 20 → IsProfile460NS S → S.rho = 0 →
    ∃ x : Tau460 → ℕ → ℕ, Cell00460Feasible S.q x ∧
      (S.rho : ℚ) + (L0cell S.q profile460 x : ℚ) ≤
        ((S.W0 - FinalConditional.Phi S.q 10 : ℤ) : ℚ)

/-- The fixed-profile zero-cell certificate transported to a semigroup. -/
theorem profile460_cell00_margin_of_semantic
    (hsem : Profile460Cell00SemanticReduction) (hcert : Profile460Cell00LP)
    (S : NS) (hq11 : 11 ≤ S.q) (hq20 : S.q ≤ 20)
    (hp : IsProfile460NS S) (hrho : S.rho = 0) :
    (Bq S.q 10 : ℚ) + (S.rho : ℚ) + profile460Margin S.q ≤
      (S.W0 : ℚ) := by
  obtain ⟨x, hfeas, hobj⟩ := hsem S hq11 hq20 hp hrho
  have hfin := hcert S.q hq11 hq20 x hfeas
  unfold cell00Bound460 at hfin
  push_cast at hobj
  linarith

/-- **Proposition `prop:profile460`**, now conditional only on finite LP
predicates and their explicit semantic feasibility reductions. -/
theorem prop_profile460
    (hfreeSem : Profile460FreeSemanticReduction) (hfree : Profile460FreeLP)
    (hcellSem : Profile460Cell00SemanticReduction) (hcell : Profile460Cell00LP)
    (S : NS) (hq11 : 11 ≤ S.q) (hq24 : S.q ≤ 24) (hp : IsProfile460NS S) :
    Bq S.q 10 + 1 ≤ S.W0 := by
  have hfreeS := profile460_free_margin_of_semantic hfreeSem hfree S hq11 hq24 hp
  by_cases hq21 : 21 ≤ S.q
  · have hrho0 : (0 : ℚ) ≤ (S.rho : ℚ) := by positivity
    simp [profile460FreeMargin, hq21] at hfreeS
    have hQ : ((Bq S.q 10 + 340 : ℤ) : ℚ) ≤ (S.W0 : ℚ) := by
      push_cast
      linarith
    have hZ : Bq S.q 10 + 340 ≤ S.W0 := by exact_mod_cast hQ
    omega
  · have hq20 : S.q ≤ 20 := by omega
    by_cases hr0 : S.rho = 0
    · have hzero := profile460_cell00_margin_of_semantic hcellSem hcell S
        hq11 hq20 hp hr0
      have hpos := profile460Margin_pos hq11 hq20
      rw [hr0] at hzero
      norm_num at hzero
      have hltQ : (Bq S.q 10 : ℚ) < (S.W0 : ℚ) := by linarith
      have hlt : Bq S.q 10 < S.W0 := by exact_mod_cast hltQ
      omega
    · have hr1 : 1 ≤ S.rho := by omega
      have hr1Q : (1 : ℚ) ≤ (S.rho : ℚ) := by exact_mod_cast hr1
      simp [profile460FreeMargin, hq21] at hfreeS
      have hQ : ((Bq S.q 10 + 1 : ℤ) : ℚ) ≤ (S.W0 : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hQ


/-- **Finite q=11 zero-cell certificate at the left profile (4,6).**  This
predicate is deliberately independent of `p₁₁`, which does not occur in the
left-profile LP. -/
def Q1112Cell00Bounds : Prop :=
  ∀ p : Fin 10 → ℕ, IsFreeProfile 11 p → profileSum p = 10 → IsProfile460 p →
    ∀ x : Tau → ℕ → ℕ, Cell00Feasible 11 p x →
      profile460Margin 11 ≤
        (L0cell 11 p x : ℚ) + (FinalConditional.Phi 11 10 : ℚ) - (Bq 11 10 : ℚ)

/-- Semantic zero-cell reduction at depth eleven for every semigroup with
left profile `(4,6)`, without imposing any condition on `p₁₁`. -/
def Q11Cell00SemanticReduction : Prop :=
  ∀ S : NS, S.q = 11 → S.p 10 = 0 → S.Pleft.card = 10 →
    IsProfile460 (pOf S) → S.rho = 0 →
    ∃ x : Tau → ℕ → ℕ,
      IsFreeProfile 11 (pOf S) ∧ profileSum (pOf S) = 10 ∧
      Cell00Feasible 11 (pOf S) x ∧
        (S.rho : ℚ) + (L0cell 11 (pOf S) x : ℚ) ≤
          ((S.W0 - FinalConditional.Phi 11 10 : ℤ) : ℚ)

/-- The depth-eleven zero-cell finite bound transported to the semigroup. -/
theorem q11_cell00_margin_of_semantic
    (hsem : Q11Cell00SemanticReduction) (hcert : Q1112Cell00Bounds)
    (S : NS) (hq : S.q = 11) (hp10 : S.p 10 = 0) (hn : S.Pleft.card = 10)
    (hp : IsProfile460 (pOf S)) (hrho : S.rho = 0) :
    (Bq 11 10 : ℚ) + (S.rho : ℚ) + profile460Margin 11 ≤ (S.W0 : ℚ) := by
  obtain ⟨x, hprof, hsum, hfeas, hobj⟩ := hsem S hq hp10 hn hp hrho
  have hfin := hcert (pOf S) hprof hsum hp x hfeas
  push_cast at hobj
  linarith


/-! ## Residual Paper 11 arithmetic and final assembly -/

/-- Concentrated strictness supplied by the independently proved Paper 11
concentrated module. -/
def ConcentratedStrictBound : Prop :=
  ∀ S : NS, 5 ≤ S.q → 2 ≤ S.Pleft.card → Paper6Corrected.IsConcentrated S →
    Bq S.q S.Pleft.card + 1 ≤ S.W0

/-- The top-layer semantic bound, with `k=n-s` written by truncated
subtraction exactly as in the paper. -/
def TopLayerMarginBound : Prop :=
  ∀ S : NS, (S.q = 11 ∨ S.q = 12) → 0 < S.p (S.q - 1) →
    min (topLB2 S.q (S.Pleft.card - S.p (S.q - 1)) (S.p (S.q - 1)))
      (topLBLast S.q (S.Pleft.card - S.p (S.q - 1)) (S.p (S.q - 1))) ≤
    S.W0 - (S.rho : ℤ)

/-- The prefix sum `P₃=p₁+p₂+p₃` used in the depth-twelve split. -/
noncomputable def profileP3 (S : NS) : ℕ := S.p 1 + S.p 2 + S.p 3

/-- The first three profile entries are bounded by the total profile sum. -/
lemma profileP3_le_card (S : NS) (hq : 4 ≤ S.q) : profileP3 S ≤ S.Pleft.card := by
  rw [GeneralProfileBands.Pleft_card_eq_sum_p S (by omega : 2 ≤ S.q)]
  have hsub : ({1, 2, 3} : Finset ℕ) ⊆ Finset.Icc 1 (S.q - 1) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rw [Finset.mem_Icc]
    omega
  have h := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => Nat.zero_le (S.p i))
  simpa [profileP3, add_assoc] using h

/-- The remaining depth-twelve Slack estimate at `n=11`, restricted to the
same profile condition as the paper.  This is an arithmetic input, not an LP
certificate predicate. -/
def Slack12ElevenCertificate : Prop :=
  ∀ S : NS, S.q = 12 → S.p 11 = 0 → S.Pleft.card = 11 →
    (profileP3 S < 11 ∨ 1 ≤ S.p 3) →
    -slack12 11 ≤ GeneralTruncation.truncDefect S

/-- All residual inputs for `thm:strictq1112`.  Every LP field is either a
finite arithmetic certificate or a semantic feasibility construction; the
old semigroup-level LP certificate predicates have been removed. -/
structure StrictQ1112ResidualCertificates : Prop where
  /-- Independently proved top-layer margin. -/
  top : TopLayerMarginBound
  /-- Independently proved concentrated strict bound. -/
  concentrated : ConcentratedStrictBound
  /-- Cell-free semantic feasibility at depths eleven and twelve. -/
  freeSemantic : FreeSemanticReduction
  /-- Finite cell-free bounds at depths eleven and twelve. -/
  freeBounds : Q1112CellFreeBounds
  /-- Depth-eleven zero-cell semantic feasibility on the left profile. -/
  q11CellSemantic : Q11Cell00SemanticReduction
  /-- Finite depth-eleven zero-cell bound on the left profile. -/
  q11CellBounds : Q1112Cell00Bounds
  /-- Fixed-profile cell-free semantic feasibility through depth 24. -/
  free460Semantic : Profile460FreeSemanticReduction
  /-- Finite fixed-profile cell-free bounds through depth 24. -/
  free460Bounds : Profile460FreeLP
  /-- Fixed-profile zero-cell semantic feasibility through depth 20. -/
  cell460Semantic : Profile460Cell00SemanticReduction
  /-- Finite fixed-profile zero-cell bounds through depth 20. -/
  cell460Bounds : Profile460Cell00LP
  /-- The independent depth-twelve Slack estimate at `n=11`. -/
  slack11 : Slack12ElevenCertificate

/-- If only level one carries all left primitives, the profile is
concentrated. -/
lemma concentrated_of_p1_eq_card (S : NS) (hq : 2 ≤ S.q)
    (hp1 : S.p 1 = S.Pleft.card) : Paper6Corrected.IsConcentrated S := by
  apply (Paper6Corrected.isConcentrated_iff_profile S hq).mpr
  intro j hj2 hjq
  have hsum := GeneralProfileBands.Pleft_card_eq_sum_p S hq
  have hset : Finset.Icc 1 (S.q - 1) = insert 1 (Finset.Icc 2 (S.q - 1)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 (S.q - 1) := by simp
  rw [hset, Finset.sum_insert hnot, hp1] at hsum
  have htail : (∑ i ∈ Finset.Icc 2 (S.q - 1), S.p i) = 0 := by omega
  have hjmem : j ∈ Finset.Icc 2 (S.q - 1) := by
    rw [Finset.mem_Icc]
    omega
  have hle : S.p j ≤ ∑ i ∈ Finset.Icc 2 (S.q - 1), S.p i := by
    exact Finset.single_le_sum (fun i _ => Nat.zero_le (S.p i)) hjmem
  omega

/-- The positive top-layer branch of `thm:strictq1112`, using exact finite
margin evaluation. -/
theorem strict_of_topLayer (htop : TopLayerMarginBound) (S : NS)
    (hq : S.q = 11 ∨ S.q = 12) (hn7 : 7 ≤ S.Pleft.card)
    (hn11 : S.Pleft.card ≤ 11) (hs : 0 < S.p (S.q - 1)) :
    Bq S.q S.Pleft.card + 1 ≤ S.W0 := by
  have hq4 : 4 ≤ S.q := by omega
  have hdecomp := TopLayerGeneral.Pleft_card_eq_lowPrims_add_topPrims S hq4
  have hlow := TopLayerGeneral.lowPrims_card_ge_p1_p2 S hq4
  have hp1 := TopLayerGeneral.p1_pos S
  have hk : 1 ≤ S.Pleft.card - S.p (S.q - 1) := by omega
  have hsum : (S.Pleft.card - S.p (S.q - 1)) + S.p (S.q - 1) = S.Pleft.card := by
    omega
  have hnum := topLayer_margin_lower hq hn7 hn11 hsum hk hs
  have hsem := htop S hq hs
  have htarget : 0 < topMarginTarget S.q S.Pleft.card := by
    have hn : S.Pleft.card = 7 ∨ S.Pleft.card = 8 ∨ S.Pleft.card = 9 ∨
        S.Pleft.card = 10 ∨ S.Pleft.card = 11 := by omega
    rcases hq with hq | hq
    · rw [hq]
      rcases hn with hn | hn | hn | hn | hn <;> rw [hn] <;>
        norm_num [topMarginTarget]
    · rw [hq]
      rcases hn with hn | hn | hn | hn | hn <;> rw [hn] <;>
        norm_num [topMarginTarget]
  have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  linarith

/-- The depth-twelve `n=11` propagation step from its explicit Slack input. -/
theorem strict_q12_of_strict_q11_at_11 (S : NS) (hq : S.q = 12)
    (hp11 : S.p 11 = 0) (hn : S.Pleft.card = 11)
    (h11 : ∀ T : NS, T.q = 11 → 7 ≤ T.Pleft.card → T.Pleft.card ≤ 11 →
      Bq 11 T.Pleft.card + 1 ≤ T.W0)
    (hR : -slack12 11 ≤ GeneralTruncation.truncDefect S) :
    Bq 12 11 + 1 ≤ S.W0 := by
  have hq4 : 4 ≤ S.q := by omega
  have hplast : S.p (S.q - 1) = 0 := by simpa [hq] using hp11
  let T := GeneralTruncation.truncNS S hq4
  have hTq : T.q = 11 := by
    dsimp [T]
    rw [GeneralTruncation.truncNS_q S hq4, hq]
  have hTP : T.Pleft.card = 11 := by
    dsimp [T]
    rw [GeneralTruncation.truncNS_Pleft S hq4 hplast, hn]
  have hTbound := h11 T hTq (by omega) (by omega)
  rw [hTP] at hTbound
  have hrec : GeneralTruncation.gapG S =
      GeneralTruncation.gapG T + GeneralTruncation.truncDefect S := by
    simpa [T] using GeneralTruncation.truncNS_gap_rec S (by omega : 5 ≤ S.q) hplast
  unfold GeneralTruncation.gapG at hrec
  simp only [hTq, hTP, hq, hn, truncPhi_eq_final] at hrec
  unfold slack12 profileDelta at hR
  linarith

/-- The support-`{1,2}` conditions on a semigroup imply the corresponding
finite padded-profile predicate. -/
lemma isSupport12P_pOf (S : NS) (hP3 : profileP3 S = 11)
    (hp30 : S.p 3 = 0) (hp2 : 1 ≤ S.p 2)
    (hsum : profileSum (pOf S) = 11) : IsSupport12P (pOf S) := by
  have hp01 : S.p 1 + S.p 2 = 11 := by
    unfold profileP3 at hP3
    omega
  refine ⟨?_, ?_, ?_⟩
  · simpa [pOf] using hp01
  · simpa [pOf] using hp2
  · intro u hu
    simp [profileSum, Fin.sum_univ_succ, pOf] at hsum
    fin_cases u <;> simp [pOf] at hu ⊢ <;> omega


/-- A rational certified margin of at least one gives the integer strict
bound, since `ρ≥0`. -/
lemma strict_of_margin_ge_one (S : NS) (q n : ℕ) (m : ℚ) (hm : 1 ≤ m)
    (h : (Bq q n : ℚ) + (S.rho : ℚ) + m ≤ (S.W0 : ℚ)) :
    Bq q n + 1 ≤ S.W0 := by
  have hrho : (0 : ℚ) ≤ (S.rho : ℚ) := by positivity
  have hQ : ((Bq q n + 1 : ℤ) : ℚ) ≤ (S.W0 : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hQ

/-- A positive rational certified margin at `ρ=0` gives the integer strict
bound. -/
lemma strict_of_margin_pos_of_rho_zero (S : NS) (q n : ℕ) (m : ℚ) (hm : 0 < m)
    (hrho : S.rho = 0)
    (h : (Bq q n : ℚ) + (S.rho : ℚ) + m ≤ (S.W0 : ℚ)) :
    Bq q n + 1 ≤ S.W0 := by
  rw [hrho] at h
  norm_num at h
  have hltQ : (Bq q n : ℚ) < (S.W0 : ℚ) := by linarith
  have hlt : Bq q n < S.W0 := by exact_mod_cast hltQ
  omega

/-- A nonnegative margin suffices at positive `ρ`, because then `ρ≥1`. -/
lemma strict_of_margin_nonneg_of_rho_ne_zero (S : NS) (q n : ℕ) (m : ℚ)
    (hm : 0 ≤ m) (hrho : S.rho ≠ 0)
    (h : (Bq q n : ℚ) + (S.rho : ℚ) + m ≤ (S.W0 : ℚ)) :
    Bq q n + 1 ≤ S.W0 := by
  have hr1 : 1 ≤ S.rho := by omega
  have hr1Q : (1 : ℚ) ≤ (S.rho : ℚ) := by exact_mod_cast hr1
  have hQ : ((Bq q n + 1 : ℤ) : ℚ) ≤ (S.W0 : ℚ) := by
    push_cast
    linarith
  exact_mod_cast hQ

/-- **Theorem `thm:strictq1112`**.  All former semigroup-level LP inputs have
been replaced by the finite predicates above and their semantic reductions. -/
theorem thm_strictq1112 (hcert : StrictQ1112ResidualCertificates)
    (S : NS) (hq : S.q = 11 ∨ S.q = 12)
    (hn7 : 7 ≤ S.Pleft.card) (hn11 : S.Pleft.card ≤ 11) :
    Bq S.q S.Pleft.card + 1 ≤ S.W0 := by
  have h11 : ∀ T : NS, T.q = 11 → 7 ≤ T.Pleft.card → T.Pleft.card ≤ 11 →
      Bq 11 T.Pleft.card + 1 ≤ T.W0 := by
    intro T hTq hn7T hn11T
    by_cases hs0 : T.p (T.q - 1) = 0
    · have hlast : T.p 10 = 0 := by simpa [hTq] using hs0
      have hfree : profileSum (pOf T) = T.Pleft.card →
          FreeCertificateCase T.q (pOf T) := by
        intro hsum
        exact Or.inl ⟨hTq, by omega, by omega⟩
      have hm := free_margin_of_semantic hcert.freeSemantic hcert.freeBounds T
        (Or.inl hTq) hs0 hn7T hn11T hfree
      obtain ⟨hsum, hm⟩ := hm
      have hn : T.Pleft.card = 7 ∨ T.Pleft.card = 8 ∨ T.Pleft.card = 9 ∨
          T.Pleft.card = 10 ∨ T.Pleft.card = 11 := by omega
      rcases hn with hn | hn | hn | hn | hn
      · rw [hn]
        simp [cellFreeMargin, hTq, hn, hsum] at hm
        exact strict_of_margin_ge_one T 11 7 21 (by norm_num) hm
      · rw [hn]
        simp [cellFreeMargin, hTq, hn, hsum] at hm
        exact strict_of_margin_ge_one T 11 8 16 (by norm_num) hm
      · rw [hn]
        simp [cellFreeMargin, hTq, hn, hsum] at hm
        exact strict_of_margin_ge_one T 11 9 9 (by norm_num) hm
      · rw [hn]
        by_cases hp : IsProfile460 (pOf T)
        · by_cases hr0 : T.rho = 0
          · have hc := q11_cell00_margin_of_semantic hcert.q11CellSemantic
              hcert.q11CellBounds T hTq hlast hn hp hr0
            exact strict_of_margin_pos_of_rho_zero T 11 10 (profile460Margin 11)
              (by norm_num [profile460Margin]) hr0 hc
          · simp [cellFreeMargin, hTq, hn, hsum, hp] at hm
            exact strict_of_margin_nonneg_of_rho_ne_zero T 11 10 0 le_rfl hr0
              (by simpa using hm)
        · simp [cellFreeMargin, hTq, hn, hsum, hp] at hm
          exact strict_of_margin_ge_one T 11 10 1 le_rfl hm
      · rw [hn]
        by_cases hc : Paper6Corrected.IsConcentrated T
        · simpa [hTq, hn] using hcert.concentrated T (by omega) (by omega) hc
        · have hp : ¬IsConcentrated11P (pOf T) := by
            intro hp
            apply hc
            apply concentrated_of_p1_eq_card T (by omega)
            have hp0 : T.p 1 = 11 := by simpa [pOf] using hp.1
            omega
          simp [cellFreeMargin, hTq, hn, hsum, hp] at hm
          exact strict_of_margin_ge_one T 11 11 1 le_rfl hm
    · simpa [hTq] using strict_of_topLayer hcert.top T (Or.inl hTq) hn7T hn11T
        (Nat.pos_of_ne_zero hs0)
  rcases hq with hTq | hTq
  · simpa [hTq] using h11 S hTq hn7 hn11
  · by_cases hs0 : S.p (S.q - 1) = 0
    · have hlast : S.p 11 = 0 := by simpa [hTq] using hs0
      have hn : S.Pleft.card = 7 ∨ S.Pleft.card = 8 ∨ S.Pleft.card = 9 ∨
          S.Pleft.card = 10 ∨ S.Pleft.card = 11 := by omega
      rcases hn with hn | hn | hn | hn | hn
      · rw [hn]
        have hcase : profileSum (pOf S) = S.Pleft.card →
            FreeCertificateCase S.q (pOf S) := by
          intro hsum
          exact Or.inr ⟨hTq, Or.inl (hsum.trans hn)⟩
        obtain ⟨hsum, hm⟩ := free_margin_of_semantic hcert.freeSemantic
          hcert.freeBounds S (Or.inr hTq) hs0 hn7 hn11 hcase
        simp [cellFreeMargin, hTq, hn, hsum] at hm
        simpa [hTq] using strict_of_margin_ge_one S 12 7 21 (by norm_num) hm
      · rw [hn]
        have hcase : profileSum (pOf S) = S.Pleft.card →
            FreeCertificateCase S.q (pOf S) := by
          intro hsum
          exact Or.inr ⟨hTq, Or.inr (Or.inl (hsum.trans hn))⟩
        obtain ⟨hsum, hm⟩ := free_margin_of_semantic hcert.freeSemantic
          hcert.freeBounds S (Or.inr hTq) hs0 hn7 hn11 hcase
        simp [cellFreeMargin, hTq, hn, hsum] at hm
        simpa [hTq] using strict_of_margin_ge_one S 12 8 16 (by norm_num) hm
      · rw [hn]
        simpa [hTq] using strict_q12_of_strict_q11 S hTq hlast hn (by omega) (by omega) h11
      · rw [hn]
        simpa [hTq] using strict_q12_of_strict_q11 S hTq hlast hn (by omega) (by omega) h11
      · rw [hn]
        by_cases hcond : profileP3 S < 11 ∨ 1 ≤ S.p 3
        · have hR := hcert.slack11 S hTq hlast hn hcond
          simpa [hTq] using strict_q12_of_strict_q11_at_11 S hTq hlast hn h11 hR
        · have hP3 : profileP3 S = 11 := by
            have hle := profileP3_le_card S (by omega : 4 ≤ S.q)
            unfold profileP3 at hcond hle ⊢
            omega
          have hp30 : S.p 3 = 0 := by omega
          by_cases hp20 : S.p 2 = 0
          · have hp1 : S.p 1 = S.Pleft.card := by
              unfold profileP3 at hP3
              omega
            have hc := concentrated_of_p1_eq_card S (by omega) hp1
            simpa [hTq, hn] using hcert.concentrated S (by omega) (by omega) hc
          · have hp2 : 1 ≤ S.p 2 := Nat.one_le_iff_ne_zero.mpr hp20
            have hcase : profileSum (pOf S) = S.Pleft.card →
                FreeCertificateCase S.q (pOf S) := by
              intro hsum
              refine Or.inr ⟨hTq, Or.inr (Or.inr ⟨hsum.trans hn, ?_⟩)⟩
              exact isSupport12P_pOf S hP3 hp30 hp2 (hsum.trans hn)
            obtain ⟨hsum, hm⟩ := free_margin_of_semantic hcert.freeSemantic
              hcert.freeBounds S (Or.inr hTq) hs0 hn7 hn11 hcase
            have hsupp : IsSupport12P (pOf S) :=
              isSupport12P_pOf S hP3 hp30 hp2 (hsum.trans hn)
            simp [cellFreeMargin, hTq, hn, hsum, hsupp] at hm
            simpa [hTq] using strict_of_margin_ge_one S 12 11 (1211449857 / 167960)
              (by norm_num) hm
    · simpa [hTq] using strict_of_topLayer hcert.top S (Or.inr hTq) hn7 hn11
        (Nat.pos_of_ne_zero hs0)

#print axioms NumericalSemigroup.Paper11.LP.Q1112CellFreeBounds
#print axioms NumericalSemigroup.Paper11.LP.Q1112Cell00Bounds
#print axioms NumericalSemigroup.Paper11.LP.Profile460FreeLP
#print axioms NumericalSemigroup.Paper11.LP.Profile460Cell00LP
#print axioms NumericalSemigroup.Paper11.LP.free_margin_of_semantic
#print axioms NumericalSemigroup.Paper11.LP.prop_profile460
#print axioms NumericalSemigroup.Paper11.LP.thm_strictq1112

end NumericalSemigroup.Paper11.LP
