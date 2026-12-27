import NumericalSemigroup.Paper8Equality
import NumericalSemigroup.GeneralTruncation
import NumericalSemigroup.TopLayerGeneral

/-!
# Paper 11: strict residual depths and profile `(4,6,0,...)`

This module proves the finite arithmetic, the finite-threshold defect bounds,
the unconditional Slack range `7 ≤ n ≤ 10`, the low-`P_3` lambda bound, and
the residual assemblies of `lem:slack12`, `thm:strictq1112`, and
`prop:profile460`.  Every remaining LP or multiset input is an explicit `Prop`.
-/

open scoped BigOperators
open NumericalSemigroup
open NumericalSemigroup.Paper6Corrected
open NumericalSemigroup.GeneralProfileBands

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper11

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


/-- Every Boolean B-row value at depth twelve and `n=11` is at most `16796`. -/
theorem boolDefect_12_11_le_16796 (k : ℕ) (hk : k ∈ Finset.Icc 2 12) :
    boolDefect 12 11 k ≤ 16796 := by
  by_cases hk10 : k = 10
  · subst k
    rw [boolDefect_12_11_10]
  · by_cases hk11 : k = 11
    · subst k
      rw [boolDefect_12_11_11]
      norm_num
    · have h := boolDefect_12_11_le_neg_of_ne k hk hk10 hk11
      linarith

/-- The uniform Boolean upper bound `16796` at depth twelve and `n=11`. -/
theorem defectF_bool_12_11_le_16796 (b : ℕ → ℕ → ℚ) (hb : IsBoolStair 12 b) :
    defectF 12 11 b ≤ 16796 := by
  rcases defectF_bool_cases (q := 12) (n := 11) (by norm_num) (by norm_num) b hb with
    hno | hB
  · have hZ : noBDefect 12 11 ≤ 16796 := by
      norm_num [noBDefect, Nat.choose]
    exact le_trans hno (by exact_mod_cast hZ)
  · obtain ⟨k, hk, hval, htop, hpen⟩ := hB
    rw [hval]
    exact_mod_cast boolDefect_12_11_le_16796 k hk

/-- If `b_(10,3)=0`, the Boolean defect is at most `-22100`: rows ten and
 eleven cannot be the B-row. -/
theorem defectF_bool_12_11_le_neg_of_zero (b : ℕ → ℕ → ℚ)
    (hb : IsBoolStair 12 b) (hb0 : b 10 3 = 0) : defectF 12 11 b ≤ -22100 := by
  rcases defectF_bool_cases (q := 12) (n := 11) (by norm_num) (by norm_num) b hb with
    hno | hB
  · exact le_trans hno (by exact_mod_cast noBDefect_12_11_le_neg)
  · obtain ⟨k, hk, hval, htop, hpen⟩ := hB
    have hk10 : k ≠ 10 := by
      intro hk10
      subst k
      have hW : rowW 12 10 = 3 := by norm_num [rowW]
      rw [hW, hb0] at htop
      norm_num at htop
    have hk11 : k ≠ 11 := by
      intro hk11
      subst k
      have hW : rowW 12 11 = 2 := by norm_num [rowW]
      rw [hW] at htop
      have hrmono : b 11 2 ≤ b 10 2 :=
        hb.rmono 11 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num [rowW])
      have hwmono : b 10 2 ≤ b 10 3 := by
        simpa using hb.wmono 10 2 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [rowW])
      rw [htop] at hrmono
      rw [hb0] at hwmono
      linarith
    rw [hval]
    exact_mod_cast boolDefect_12_11_le_neg_of_ne k hk hk10 hk11

/-- The penalized defect `F_12(11;lambda) - 38896 lambda_(10,3)`. -/
noncomputable def penalizedDefectF (lam : ℕ → ℕ → ℚ) : ℚ :=
  defectF 12 11 lam - 38896 * lam 10 3

/-- The penalized defect is at most `-22100` on every Boolean staircase. -/
theorem boolean_penalizedDefectF_le (b : ℕ → ℕ → ℚ) (hb : IsBoolStair 12 b) :
    penalizedDefectF b ≤ -22100 := by
  rcases hb.bool 10 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [rowW]) with h0 | h1
  · have h := defectF_bool_12_11_le_neg_of_zero b hb h0
    simpa [penalizedDefectF, h0] using h
  · have h := defectF_bool_12_11_le_16796 b hb
    have h' : defectF 12 11 b - 38896 ≤ -22100 := by linarith
    simpa [penalizedDefectF, h1] using h'

/-- Finite-threshold weighted estimate at depth twelve and `n=11`. -/
theorem real_penalizedDefectF_le (lam : ℕ → ℕ → ℚ) (hlam : IsStairTable 12 lam) :
    penalizedDefectF lam ≤ -22100 := by
  exact affineTable_le_of_boolean 12 penalizedDefectF (-22100)
    (fun {lam mu} h => by
      unfold penalizedDefectF
      rw [defectF_congr h, h 10 3 (by norm_num) (by norm_num) (by norm_num [rowW])])
    (fun a c hac b d lam hrel => by
      unfold penalizedDefectF
      rw [defectF_affine a c hac b d lam hrel,
        hrel 10 3 (by norm_num) (by norm_num) (by norm_num [rowW])]
      ring)
    (fun b hb => boolean_penalizedDefectF_le b hb) lam hlam

/-- If `lambda_(10,3) ≤ 3525/3536`, the real defect is at most
`Slack_12(11)=16675`. -/
theorem defectF_12_11_le_slack_of_lambda103 {lam : ℕ → ℕ → ℚ}
    (hlam : IsStairTable 12 lam) (hrho : lam 10 3 ≤ (3525 / 3536 : ℚ)) :
    defectF 12 11 lam ≤ (slack12 11 : ℚ) := by
  have h := real_penalizedDefectF_le lam hlam
  have hmul := mul_le_mul_of_nonneg_left hrho (by norm_num : (0 : ℚ) ≤ 38896)
  unfold penalizedDefectF at h
  rw [slack12_11]
  norm_num at hmul ⊢
  linarith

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
def IsProfile460 (S : NS) : Prop :=
  S.p 1 = 4 ∧ S.p 2 = 6 ∧ ∀ j, 3 ≤ j → S.p j = 0

/-- Every semigroup with profile `(4,6,0,...)` has `n = |P ∩ L| = 10`. -/
lemma Pleft_card_eq_10_of_profile460 (S : NS) (hq : 3 ≤ S.q)
    (hp : IsProfile460 S) : S.Pleft.card = 10 := by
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

/-- Exact semigroup-level content of the cell-free `(4,6,0,...)` certificates.
This is a predicate, not an axiom; the remaining work is to prove it from the
finite LP data and the semigroup feasibility reduction. -/
def Profile460CellFreeCertificate : Prop :=
  ∀ S : NS, 11 ≤ S.q → S.q ≤ 24 → IsProfile460 S →
    (21 ≤ S.q → Bq S.q 10 + 340 ≤ S.W0) ∧
    (S.q ≤ 20 → (Bq S.q 10 : ℚ) + (S.rho : ℚ) ≤ (S.W0 : ℚ))

/-- Exact semigroup-level content of the cell-`[0,0]` certificates at zero
shift.  The explicit rational margin is `profile460Margin`. -/
def Profile460ZeroShiftCertificate : Prop :=
  ∀ S : NS, 11 ≤ S.q → S.q ≤ 20 → IsProfile460 S → S.rho = 0 →
    (Bq S.q 10 : ℚ) + profile460Margin S.q ≤ (S.W0 : ℚ)

/-- **Proposition `prop:profile460`**, conditional only on the two explicit
certificate predicates above. -/
theorem prop_profile460 (hfree : Profile460CellFreeCertificate)
    (hzero : Profile460ZeroShiftCertificate)
    (S : NS) (hq11 : 11 ≤ S.q) (hq24 : S.q ≤ 24) (hp : IsProfile460 S) :
    Bq S.q 10 + 1 ≤ S.W0 := by
  have hfreeS := hfree S hq11 hq24 hp
  by_cases hq21 : 21 ≤ S.q
  · have h := hfreeS.1 hq21
    linarith
  · have hq20 : S.q ≤ 20 := by omega
    by_cases hr0 : S.rho = 0
    · have h := hzero S hq11 hq20 hp hr0
      have hpos := profile460Margin_pos hq11 hq20
      have hltQ : (Bq S.q 10 : ℚ) < (S.W0 : ℚ) := by linarith
      have hlt : Bq S.q 10 < S.W0 := by exact_mod_cast hltQ
      omega
    · have hr1 : 1 ≤ S.rho := by omega
      have h := hfreeS.2 hq20
      have hrQ : (1 : ℚ) ≤ (S.rho : ℚ) := by exact_mod_cast hr1
      have hQ : ((Bq S.q 10 + 1 : ℤ) : ℚ) ≤ (S.W0 : ℚ) := by
        push_cast
        linarith
      exact_mod_cast hQ


/-- Concentrated strictness, the only D5 input needed in the residual
assembly. -/
def ConcentratedStrictBound : Prop :=
  ∀ S : NS, 5 ≤ S.q → 2 ≤ S.Pleft.card → Paper6Corrected.IsConcentrated S →
    Bq S.q S.Pleft.card + 1 ≤ S.W0

/-- The top-layer semantic bound, with `k = n-s` written by truncated
subtraction exactly as in the paper. -/
def TopLayerMarginBound : Prop :=
  ∀ S : NS, (S.q = 11 ∨ S.q = 12) → 0 < S.p (S.q - 1) →
    min (topLB2 S.q (S.Pleft.card - S.p (S.q - 1)) (S.p (S.q - 1)))
      (topLBLast S.q (S.Pleft.card - S.p (S.q - 1)) (S.p (S.q - 1))) ≤
    S.W0 - (S.rho : ℤ)

/-- The prefix sum `P_3 = p_1+p_2+p_3` used in the depth-twelve split. -/
noncomputable def profileP3 (S : NS) : ℕ := S.p 1 + S.p 2 + S.p 3

/-- The first three profile entries are bounded by their total sum. -/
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

/-- The remaining exact q=11 cell-free margins and the two exceptional
profiles. -/
structure Q11ResidualCertificate : Prop where
  /-- Margin `21` at `n=7`. -/
  margin7 : ∀ S : NS, S.q = 11 → S.p 10 = 0 → S.Pleft.card = 7 →
    Bq 11 7 + 21 ≤ S.W0
  /-- Margin `16` at `n=8`. -/
  margin8 : ∀ S : NS, S.q = 11 → S.p 10 = 0 → S.Pleft.card = 8 →
    Bq 11 8 + 16 ≤ S.W0
  /-- Margin `9` at `n=9`. -/
  margin9 : ∀ S : NS, S.q = 11 → S.p 10 = 0 → S.Pleft.card = 9 →
    Bq 11 9 + 9 ≤ S.W0
  /-- Positive integer margin outside profile `(4,6,0,...)` at `n=10`. -/
  other10 : ∀ S : NS, S.q = 11 → S.p 10 = 0 → S.Pleft.card = 10 →
    ¬ IsProfile460 S → Bq 11 10 + 1 ≤ S.W0
  /-- Positive integer margin outside the concentrated profile at `n=11`. -/
  other11 : ∀ S : NS, S.q = 11 → S.p 10 = 0 → S.Pleft.card = 11 →
    ¬ Paper6Corrected.IsConcentrated S → Bq 11 11 + 1 ≤ S.W0

/-- The remaining depth-twelve Slack estimate at `n=11`, restricted to the
same profile condition as the paper. -/
def Slack12ElevenCertificate : Prop :=
  ∀ S : NS, S.q = 12 → S.p 11 = 0 → S.Pleft.card = 11 →
    (profileP3 S < 11 ∨ 1 ≤ S.p 3) →
    -slack12 11 ≤ GeneralTruncation.truncDefect S

/-- Exact common lower bound for the ten support-`{1,2}` profiles at depth
twelve and `n=11`. -/
def Q12Support12Certificate : Prop :=
  ∀ S : NS, S.q = 12 → S.p 11 = 0 → S.Pleft.card = 11 →
    profileP3 S = 11 → S.p 3 = 0 → 1 ≤ S.p 2 →
    (Bq 12 11 : ℚ) + (1211449857 / 167960 : ℚ) ≤ (S.W0 : ℚ)


/-- Sharp normalized form of the general band-Macaulay inequality, retaining
the actual degree-one band rather than replacing it by `n-1`. -/
lemma gLam_le_band_ratio (S : NS) (hq : 2 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    {r w : ℕ} (hr : 2 ≤ r) (hw : 1 ≤ w) :
    gLam S r w ≤
      ((gBand S w 1 + r - 1 : ℕ) : ℚ) / ((S.Pleft.card + r - 2 : ℕ) : ℚ) *
        gLam S (r - 1) w := by
  have hw0 : w ≠ 0 := by omega
  rw [gLam_def hw0, gLam_def hw0]
  have hmac := gBandMacaulay S hq (by omega : 1 ≤ r) hw
  have hcast : (r : ℚ) * (gBand S w r : ℚ) ≤
      ((gBand S w 1 + r - 1 : ℕ) : ℚ) * (gBand S w (r - 1) : ℚ) := by
    exact_mod_cast hmac
  have hBrel := gB_mul_succ_cast (n := S.Pleft.card) hn (by omega : 1 ≤ r)
  have hBr : (0 : ℚ) < (gB S.Pleft.card r : ℚ) := gB_cast_pos hn
  have hBrm : (0 : ℚ) < (gB S.Pleft.card (r - 1) : ℚ) := gB_cast_pos hn
  have hD : (0 : ℚ) < ((S.Pleft.card + r - 2 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < S.Pleft.card + r - 2)
  rw [div_mul_div_comm, div_le_div_iff₀ hBr (mul_pos hD hBrm)]
  have hmul := mul_le_mul_of_nonneg_right hcast (le_of_lt hBr)
  have hid : ((S.Pleft.card + r - 2 : ℕ) : ℚ) * (gB S.Pleft.card (r - 1) : ℚ) =
      (gB S.Pleft.card r : ℚ) * (r : ℚ) := by
    rw [mul_comm (((S.Pleft.card + r - 2 : ℕ) : ℚ))
      (gB S.Pleft.card (r - 1) : ℚ)]
    exact hBrel.symm
  calc
    (gBand S w r : ℚ) *
        (((S.Pleft.card + r - 2 : ℕ) : ℚ) * (gB S.Pleft.card (r - 1) : ℚ)) =
        (gBand S w r : ℚ) * ((gB S.Pleft.card r : ℚ) * (r : ℚ)) := by rw [hid]
    _ = ((r : ℚ) * (gBand S w r : ℚ)) * (gB S.Pleft.card r : ℚ) := by ring
    _ ≤ (((gBand S w 1 + r - 1 : ℕ) : ℚ) * (gBand S w (r - 1) : ℚ)) *
        (gB S.Pleft.card r : ℚ) := hmul

/-- In the low-`P_3` case at `n=11`, row two at width three is at most `9/11`. -/
lemma gLam_2_3_le_nine_div_11_of_low_P3 (S : NS) (hq : S.q = 12)
    (hn : S.Pleft.card = 11) (hP : profileP3 S < 11) :
    gLam S 2 3 ≤ (9 / 11 : ℚ) := by
  have hband1 : gBand S 3 1 = profileP3 S - 1 := by
    rw [gBand_one_eq S (by omega : 2 ≤ S.q) (by norm_num : 1 ≤ 3)]
    have hmin : min (S.q - 1) 3 = 3 := by omega
    rw [hmin]
    have hset : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hset]
    simp [profileP3, add_assoc]
  have hh1 : gBand S 3 1 ≤ 9 := by rw [hband1]; omega
  have hmac := gBandMacaulay S (by omega : 2 ≤ S.q) (r := 2) (w := 3)
    (by norm_num) (by norm_num)
  norm_num at hmac
  have hmul : (gBand S 3 1 + 1) * gBand S 3 1 ≤ 10 * 9 :=
    Nat.mul_le_mul (by omega) (by omega)
  have hh2 : gBand S 3 2 ≤ 45 := by omega
  rw [gLam_def (by norm_num : (3 : ℕ) ≠ 0), hn]
  have hden : (0 : ℚ) < (gB 11 2 : ℚ) := by norm_num [gB, Nat.choose]
  apply (div_le_iff₀ hden).mpr
  have hh2Q : (gBand S 3 2 : ℚ) ≤ 45 := by exact_mod_cast hh2
  norm_num [gB, Nat.choose]
  exact hh2

/-- Each row from three through ten gains at most the factor `(r+8)/(r+9)`
in the low-`P_3` case. -/
lemma gLam_step_3_of_low_P3 (S : NS) (hq : S.q = 12)
    (hn : S.Pleft.card = 11) (hP : profileP3 S < 11)
    {r : ℕ} (hr3 : 3 ≤ r) (hr10 : r ≤ 10) :
    gLam S r 3 ≤ (((r + 8 : ℕ) : ℚ) / ((r + 9 : ℕ) : ℚ)) * gLam S (r - 1) 3 := by
  have hband1 : gBand S 3 1 = profileP3 S - 1 := by
    rw [gBand_one_eq S (by omega : 2 ≤ S.q) (by norm_num : 1 ≤ 3)]
    have hmin : min (S.q - 1) 3 = 3 := by omega
    rw [hmin]
    have hset : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
      omega
    rw [hset]
    simp [profileP3, add_assoc]
  have hh1 : gBand S 3 1 ≤ 9 := by rw [hband1]; omega
  have hratio := gLam_le_band_ratio S (by omega : 2 ≤ S.q)
    (by omega : 2 ≤ S.Pleft.card) (r := r) (w := 3) (by omega) (by norm_num)
  have hnum : ((gBand S 3 1 + r - 1 : ℕ) : ℚ) ≤ ((r + 8 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : gBand S 3 1 + r - 1 ≤ r + 8)
  have hden : (0 : ℚ) < ((S.Pleft.card + r - 2 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 0 < S.Pleft.card + r - 2)
  have hdiv : ((gBand S 3 1 + r - 1 : ℕ) : ℚ) / ((S.Pleft.card + r - 2 : ℕ) : ℚ) ≤
      ((r + 8 : ℕ) : ℚ) / ((S.Pleft.card + r - 2 : ℕ) : ℚ) :=
    div_le_div_of_nonneg_right hnum (le_of_lt hden)
  have hmul := mul_le_mul_of_nonneg_right hdiv
    (gLam_nonneg S (by omega : 2 ≤ S.Pleft.card) (r - 1) 3)
  have hfinal := hratio.trans hmul
  rw [hn] at hfinal
  convert hfinal using 1 <;> congr 3 <;> omega

/-- The low-`P_3` case of `Lambda103Bound`, proved by telescoping the sharp
band ratios from row two to row ten. -/
theorem lambda103_le_nine_div_19_of_low_P3 (S : NS) (hq : S.q = 12)
    (hn : S.Pleft.card = 11) (hP : profileP3 S < 11) :
    gLam S 10 3 ≤ (9 / 19 : ℚ) := by
  have h2 := gLam_2_3_le_nine_div_11_of_low_P3 S hq hn hP
  have hstep : ∀ {r : ℕ}, 3 ≤ r → r ≤ 10 →
      gLam S r 3 ≤ (((r + 8 : ℕ) : ℚ) / ((r + 9 : ℕ) : ℚ)) * gLam S (r - 1) 3 := by
    intro r hr3 hr10
    exact gLam_step_3_of_low_P3 S hq hn hP hr3 hr10
  have h3 : gLam S 3 3 ≤ (9 / 12 : ℚ) := by
    have h := (hstep (r := 3) (by norm_num) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℚ) ≤ 11 / 12))
    norm_num at h ⊢
    exact h
  have h4 : gLam S 4 3 ≤ (9 / 13 : ℚ) := by
    have h := (hstep (r := 4) (by norm_num) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℚ) ≤ 12 / 13))
    norm_num at h ⊢
    exact h
  have h5 : gLam S 5 3 ≤ (9 / 14 : ℚ) := by
    have h := (hstep (r := 5) (by norm_num) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℚ) ≤ 13 / 14))
    norm_num at h ⊢
    exact h
  have h6 : gLam S 6 3 ≤ (9 / 15 : ℚ) := by
    have h := (hstep (r := 6) (by norm_num) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left h5 (by norm_num : (0 : ℚ) ≤ 14 / 15))
    norm_num at h ⊢
    exact h
  have h7 : gLam S 7 3 ≤ (9 / 16 : ℚ) := by
    have h := (hstep (r := 7) (by norm_num) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left h6 (by norm_num : (0 : ℚ) ≤ 15 / 16))
    norm_num at h ⊢
    exact h
  have h8 : gLam S 8 3 ≤ (9 / 17 : ℚ) := by
    have h := (hstep (r := 8) (by norm_num) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left h7 (by norm_num : (0 : ℚ) ≤ 16 / 17))
    norm_num at h ⊢
    exact h
  have h9 : gLam S 9 3 ≤ (9 / 18 : ℚ) := by
    have h := (hstep (r := 9) (by norm_num) (by norm_num)).trans
      (mul_le_mul_of_nonneg_left h8 (by norm_num : (0 : ℚ) ≤ 17 / 18))
    norm_num at h ⊢
    exact h
  have h10 := (hstep (r := 10) (by norm_num) (by norm_num)).trans
    (mul_le_mul_of_nonneg_left h9 (by norm_num : (0 : ℚ) ≤ 18 / 19))
  norm_num at h10 ⊢
  exact h10

/-- The low-`P_3` half of the semigroup `lambda_(10,3)` bound. -/
def Lambda103LowP3Bound : Prop :=
  ∀ S : NS, S.q = 12 → S.p 11 = 0 → S.Pleft.card = 11 → profileP3 S < 11 →
    GeneralProfileBands.gLam S 10 3 ≤ (3525 / 3536 : ℚ)

/-- Unconditional proof of the low-`P_3` half. -/
theorem lambda103LowP3Bound : Lambda103LowP3Bound := by
  intro S hq hp11 hn hP
  have h := lambda103_le_nine_div_19_of_low_P3 S hq hn hP
  have hreq : (9 / 19 : ℚ) ≤ (3525 / 3536 : ℚ) := by norm_num
  exact h.trans hreq

/-- The remaining multiset-count half, with `P_3=11` and `p_3≥1`. -/
def Lambda103PositiveP3Bound : Prop :=
  ∀ S : NS, S.q = 12 → S.p 11 = 0 → S.Pleft.card = 11 → 1 ≤ S.p 3 →
    GeneralProfileBands.gLam S 10 3 ≤ (3525 / 3536 : ℚ)

/-- The remaining semigroup bound on `lambda_(10,3)` under the paper's profile
condition. -/
def Lambda103Bound : Prop :=
  ∀ S : NS, S.q = 12 → S.p 11 = 0 → S.Pleft.card = 11 →
    (profileP3 S < 11 ∨ 1 ≤ S.p 3) →
    GeneralProfileBands.gLam S 10 3 ≤ (3525 / 3536 : ℚ)


/-- Exact multiset-count bound still needed in the positive-`p_3` case. -/
def Band103CountBound : Prop :=
  ∀ S : NS, S.q = 12 → S.p 11 = 0 → S.Pleft.card = 11 → 1 ≤ S.p 3 →
    gBand S 3 10 ≤
      Nat.choose (10 - S.p 3 + 9) 10 + S.p 3 * Nat.choose (10 - S.p 3 + 8) 9

/-- The explicit list `(p_1,p_2)=(10,1),(9,2),...,(1,10)` of the ten
support-`{1,2}` profiles with `n=11`. -/
def support12Profiles : List (ℕ × ℕ) :=
  [(10, 1), (9, 2), (8, 3), (7, 4), (6, 5), (5, 6), (4, 7), (3, 8), (2, 9), (1, 10)]

/-- The support-`{1,2}` list has exactly ten entries. -/
theorem support12Profiles_length : support12Profiles.length = 10 := by decide

/-- Membership in the explicit list is exactly `p_1+p_2=11` with both
profile entries positive. -/
theorem mem_support12Profiles_iff {a b : ℕ} :
    (a, b) ∈ support12Profiles ↔ a + b = 11 ∧ 1 ≤ a ∧ 1 ≤ b := by
  constructor
  · intro h
    simp [support12Profiles] at h
    omega
  · rintro ⟨hab, ha, hb⟩
    have hblt : b < 11 := by linarith
    interval_cases b <;> simp [support12Profiles] at * <;> assumption

/-- Exact ratio bound obtained from the multiset count, for every `1≤b≤10`. -/
theorem lambdaCount_ratio_le (b : ℕ) (hb1 : 1 ≤ b) (hb10 : b ≤ 10) :
    ((Nat.choose (10 - b + 9) 10 + b * Nat.choose (10 - b + 8) 9 : ℕ) : ℚ) /
      (gB 11 10 : ℚ) ≤ (14 / 19 : ℚ) := by
  have hden : gB 11 10 = 92378 := by norm_num [gB, Nat.choose]
  rw [hden]
  interval_cases b <;> norm_num [Nat.choose]

/-- The multiset-count bound implies the positive-`p_3` lambda bound. -/
theorem lambda103PositiveP3Bound_of_count (h : Band103CountBound) :
    Lambda103PositiveP3Bound := by
  intro S hq hp11 hn hp3
  have hc := h S hq hp11 hn hp3
  rw [gLam_def (by norm_num : (3 : ℕ) ≠ 0), hn]
  have hden : (0 : ℚ) < (gB 11 10 : ℚ) := by
    norm_num [gB, Nat.choose]
  have hcQ : ((gBand S 3 10 : ℕ) : ℚ) ≤
      ((Nat.choose (10 - S.p 3 + 9) 10 +
        S.p 3 * Nat.choose (10 - S.p 3 + 8) 9 : ℕ) : ℚ) := by
    exact_mod_cast hc
  have hdiv := div_le_div_of_nonneg_right hcQ (le_of_lt hden)
  have hp310 : S.p 3 ≤ 10 := by
    have hle := profileP3_le_card S (by omega)
    rw [hn] at hle
    unfold profileP3 at hle
    have hp1 := p_one_pos (S := S)
    omega
  have hratio := lambdaCount_ratio_le (S.p 3) hp3 hp310
  have hreq : (14 / 19 : ℚ) ≤ (3525 / 3536 : ℚ) := by norm_num
  exact hdiv.trans (hratio.trans hreq)

/-- Combine the two profile cases into `Lambda103Bound`. -/
theorem lambda103Bound_of_cases (hlow : Lambda103LowP3Bound)
    (hhigh : Lambda103PositiveP3Bound) : Lambda103Bound := by
  intro S hq hp11 hn hcond
  rcases hcond with hlowP | hhighP
  · exact hlow S hq hp11 hn hlowP
  · exact hhigh S hq hp11 hn hhighP

/-- The weighted finite-threshold argument reduces the `n=11` Slack certificate
exactly to `Lambda103Bound`. -/
theorem slack12ElevenCertificate_of_lambda103 (h : Lambda103Bound) :
    Slack12ElevenCertificate := by
  intro S hq hp11 hn hcond
  apply truncDefect_ge_neg_of_defectF_le S (slack12 11) (by omega) (by omega)
  rw [hq, hn]
  have hlam := Paper8.isStairTable_gLam S (by omega : 4 ≤ S.q)
    (by omega : 2 ≤ S.Pleft.card)
  rw [hq] at hlam
  exact defectF_12_11_le_slack_of_lambda103 hlam (h S hq hp11 hn hcond)

/-- All residual semantic inputs for `thm:strictq1112`.  Each field is an
explicit proposition; none is asserted globally. -/
structure StrictQ1112ResidualCertificates : Prop where
  /-- D7's proved top-layer margin. -/
  top : TopLayerMarginBound
  /-- D5's concentrated strict bound. -/
  concentrated : ConcentratedStrictBound
  /-- Cell-free bounds for profile `(4,6,0,...)`. -/
  free460 : Profile460CellFreeCertificate
  /-- Zero-shift bounds for profile `(4,6,0,...)`. -/
  zero460 : Profile460ZeroShiftCertificate
  /-- Cell-free q=11 residual cases. -/
  q11 : Q11ResidualCertificate
  /-- Conditional Slack bound at q=12, n=11. -/
  slack11 : Slack12ElevenCertificate
  /-- Support-`{1,2}` cell-free certificates. -/
  support12 : Q12Support12Certificate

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

/-- The positive top-layer branch of `thm:strictq1112`, using the exact
finite margin evaluation. -/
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

/-- **Theorem `thm:strictq1112`**, with every remaining LP/Slack input isolated
in `StrictQ1112ResidualCertificates`. -/
theorem thm_strictq1112 (hcert : StrictQ1112ResidualCertificates)
    (S : NS) (hq : S.q = 11 ∨ S.q = 12)
    (hn7 : 7 ≤ S.Pleft.card) (hn11 : S.Pleft.card ≤ 11) :
    Bq S.q S.Pleft.card + 1 ≤ S.W0 := by
  have h11 : ∀ T : NS, T.q = 11 → 7 ≤ T.Pleft.card → T.Pleft.card ≤ 11 →
      Bq 11 T.Pleft.card + 1 ≤ T.W0 := by
    intro T hTq hn7T hn11T
    by_cases hs0 : T.p (T.q - 1) = 0
    · have hlast : T.p 10 = 0 := by simpa [hTq] using hs0
      have hn : T.Pleft.card = 7 ∨ T.Pleft.card = 8 ∨ T.Pleft.card = 9 ∨
          T.Pleft.card = 10 ∨ T.Pleft.card = 11 := by omega
      rcases hn with hn | hn | hn | hn | hn
      · have h := hcert.q11.margin7 T hTq hlast hn
        rw [hn]
        linarith
      · have h := hcert.q11.margin8 T hTq hlast hn
        rw [hn]
        linarith
      · have h := hcert.q11.margin9 T hTq hlast hn
        rw [hn]
        linarith
      · by_cases hp : IsProfile460 T
        · simpa [hTq, hn] using
            (prop_profile460 hcert.free460 hcert.zero460 T (by omega) (by omega) hp)
        · simpa [hn] using hcert.q11.other10 T hTq hlast hn hp
      · by_cases hc : Paper6Corrected.IsConcentrated T
        · have h := hcert.concentrated T (by omega) (by omega) hc
          simpa [hTq, hn] using h
        · simpa [hn] using hcert.q11.other11 T hTq hlast hn hc
    · simpa [hTq] using strict_of_topLayer hcert.top T (Or.inl hTq) hn7T hn11T
        (Nat.pos_of_ne_zero hs0)
  rcases hq with hTq | hTq
  · simpa [hTq] using h11 S hTq hn7 hn11
  · by_cases hs0 : S.p (S.q - 1) = 0
    · have hlast : S.p 11 = 0 := by simpa [hTq] using hs0
      by_cases hn10 : S.Pleft.card ≤ 10
      · have h := strict_q12_of_strict_q11 S hTq hlast rfl hn7 hn10 h11
        simpa [hTq] using h
      · have hn : S.Pleft.card = 11 := by omega
        rw [hTq, hn]
        by_cases hcond : profileP3 S < 11 ∨ 1 ≤ S.p 3
        · have hR := hcert.slack11 S hTq hlast hn hcond
          exact strict_q12_of_strict_q11_at_11 S hTq hlast hn h11 hR
        · push Not at hcond
          have hP3le := profileP3_le_card S (by omega)
          rw [hn] at hP3le
          have hP3 : profileP3 S = 11 := by omega
          have hp30 : S.p 3 = 0 := by omega
          by_cases hp20 : S.p 2 = 0
          · have hp1 : S.p 1 = S.Pleft.card := by
              unfold profileP3 at hP3
              omega
            have hc := concentrated_of_p1_eq_card S (by omega) hp1
            simpa [hTq, hn] using hcert.concentrated S (by omega) (by omega) hc
          · have h := hcert.support12 S hTq hlast hn hP3 hp30
              (Nat.one_le_iff_ne_zero.mpr hp20)
            have hltQ : (Bq 12 11 : ℚ) < (S.W0 : ℚ) := by
              have hpos : (0 : ℚ) < (1211449857 / 167960 : ℚ) := by norm_num
              linarith
            have hlt : Bq 12 11 < S.W0 := by exact_mod_cast hltQ
            omega
    · exact strict_of_topLayer hcert.top S (Or.inr hTq) hn7 hn11
        (Nat.pos_of_ne_zero hs0)

#print axioms NumericalSemigroup.Paper11.truncPhi_eq_final
#print axioms NumericalSemigroup.Paper11.Bq11_eq_table
#print axioms NumericalSemigroup.Paper11.Bq12_eq_table
#print axioms NumericalSemigroup.Paper11.slack12_7
#print axioms NumericalSemigroup.Paper11.slack12_11
#print axioms NumericalSemigroup.Paper11.boolDefect_12_10_le
#print axioms NumericalSemigroup.Paper11.topLayer_margin_lower
#print axioms NumericalSemigroup.Paper11.defectF_bool_cases
#print axioms NumericalSemigroup.Paper11.defectF_le_of_boolean
#print axioms NumericalSemigroup.Paper11.lem_slack12_7_to_10
#print axioms NumericalSemigroup.Paper11.strict_q12_of_strict_q11
#print axioms NumericalSemigroup.Paper11.Pleft_card_eq_10_of_profile460
#print axioms NumericalSemigroup.Paper11.profile460Margin_pos
#print axioms NumericalSemigroup.Paper11.prop_profile460
#print axioms NumericalSemigroup.Paper11.concentrated_of_p1_eq_card
#print axioms NumericalSemigroup.Paper11.strict_of_topLayer
#print axioms NumericalSemigroup.Paper11.strict_q12_of_strict_q11_at_11
#print axioms NumericalSemigroup.Paper11.thm_strictq1112
#print axioms NumericalSemigroup.Paper11.defectF_bool_12_11_le_neg_of_zero
#print axioms NumericalSemigroup.Paper11.real_penalizedDefectF_le
#print axioms NumericalSemigroup.Paper11.defectF_12_11_le_slack_of_lambda103
#print axioms NumericalSemigroup.Paper11.slack12ElevenCertificate_of_lambda103
#print axioms NumericalSemigroup.Paper11.gLam_le_band_ratio
#print axioms NumericalSemigroup.Paper11.lambda103_le_nine_div_19_of_low_P3
#print axioms NumericalSemigroup.Paper11.lambda103LowP3Bound
#print axioms NumericalSemigroup.Paper11.lambda103Bound_of_cases
#print axioms NumericalSemigroup.Paper11.mem_support12Profiles_iff
#print axioms NumericalSemigroup.Paper11.lambdaCount_ratio_le
#print axioms NumericalSemigroup.Paper11.lambda103PositiveP3Bound_of_count

end NumericalSemigroup.Paper11
