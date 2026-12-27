import NumericalSemigroup.Paper5RealBoolean

/-!
# Paper 11: Boolean defect and row classification

This candidate reuses the real threshold integral from `Paper5RealBoolean`
and the cutoff analysis from `BooleanAllQ`.  The new content is the general
(`n ≥ 2`, not only `n ≥ q+1`) Boolean alternative in `lem:booleandefect`.
-/

open scoped BigOperators
open Finset MeasureTheory
open NumericalSemigroup

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper11

/-- The explicit value `F_q^(k)(n)` in Paper 11. -/
def booleanDefectTerm (q n k : ℕ) : ℤ :=
  (q : ℤ) * (Nat.choose (n + k - 2) k : ℤ) -
    ((n : ℤ) - 1) * (Nat.choose (n + k - 2) (k - 1) : ℤ) -
    (Nat.choose (n + q - 3) (q - 1) : ℤ)

/-- Type A: the entries at both `W_r-1` and `W_r` are one. -/
def IsRowA (q : ℕ) (s : ℕ → ℕ) (r : ℕ) : Prop :=
  s r + 2 ≤ BooleanAllQ.W q r

/-- Type B: only the last entry is one. -/
def IsRowB (q : ℕ) (s : ℕ → ℕ) (r : ℕ) : Prop :=
  s r + 1 = BooleanAllQ.W q r

/-- Type C: the row is identically zero. -/
def IsRowC (q : ℕ) (s : ℕ → ℕ) (r : ℕ) : Prop :=
  s r = BooleanAllQ.W q r

/-- Every cutoff row on the staircase has exactly one of the types A/B/C. -/
lemma row_type_trichotomy {q : ℕ} {s : ℕ → ℕ} {r : ℕ}
    (hr : s r ≤ BooleanAllQ.W q r) :
    IsRowA q s r ∨ IsRowB q s r ∨ IsRowC q s r := by
  unfold IsRowA IsRowB IsRowC
  omega

/-- A row of type B or C forces every later row to have type C. -/
lemma later_row_C_of_B_or_C {q : ℕ} {lam : ℕ → ℕ → ℤ}
    (h : BooleanAllQ.IsBoolTable q lam) {s : ℕ → ℕ}
    (hs : ∀ r, 2 ≤ r → r ≤ q →
      s r ≤ BooleanAllQ.W q r ∧
        ∀ w, 1 ≤ w → w ≤ BooleanAllQ.W q r →
          (lam r w = 1 ↔ s r < w))
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q)
    (hr : IsRowB q s r ∨ IsRowC q s r) :
    ∀ r', r < r' → r' ≤ q → IsRowC q s r' := by
  unfold IsRowB IsRowC at hr
  unfold IsRowC
  apply BooleanAllQ.cutoff_later_C h hs hr2 hrq
  omega

/-- There is at most one B-row. -/
lemma unique_row_B {q : ℕ} {lam : ℕ → ℕ → ℤ}
    (h : BooleanAllQ.IsBoolTable q lam) {s : ℕ → ℕ}
    (hs : ∀ r, 2 ≤ r → r ≤ q →
      s r ≤ BooleanAllQ.W q r ∧
        ∀ w, 1 ≤ w → w ≤ BooleanAllQ.W q r →
          (lam r w = 1 ↔ s r < w))
    {r₁ r₂ : ℕ} (h₁2 : 2 ≤ r₁) (h₁q : r₁ ≤ q)
    (h₂2 : 2 ≤ r₂) (h₂q : r₂ ≤ q)
    (hB₁ : IsRowB q s r₁) (hB₂ : IsRowB q s r₂) : r₁ = r₂ := by
  exact BooleanAllQ.unique_B_row h hs h₁2 h₁q h₂2 h₂q hB₁ hB₂

/-- Every row strictly before a B-row has type A. -/
lemma before_row_B_is_A {q : ℕ} {lam : ℕ → ℕ → ℤ}
    (h : BooleanAllQ.IsBoolTable q lam) {s : ℕ → ℕ}
    (hs : ∀ r, 2 ≤ r → r ≤ q →
      s r ≤ BooleanAllQ.W q r ∧
        ∀ w, 1 ≤ w → w ≤ BooleanAllQ.W q r →
          (lam r w = 1 ↔ s r < w))
    {k r : ℕ} (hk2 : 2 ≤ k) (hkq : k ≤ q) (hBk : IsRowB q s k)
    (hr2 : 2 ≤ r) (hrk : r < k) : IsRowA q s r := by
  exact BooleanAllQ.before_B_is_A h hs hk2 hkq hBk hr2 hrk

/-- Every row strictly after a B-row has type C. -/
lemma after_row_B_is_C {q : ℕ} {lam : ℕ → ℕ → ℤ}
    (h : BooleanAllQ.IsBoolTable q lam) {s : ℕ → ℕ}
    (hs : ∀ r, 2 ≤ r → r ≤ q →
      s r ≤ BooleanAllQ.W q r ∧
        ∀ w, 1 ≤ w → w ≤ BooleanAllQ.W q r →
          (lam r w = 1 ↔ s r < w))
    {k r : ℕ} (hk2 : 2 ≤ k) (hkq : k ≤ q) (hBk : IsRowB q s k)
    (hrk : k < r) (hrq : r ≤ q) : IsRowC q s r := by
  exact BooleanAllQ.after_B_is_C h hs hk2 hkq hBk hrk hrq

/-- If row `k` is the B-row, the Boolean defect is exactly
`booleanDefectTerm q n k`. -/
lemma booleanDefect_eq_term_of_row_B {n q : ℕ} (hn : 2 ≤ n)
    {lam : ℕ → ℕ → ℤ} (h : BooleanAllQ.IsBoolTable q lam)
    {s : ℕ → ℕ}
    (hs : ∀ r, 2 ≤ r → r ≤ q →
      s r ≤ BooleanAllQ.W q r ∧
        ∀ w, 1 ≤ w → w ≤ BooleanAllQ.W q r →
          (lam r w = 1 ↔ s r < w))
    {k : ℕ} (hk2 : 2 ≤ k) (hkq : k ≤ q) (hBk : IsRowB q s k) :
    BooleanAllQ.Fval n q lam = booleanDefectTerm q n k := by
  classical
  change s k + 1 = BooleanAllQ.W q k at hBk
  have halpha : ∀ r ∈ Finset.Icc 2 q,
      lam r (BooleanAllQ.W q r) - lam r (BooleanAllQ.W q r - 1) =
        if s r + 1 = BooleanAllQ.W q r then 1 else 0 := by
    intro r hr
    exact BooleanAllQ.top_diff_eq h hs (Finset.mem_Icc.mp hr).1
      (Finset.mem_Icc.mp hr).2
  have huniq : ∀ r, 2 ≤ r → r ≤ q → s r + 1 = BooleanAllQ.W q r → r = k := by
    intro r hr2 hrq hBr
    exact BooleanAllQ.unique_B_row h hs hr2 hrq hk2 hkq hBr hBk
  have halpha_eq : BooleanAllQ.alphaQ n q lam = BooleanAllQ.B n k := by
    unfold BooleanAllQ.alphaQ
    have hstep : ∀ r ∈ Finset.Icc 2 q,
        BooleanAllQ.B n r *
            (lam r (BooleanAllQ.W q r) - lam r (BooleanAllQ.W q r - 1)) =
          if r = k then BooleanAllQ.B n r else 0 := by
      intro r hr
      rw [halpha r hr]
      by_cases hrk : r = k
      · subst r
        simp [hBk]
      · have hnot : ¬ (s r + 1 = BooleanAllQ.W q r) := by
          intro hBr
          exact hrk (huniq r (Finset.mem_Icc.mp hr).1 (Finset.mem_Icc.mp hr).2 hBr)
        simp [hrk, hnot]
    calc
      ∑ r ∈ Finset.Icc 2 q, BooleanAllQ.B n r *
          (lam r (BooleanAllQ.W q r) - lam r (BooleanAllQ.W q r - 1)) =
          ∑ r ∈ Finset.Icc 2 q, (if r = k then BooleanAllQ.B n r else 0) :=
        Finset.sum_congr rfl hstep
      _ = BooleanAllQ.B n k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro r _ hrne
          simp [hrne]
        · intro hknot
          exact absurd (Finset.mem_Icc.mpr ⟨hk2, hkq⟩) hknot
  have hCrow : ∀ r ∈ Finset.Icc 2 (q - 1),
      lam r (BooleanAllQ.W q r - 1) = if r < k then 1 else 0 := by
    intro r hr
    obtain ⟨hr2, hrq1⟩ := Finset.mem_Icc.mp hr
    have hrq : r ≤ q := by omega
    by_cases hrk : r < k
    · rw [if_pos hrk]
      have hA := BooleanAllQ.before_B_is_A h hs hk2 hkq hBk hr2 hrk
      exact (BooleanAllQ.top_pred_eq_one_iff h hs hr2 hrq).mpr hA
    · rw [if_neg hrk]
      rw [BooleanAllQ.lam_top_pred_eq h hs hr2 hrq]
      have hnotlt : ¬ (s r + 1 < BooleanAllQ.W q r) := by
        by_cases hreq : r = k
        · subst r
          omega
        · have hgt : k < r := by omega
          have hC := BooleanAllQ.after_B_is_C h hs hk2 hkq hBk hgt hrq
          omega
      rw [if_neg hnotlt]
  have hCval_eq : BooleanAllQ.Cval n q lam =
      (n : ℤ) + ∑ r ∈ Finset.Icc 2 (k - 1), BooleanAllQ.B n r := by
    unfold BooleanAllQ.Cval
    congr 1
    have hsum1 : (∑ r ∈ Finset.Icc 2 (q - 1),
        BooleanAllQ.B n r * lam r (BooleanAllQ.W q r - 1)) =
        ∑ r ∈ Finset.Icc 2 (q - 1),
          BooleanAllQ.B n r * (if r < k then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [hCrow r hr]
    rw [hsum1]
    have hsum2 : (∑ r ∈ Finset.Icc 2 (q - 1),
        BooleanAllQ.B n r * (if r < k then (1 : ℤ) else 0)) =
        ∑ r ∈ Finset.Icc 2 (q - 1), (if r < k then BooleanAllQ.B n r else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      split_ifs <;> simp
    rw [hsum2]
    have hfilter : (Finset.Icc 2 (q - 1)).filter (fun r => r < k) =
        Finset.Icc 2 (k - 1) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← Finset.sum_filter, hfilter]
  unfold BooleanAllQ.Fval booleanDefectTerm
  rw [halpha_eq, hCval_eq, BooleanAllQ.hockey n hn k hk2]
  rfl

/-- If there is no B-row, the defect has the coarse upper bound stated in
Paper 11. -/
lemma booleanDefect_le_of_no_row_B {n q : ℕ} (hn : 2 ≤ n)
    {lam : ℕ → ℕ → ℤ} (h : BooleanAllQ.IsBoolTable q lam)
    {s : ℕ → ℕ}
    (hs : ∀ r, 2 ≤ r → r ≤ q →
      s r ≤ BooleanAllQ.W q r ∧
        ∀ w, 1 ≤ w → w ≤ BooleanAllQ.W q r →
          (lam r w = 1 ↔ s r < w))
    (hno : ¬ ∃ k, 2 ≤ k ∧ k ≤ q ∧ IsRowB q s k) :
    BooleanAllQ.Fval n q lam ≤
      -((n : ℤ) - 1) * (n : ℤ) - (Nat.choose (n + q - 3) (q - 1) : ℤ) := by
  classical
  have htop0 : ∀ r ∈ Finset.Icc 2 q,
      lam r (BooleanAllQ.W q r) - lam r (BooleanAllQ.W q r - 1) = 0 := by
    intro r hr
    rw [BooleanAllQ.top_diff_eq h hs (Finset.mem_Icc.mp hr).1
      (Finset.mem_Icc.mp hr).2]
    have hnot : ¬ (s r + 1 = BooleanAllQ.W q r) := by
      intro hBr
      exact hno ⟨r, (Finset.mem_Icc.mp hr).1, (Finset.mem_Icc.mp hr).2, hBr⟩
    simp [hnot]
  have hα0 : BooleanAllQ.alphaQ n q lam = 0 := by
    unfold BooleanAllQ.alphaQ
    apply Finset.sum_eq_zero
    intro r hr
    rw [htop0 r hr]
    ring
  have hCge : (n : ℤ) ≤ BooleanAllQ.Cval n q lam := by
    unfold BooleanAllQ.Cval
    have hsum_nonneg : (0 : ℤ) ≤
        ∑ r ∈ Finset.Icc 2 (q - 1),
          BooleanAllQ.B n r * lam r (BooleanAllQ.W q r - 1) := by
      apply Finset.sum_nonneg
      intro r hr
      obtain ⟨hr2, hrq1⟩ := Finset.mem_Icc.mp hr
      have hrq : r ≤ q := by omega
      have hW2 : 2 ≤ BooleanAllQ.W q r := by unfold BooleanAllQ.W; omega
      have hw1 : 1 ≤ BooleanAllQ.W q r - 1 := by omega
      have hwW : BooleanAllQ.W q r - 1 ≤ BooleanAllQ.W q r := by omega
      have hBr : (0 : ℤ) ≤ BooleanAllQ.B n r := by
        dsimp [BooleanAllQ.B]
        positivity
      have hlam0 : (0 : ℤ) ≤ lam r (BooleanAllQ.W q r - 1) := by
        rcases h.bool r (BooleanAllQ.W q r - 1) hr2 hrq hw1 hwW with h0 | h1
        · rw [h0]
        · rw [h1]; norm_num
      exact mul_nonneg hBr hlam0
    linarith
  have hnZ : (2 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
  have hn1 : (1 : ℤ) ≤ (n : ℤ) - 1 := by linarith
  have hmul : ((n : ℤ) - 1) * (n : ℤ) ≤
      ((n : ℤ) - 1) * BooleanAllQ.Cval n q lam := by
    exact mul_le_mul_of_nonneg_left hCge (by linarith)
  unfold BooleanAllQ.Fval
  rw [hα0]
  linarith

/-- Boolean alternative from `lem:booleandefect`, including the intended
B-row uniqueness statement (numerical values at distinct `k` need not differ). -/
lemma booleanDefect_alternative {n q : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n)
    {lam : ℕ → ℕ → ℤ} (h : BooleanAllQ.IsBoolTable q lam) :
    BooleanAllQ.Fval n q lam ≤
        -((n : ℤ) - 1) * (n : ℤ) - (Nat.choose (n + q - 3) (q - 1) : ℤ) ∨
      ∃ k : ℕ, 2 ≤ k ∧ k ≤ q ∧
        BooleanAllQ.Fval n q lam = booleanDefectTerm q n k := by
  classical
  obtain ⟨s, hs⟩ := BooleanAllQ.exists_cutoffs h
  by_cases hex : ∃ k, 2 ≤ k ∧ k ≤ q ∧ IsRowB q s k
  · obtain ⟨k, hk2, hkq, hBk⟩ := hex
    exact Or.inr ⟨k, hk2, hkq, booleanDefect_eq_term_of_row_B hn h hs hk2 hkq hBk⟩
  · exact Or.inl (booleanDefect_le_of_no_row_B hn h hs hex)

/-- The threshold-integral identity in `lem:booleandefect`, reused from the
existing real Boolean development. -/
theorem lem_booleandefect_integral {q n : ℕ} (_hq : 4 ≤ q) (_hn : 2 ≤ n)
    {lam : ℕ → ℕ → ℝ} (hlam : Paper5RealBoolean.IsNormTable q lam) :
    Paper5RealBoolean.FqR n q lam =
      ∫ θ in (0 : ℝ)..1, Paper5RealBoolean.FqR n q
        (Paper5RealBoolean.threshR lam θ) := by
  exact (Paper5RealBoolean.integral_FqR_thresh hlam n).symm

/-- Full real-table form of `lem:booleandefect`: the integral identity and,
at every threshold, the coarse bound or the explicit B-row value. -/
theorem lem_booleandefect {q n : ℕ} (hq : 4 ≤ q) (hn : 2 ≤ n)
    {lam : ℕ → ℕ → ℝ} (hlam : Paper5RealBoolean.IsNormTable q lam) :
    Paper5RealBoolean.FqR n q lam =
        (∫ θ in (0 : ℝ)..1, Paper5RealBoolean.FqR n q
          (Paper5RealBoolean.threshR lam θ)) ∧
      ∀ θ : ℝ,
        BooleanAllQ.Fval n q (Paper5RealBoolean.threshInt lam θ) ≤
            -((n : ℤ) - 1) * (n : ℤ) -
              (Nat.choose (n + q - 3) (q - 1) : ℤ) ∨
          ∃ k : ℕ, 2 ≤ k ∧ k ≤ q ∧
            BooleanAllQ.Fval n q (Paper5RealBoolean.threshInt lam θ) =
              booleanDefectTerm q n k := by
  constructor
  · exact lem_booleandefect_integral hq hn hlam
  · intro θ
    exact booleanDefect_alternative hq hn (Paper5RealBoolean.isBoolTable_thresh hlam θ)


end NumericalSemigroup.Paper11
