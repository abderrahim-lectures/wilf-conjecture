import Mathlib
import NumericalSemigroup.BooleanAllQ
import NumericalSemigroup.GeneralProfileBands
import NumericalSemigroup.GeneralTruncation
import NumericalSemigroup.RealEnvelope
import NumericalSemigroup.Paper5Depth5

/-!
# Real normalized band tables and the Boolean truncation defect

We lift `BooleanAllQ.bool_truncation_defect` from Boolean tables to real
normalized tables by the threshold integral.  Then we apply it to the
semigroup band table `λ_{r,w} = h_r^{(w)}/B_r` of `GeneralProfileBands`,
obtaining the semigroup defect inequality used in `lem:d6bool`, `lem:d7bool`
and `cor:largen`.
-/

open scoped BigOperators
open Finset MeasureTheory
open scoped ENNReal
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands

namespace Paper5RealBoolean

/-! ## Real table formulation -/

/-- Real version of `F_q(n;λ)`. -/
noncomputable def FqR (n q : ℕ) (lam : ℕ → ℕ → ℝ) : ℝ :=
  (q : ℝ) * (∑ r ∈ Finset.Icc 2 q,
      ((BooleanAllQ.B n r : ℤ) : ℝ) *
        (lam r (BooleanAllQ.W q r) - lam r (BooleanAllQ.W q r - 1))) -
    ((n : ℝ) - 1) *
      ((n : ℝ) + ∑ r ∈ Finset.Icc 2 (q - 1),
        ((BooleanAllQ.B n r : ℤ) : ℝ) * lam r (BooleanAllQ.W q r - 1)) -
    (Nat.choose (n + q - 3) (q - 1) : ℝ)

/-- A normalized real band table: zero at `w=0`, values in `[0,1]` on the
staircase, monotone in `w` and nonincreasing in `r`. -/
structure IsNormTable (q : ℕ) (lam : ℕ → ℕ → ℝ) : Prop where
  zero : ∀ r, lam r 0 = 0
  nonneg : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ q + 1 - r → 0 ≤ lam r w
  le_one : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w ≤ q + 1 - r → lam r w ≤ 1
  wmono : ∀ r w, 2 ≤ r → r ≤ q → 1 ≤ w → w + 1 ≤ q + 1 - r →
    lam r w ≤ lam r (w + 1)
  rmono : ∀ r w, 3 ≤ r → r ≤ q → 1 ≤ w → w ≤ q + 1 - r →
    lam r w ≤ lam (r - 1) w

/-- Boolean threshold (integer table) at level `θ`. -/
noncomputable def threshInt (lam : ℕ → ℕ → ℝ) (θ : ℝ) (r w : ℕ) : ℤ :=
  if w = 0 then 0 else if θ ≤ lam r w then 1 else 0

/-- Real version of the same threshold table. -/
noncomputable def threshR (lam : ℕ → ℕ → ℝ) (θ : ℝ) (r w : ℕ) : ℝ :=
  if w = 0 then 0 else if θ ≤ lam r w then 1 else 0

lemma threshInt_cast (lam : ℕ → ℕ → ℝ) (θ : ℝ) (r w : ℕ) :
    ((threshInt lam θ r w : ℤ) : ℝ) = threshR lam θ r w := by
  unfold threshInt threshR
  by_cases hw : w = 0
  · simp [hw]
  · simp [hw]

lemma isBoolTable_thresh {q : ℕ} {lam : ℕ → ℕ → ℝ}
    (hlam : IsNormTable q lam) (θ : ℝ) :
    BooleanAllQ.IsBoolTable q (threshInt lam θ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r; simp [threshInt]
  · intro r w hr2 hrq hw1 hwW
    have hwne : w ≠ 0 := by omega
    simp only [threshInt, hwne, if_false]
    split_ifs <;> simp
  · intro r w hr2 hrq hw1 hwW
    have hwne : w ≠ 0 := by omega
    have hwne' : w + 1 ≠ 0 := by omega
    have hwW' : w + 1 ≤ q + 1 - r := by unfold BooleanAllQ.W at hwW; exact hwW
    have hle := hlam.wmono r w hr2 hrq hw1 hwW'
    simp only [threshInt, hwne, hwne', if_false]
    by_cases h : θ ≤ lam r w
    · have h' : θ ≤ lam r (w + 1) := le_trans h hle
      simp [h, h']
    · by_cases h' : θ ≤ lam r (w + 1) <;> simp [h, h']
  · intro r w hr3 hrq hw1 hwW
    have hwne : w ≠ 0 := by omega
    have hwW' : w ≤ q + 1 - r := by unfold BooleanAllQ.W at hwW; omega
    have hle := hlam.rmono r w hr3 hrq hw1 hwW'
    simp only [threshInt, hwne, if_false]
    by_cases h : θ ≤ lam r w
    · have h' : θ ≤ lam (r - 1) w := le_trans h hle
      simp [h, h']
    · by_cases h' : θ ≤ lam (r - 1) w <;> simp [h, h']

lemma FqR_thresh_eq (n q : ℕ) (lam : ℕ → ℕ → ℝ) (θ : ℝ) :
    FqR n q (threshR lam θ) =
      (BooleanAllQ.Fval n q (threshInt lam θ) : ℝ) := by
  unfold FqR BooleanAllQ.Fval BooleanAllQ.alphaQ BooleanAllQ.Cval
  push_cast
  simp only [threshInt_cast]

/-! ## Threshold integral -/

lemma intervalIntegrable_threshR (lam : ℕ → ℕ → ℝ) (r w : ℕ) :
    IntervalIntegrable (fun θ : ℝ => threshR lam θ r w) volume 0 1 := by
  by_cases hw : w = 0
  · have hfun : (fun θ : ℝ => threshR lam θ r w) = fun _ => (0 : ℝ) := by
      ext θ; simp [threshR, hw]
    rw [hfun]
    exact intervalIntegrable_const
  · have hfun : (fun θ : ℝ => threshR lam θ r w) =
        fun θ : ℝ => if θ ≤ lam r w then (1 : ℝ) else 0 := by
      ext θ; simp [threshR, hw]
    rw [hfun]
    exact RealEnvelope.intervalIntegrable_indicator_le (lam r w)

lemma integral_threshR {q : ℕ} {lam : ℕ → ℕ → ℝ} (hlam : IsNormTable q lam)
    {r w : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ q) (hwW : w ≤ q + 1 - r) :
    (∫ θ in (0 : ℝ)..1, threshR lam θ r w) = lam r w := by
  by_cases hw : w = 0
  · have hfun : (fun θ : ℝ => threshR lam θ r w) = fun _ => (0 : ℝ) := by
      ext θ; simp [threshR, hw]
    rw [hfun, intervalIntegral.integral_const, hw, hlam.zero r]
    simp
  · have hw1 : 1 ≤ w := by omega
    have hfun : (fun θ : ℝ => threshR lam θ r w) =
        fun θ : ℝ => if θ ≤ lam r w then (1 : ℝ) else 0 := by
      ext θ; simp [threshR, hw]
    rw [hfun]
    exact RealEnvelope.integral_indicator_le (lam r w)
      (hlam.nonneg r w hr2 hrq hw1 hwW) (hlam.le_one r w hr2 hrq hw1 hwW)

lemma intervalIntegrable_FqR_thresh {q : ℕ} (lam : ℕ → ℕ → ℝ) (n : ℕ) :
    IntervalIntegrable (fun θ : ℝ => FqR n q (threshR lam θ)) volume 0 1 := by
  let A : ℝ → ℝ := fun θ => ∑ r ∈ Finset.Icc 2 q,
    ((BooleanAllQ.B n r : ℤ) : ℝ) *
      (threshR lam θ r (BooleanAllQ.W q r) -
        threshR lam θ r (BooleanAllQ.W q r - 1))
  let B : ℝ → ℝ := fun θ => (n : ℝ) +
    ∑ r ∈ Finset.Icc 2 (q - 1),
      ((BooleanAllQ.B n r : ℤ) : ℝ) * threshR lam θ r (BooleanAllQ.W q r - 1)
  have htermA : ∀ r ∈ Finset.Icc 2 q, IntervalIntegrable
      (fun θ : ℝ => ((BooleanAllQ.B n r : ℤ) : ℝ) *
        (threshR lam θ r (BooleanAllQ.W q r) -
          threshR lam θ r (BooleanAllQ.W q r - 1))) volume 0 1 := by
    intro r _
    exact ((intervalIntegrable_threshR lam r (BooleanAllQ.W q r)).sub
      (intervalIntegrable_threshR lam r (BooleanAllQ.W q r - 1))).const_mul _
  have htermB : ∀ r ∈ Finset.Icc 2 (q - 1), IntervalIntegrable
      (fun θ : ℝ => ((BooleanAllQ.B n r : ℤ) : ℝ) *
        threshR lam θ r (BooleanAllQ.W q r - 1)) volume 0 1 := by
    intro r _
    exact (intervalIntegrable_threshR lam r (BooleanAllQ.W q r - 1)).const_mul _
  have hA_int : IntervalIntegrable A volume 0 1 := by
    have h := IntervalIntegrable.sum (Finset.Icc 2 q) htermA
    convert h using 1; ext θ; simp [A, Finset.sum_apply]
  have hB_int : IntervalIntegrable B volume 0 1 := by
    have h1 : IntervalIntegrable (fun _ : ℝ => (n : ℝ)) volume 0 1 :=
      intervalIntegrable_const
    have h2 := IntervalIntegrable.sum (Finset.Icc 2 (q - 1)) htermB
    have h2' : IntervalIntegrable (fun θ : ℝ =>
        ∑ r ∈ Finset.Icc 2 (q - 1),
          ((BooleanAllQ.B n r : ℤ) : ℝ) * threshR lam θ r (BooleanAllQ.W q r - 1))
        volume 0 1 := by
      convert h2 using 1; ext θ; simp [Finset.sum_apply]
    have h := h1.add h2'
    simpa [B] using h
  have h1 := hA_int.const_mul (q : ℝ)
  have h2 := hB_int.const_mul ((n : ℝ) - 1)
  have h3 : IntervalIntegrable (fun _ : ℝ =>
      (Nat.choose (n + q - 3) (q - 1) : ℝ)) volume 0 1 := intervalIntegrable_const
  have h := (h1.sub h2).sub h3
  convert h using 1
  ext θ; simp [FqR, A, B]

/-- Integral of the real table functional under thresholding. -/
lemma integral_FqR_thresh {q : ℕ} {lam : ℕ → ℕ → ℝ} (hlam : IsNormTable q lam)
    (n : ℕ) :
    (∫ θ in (0 : ℝ)..1, FqR n q (threshR lam θ)) = FqR n q lam := by
  let A : ℝ → ℝ := fun θ => ∑ r ∈ Finset.Icc 2 q,
    ((BooleanAllQ.B n r : ℤ) : ℝ) *
      (threshR lam θ r (BooleanAllQ.W q r) -
        threshR lam θ r (BooleanAllQ.W q r - 1))
  let B : ℝ → ℝ := fun θ => (n : ℝ) +
    ∑ r ∈ Finset.Icc 2 (q - 1),
      ((BooleanAllQ.B n r : ℤ) : ℝ) * threshR lam θ r (BooleanAllQ.W q r - 1)
  have htermA : ∀ r ∈ Finset.Icc 2 q, IntervalIntegrable
      (fun θ : ℝ => ((BooleanAllQ.B n r : ℤ) : ℝ) *
        (threshR lam θ r (BooleanAllQ.W q r) -
          threshR lam θ r (BooleanAllQ.W q r - 1))) volume 0 1 := by
    intro r _
    exact ((intervalIntegrable_threshR lam r (BooleanAllQ.W q r)).sub
      (intervalIntegrable_threshR lam r (BooleanAllQ.W q r - 1))).const_mul _
  have htermB : ∀ r ∈ Finset.Icc 2 (q - 1), IntervalIntegrable
      (fun θ : ℝ => ((BooleanAllQ.B n r : ℤ) : ℝ) *
        threshR lam θ r (BooleanAllQ.W q r - 1)) volume 0 1 := by
    intro r _
    exact (intervalIntegrable_threshR lam r (BooleanAllQ.W q r - 1)).const_mul _
  have hA_int : IntervalIntegrable A volume 0 1 := by
    have h := IntervalIntegrable.sum (Finset.Icc 2 q) htermA
    convert h using 1; ext θ; simp [A, Finset.sum_apply]
  have hB_int : IntervalIntegrable B volume 0 1 := by
    have h1 : IntervalIntegrable (fun _ : ℝ => (n : ℝ)) volume 0 1 :=
      intervalIntegrable_const
    have h2 := IntervalIntegrable.sum (Finset.Icc 2 (q - 1)) htermB
    have h2' : IntervalIntegrable (fun θ : ℝ =>
        ∑ r ∈ Finset.Icc 2 (q - 1),
          ((BooleanAllQ.B n r : ℤ) : ℝ) * threshR lam θ r (BooleanAllQ.W q r - 1))
        volume 0 1 := by
      convert h2 using 1; ext θ; simp [Finset.sum_apply]
    have h := h1.add h2'
    simpa [B] using h
  have hA_eval : (∫ θ in (0 : ℝ)..1, A θ) =
      ∑ r ∈ Finset.Icc 2 q,
        ((BooleanAllQ.B n r : ℤ) : ℝ) *
          (lam r (BooleanAllQ.W q r) - lam r (BooleanAllQ.W q r - 1)) := by
    dsimp [A]
    rw [RealEnvelope.integral_finset_sum_real _ _ htermA]
    apply Finset.sum_congr rfl
    intro r hr
    obtain ⟨hr2, hrq⟩ := Finset.mem_Icc.mp hr
    rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_threshR lam r (BooleanAllQ.W q r))
      (intervalIntegrable_threshR lam r (BooleanAllQ.W q r - 1))]
    have h1 : (∫ θ in (0 : ℝ)..1, threshR lam θ r (BooleanAllQ.W q r)) =
        lam r (BooleanAllQ.W q r) := by
      refine integral_threshR hlam hr2 hrq ?_
      dsimp [BooleanAllQ.W]; omega
    have h2 : (∫ θ in (0 : ℝ)..1, threshR lam θ r (BooleanAllQ.W q r - 1)) =
        lam r (BooleanAllQ.W q r - 1) := by
      refine integral_threshR hlam hr2 hrq ?_
      dsimp [BooleanAllQ.W]; omega
    rw [h1, h2]
  have hB_eval : (∫ θ in (0 : ℝ)..1, B θ) =
      (n : ℝ) + ∑ r ∈ Finset.Icc 2 (q - 1),
        ((BooleanAllQ.B n r : ℤ) : ℝ) * lam r (BooleanAllQ.W q r - 1) := by
    dsimp [B]
    have h1 : IntervalIntegrable (fun _ : ℝ => (n : ℝ)) volume 0 1 :=
      intervalIntegrable_const
    have h2 := IntervalIntegrable.sum (Finset.Icc 2 (q - 1)) htermB
    have h2' : IntervalIntegrable (fun θ : ℝ =>
        ∑ r ∈ Finset.Icc 2 (q - 1),
          ((BooleanAllQ.B n r : ℤ) : ℝ) * threshR lam θ r (BooleanAllQ.W q r - 1))
        volume 0 1 := by
      convert h2 using 1; ext θ; simp [Finset.sum_apply]
    rw [intervalIntegral.integral_add h1 h2']
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, one_smul]
    congr 1
    rw [RealEnvelope.integral_finset_sum_real _ _ htermB]
    apply Finset.sum_congr rfl
    intro r hr
    obtain ⟨hr2, hrq1⟩ := Finset.mem_Icc.mp hr
    have hrq : r ≤ q := by omega
    rw [intervalIntegral.integral_const_mul]
    congr 1
    refine integral_threshR hlam hr2 hrq ?_
    dsimp [BooleanAllQ.W]; omega
  have hconst_eval : (∫ _θ in (0 : ℝ)..1,
      (Nat.choose (n + q - 3) (q - 1) : ℝ)) =
      (Nat.choose (n + q - 3) (q - 1) : ℝ) := by
    rw [intervalIntegral.integral_const]; simp
  have h1 := hA_int.const_mul (q : ℝ)
  have h2 := hB_int.const_mul ((n : ℝ) - 1)
  have h3 : IntervalIntegrable (fun _ : ℝ =>
      (Nat.choose (n + q - 3) (q - 1) : ℝ)) volume 0 1 := intervalIntegrable_const
  rw [show (fun θ : ℝ => FqR n q (threshR lam θ)) =
      fun θ => (q : ℝ) * A θ - ((n : ℝ) - 1) * B θ -
        (Nat.choose (n + q - 3) (q - 1) : ℝ) by ext θ; rfl]
  rw [intervalIntegral.integral_sub (h1.sub h2) h3]
  rw [intervalIntegral.integral_sub h1 h2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hA_eval, hB_eval,
    hconst_eval]
  rfl

/-- **Real-table Boolean truncation defect**: for every normalized real table
on the staircase and `q ≥ 4`, `n ≥ q+1`, `F_q(n;λ) ≤ 0`. -/
theorem real_table_defect {n q : ℕ} (hq : 4 ≤ q) (hn : q + 1 ≤ n)
    {lam : ℕ → ℕ → ℝ} (hlam : IsNormTable q lam) :
    FqR n q lam ≤ 0 := by
  have hpoint : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      FqR n q (threshR lam θ) ≤ 0 := by
    intro θ _
    rw [FqR_thresh_eq]
    have hF0 : BooleanAllQ.Fval n q (threshInt lam θ) ≤ 0 :=
      BooleanAllQ.Fval_nonpos hq hn (isBoolTable_thresh hlam θ)
    exact_mod_cast hF0
  have hInt := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1)
    (f := fun θ : ℝ => FqR n q (threshR lam θ)) (g := fun _ : ℝ => (0 : ℝ))
    (by norm_num) (intervalIntegrable_FqR_thresh lam n) intervalIntegrable_const
    hpoint
  rw [intervalIntegral.integral_const] at hInt
  simp only [sub_zero, one_smul] at hInt
  rw [integral_FqR_thresh hlam] at hInt
  exact hInt

/-! ## Application to the semigroup band table -/

lemma isNormTable_gLam (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card) :
    IsNormTable S.q (fun r w => (gLam S r w : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r; simp [gLam]
  · intro r w hr2 hrq hw1 hwW
    exact_mod_cast gLam_nonneg S hn r w
  · intro r w hr2 hrq hw1 hwW
    have h := gLam_le_one S (by omega : 2 ≤ S.q) hn hr2 w
    exact_mod_cast h
  · intro r w hr2 hrq hw1 hwW
    have h := gLam_mono_w S hn hr2 w
    exact_mod_cast h
  · intro r w hr3 hrq hw1 hwW
    have h := gLam_mono_r S (by omega : 2 ≤ S.q) hn (r := r) (w := w) hr3
    exact_mod_cast h

lemma B_cast_eq_gB (n r : ℕ) :
    ((BooleanAllQ.B n r : ℤ) : ℝ) = (gB n r : ℝ) := by
  unfold BooleanAllQ.B gB
  push_cast
  rfl

/-- Semigroup form of the Boolean truncation defect: for any numerical
semigroup of depth `q ≥ 4` and `n = |P ∩ L| ≥ q+1`,
`q α_q ≤ (n-1) C + binom(n+q-3,q-1)` with `C = Σ_{i<q} α_i`. -/
theorem semigroup_defect_int (S : NS) (hq : 4 ≤ S.q)
    (hn : S.q + 1 ≤ S.Pleft.card) :
    (S.q : ℤ) * (S.alpha S.q : ℤ) ≤
      ((S.Pleft.card : ℤ) - 1) *
        (∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)) +
      (Nat.choose (S.Pleft.card + S.q - 3) (S.q - 1) : ℤ) := by
  classical
  have hn2 : 2 ≤ S.Pleft.card := by omega
  have hreal := real_table_defect (n := S.Pleft.card) (q := S.q) hq hn
    (isNormTable_gLam S hq hn2)
  -- rewrite hreal as the integer inequality cast to ℝ
  have hα := alpha_q_eq_sum_B_lambda S hq hn2
  have hC := C_eq_n_add_sum_B_lambda S hq hn2
  have hαR : (S.alpha S.q : ℝ) =
      ∑ r ∈ Finset.Icc 2 S.q,
        (gB S.Pleft.card r : ℝ) *
          ((gLam S r (S.q + 1 - r) : ℝ) - (gLam S r (S.q - r) : ℝ)) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) hα
    push_cast at h
    exact h
  have hCR : ((∑ i ∈ Finset.range S.q, S.alpha i : ℕ) : ℝ) =
      (S.Pleft.card : ℝ) +
        ∑ r ∈ Finset.Icc 2 (S.q - 1),
          (gB S.Pleft.card r : ℝ) * (gLam S r (S.q - r) : ℝ) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) hC
    push_cast at h
    rw [Nat.cast_sum]
    exact h
  have hFval : FqR S.Pleft.card S.q (fun r w => (gLam S r w : ℝ)) =
      ((S.q : ℤ) * (S.alpha S.q : ℤ) -
        ((S.Pleft.card : ℤ) - 1) *
          (∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)) -
        (Nat.choose (S.Pleft.card + S.q - 3) (S.q - 1) : ℤ) : ℤ) := by
    unfold FqR
    have hsum1 : (∑ r ∈ Finset.Icc 2 S.q,
        ((BooleanAllQ.B S.Pleft.card r : ℤ) : ℝ) *
          ((fun r w => (gLam S r w : ℝ)) r (BooleanAllQ.W S.q r) -
            (fun r w => (gLam S r w : ℝ)) r (BooleanAllQ.W S.q r - 1))) =
        (S.alpha S.q : ℝ) := by
      have hcongr : (∑ r ∈ Finset.Icc 2 S.q,
          ((BooleanAllQ.B S.Pleft.card r : ℤ) : ℝ) *
            ((fun r w => (gLam S r w : ℝ)) r (BooleanAllQ.W S.q r) -
              (fun r w => (gLam S r w : ℝ)) r (BooleanAllQ.W S.q r - 1))) =
          ∑ r ∈ Finset.Icc 2 S.q,
            ((BooleanAllQ.B S.Pleft.card r : ℤ) : ℝ) *
              ((gLam S r (S.q + 1 - r) : ℝ) - (gLam S r (S.q - r) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hrq : r ≤ S.q := (Finset.mem_Icc.mp hr).2
        have hw : S.q + 1 - r - 1 = S.q - r := by omega
        rw [show BooleanAllQ.W S.q r = S.q + 1 - r by rfl, hw]
      have hsumB : (∑ r ∈ Finset.Icc 2 S.q,
          ((BooleanAllQ.B S.Pleft.card r : ℤ) : ℝ) *
            ((gLam S r (S.q + 1 - r) : ℝ) - (gLam S r (S.q - r) : ℝ))) =
          ∑ r ∈ Finset.Icc 2 S.q,
            (gB S.Pleft.card r : ℝ) *
              ((gLam S r (S.q + 1 - r) : ℝ) - (gLam S r (S.q - r) : ℝ)) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [B_cast_eq_gB]
      rw [hcongr, hsumB, ← hαR]
    have hsum2 : (∑ r ∈ Finset.Icc 2 (S.q - 1),
        ((BooleanAllQ.B S.Pleft.card r : ℤ) : ℝ) *
          (fun r w => (gLam S r w : ℝ)) r (BooleanAllQ.W S.q r - 1)) =
        ((∑ i ∈ Finset.range S.q, S.alpha i : ℕ) : ℝ) - (S.Pleft.card : ℝ) := by
      have hcongr : (∑ r ∈ Finset.Icc 2 (S.q - 1),
          ((BooleanAllQ.B S.Pleft.card r : ℤ) : ℝ) *
            (fun r w => (gLam S r w : ℝ)) r (BooleanAllQ.W S.q r - 1)) =
          ∑ r ∈ Finset.Icc 2 (S.q - 1),
            ((BooleanAllQ.B S.Pleft.card r : ℤ) : ℝ) * (gLam S r (S.q - r) : ℝ) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hrq : r ≤ S.q := by have := (Finset.mem_Icc.mp hr).2; omega
        have hw : BooleanAllQ.W S.q r - 1 = S.q - r := by
          dsimp [BooleanAllQ.W]; omega
        rw [hw]
      rw [hcongr]
      have hsumB : (∑ r ∈ Finset.Icc 2 (S.q - 1),
          ((BooleanAllQ.B S.Pleft.card r : ℤ) : ℝ) * (gLam S r (S.q - r) : ℝ)) =
          ∑ r ∈ Finset.Icc 2 (S.q - 1),
            (gB S.Pleft.card r : ℝ) * (gLam S r (S.q - r) : ℝ) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [B_cast_eq_gB]
      rw [hsumB]
      linarith [hCR]
    rw [hsum1, hsum2]
    push_cast
    ring
  rw [hFval] at hreal
  have hrealZ : ((S.q : ℤ) * (S.alpha S.q : ℤ) -
        ((S.Pleft.card : ℤ) - 1) *
          (∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)) -
        (Nat.choose (S.Pleft.card + S.q - 3) (S.q - 1) : ℤ) : ℤ) ≤ 0 := by
    exact_mod_cast hreal
  linarith

/-- Bridge between `GeneralTruncation.Phi` and `FinalConditional.Phi`. -/
lemma GeneralTruncation_Phi_eq (q n : ℕ) :
    GeneralTruncation.Phi q n = FinalConditional.Phi q n := by
  unfold GeneralTruncation.Phi FinalConditional.Phi
  congr 1
  have hfilter : (Finset.range q).filter (fun r => 4 ≤ r) = Finset.Ico 4 q := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [← Finset.sum_filter, hfilter]

/-- **Lemma `lem:d6bool`** (depth-six Boolean truncation defect). -/
theorem lem_d6bool (S : NS) (hq : S.q = 6) (hn : 7 ≤ S.Pleft.card) :
    (6 : ℤ) * (S.alpha 6 : ℤ) ≤
      ((S.Pleft.card : ℤ) - 1) *
        (∑ i ∈ Finset.range 6, (S.alpha i : ℤ)) +
      (Nat.choose (S.Pleft.card + 3) 5 : ℤ) := by
  have h := semigroup_defect_int S (by omega) (by omega)
  rw [hq] at h
  simpa [hq] using h

/-- **Lemma `lem:d7bool`** (depth-seven Boolean truncation defect). -/
theorem lem_d7bool (S : NS) (hq : S.q = 7) (hn : 8 ≤ S.Pleft.card) :
    (7 : ℤ) * (S.alpha 7 : ℤ) ≤
      ((S.Pleft.card : ℤ) - 1) *
        (∑ i ∈ Finset.range 7, (S.alpha i : ℤ)) +
      (Nat.choose (S.Pleft.card + 4) 6 : ℤ) := by
  have h := semigroup_defect_int S (by omega) (by omega)
  rw [hq] at h
  simpa [hq] using h

/-- **Corollary `cor:d6large`**: depth six, `p_5 = 0`, `n ≥ 7`. -/
theorem cor_d6large (S : NS) (hq : S.q = 6) (hp5 : S.p 5 = 0)
    (hn : 7 ≤ S.Pleft.card) :
    FinalConditional.Phi 6 S.Pleft.card ≤ S.W0 := by
  classical
  have hq4 : 4 ≤ S.q := by omega
  set T := GeneralTruncation.truncNS S hq4 with hTdef
  have hplast : S.p (S.q - 1) = 0 := by simpa [hq] using hp5
  have hrec := (GeneralTruncation.lem_gaprec S (by omega : 5 ≤ S.q) hplast)
  have hWdiff : S.W0 - T.W0 = ((S.Pleft.card : ℤ) - 1) *
      (∑ i ∈ Finset.range S.q, (S.alpha i : ℤ)) -
      (S.q : ℤ) * (S.alpha S.q : ℤ) := hrec.1
  have hgap : GeneralTruncation.gapG S =
      GeneralTruncation.gapG T + GeneralTruncation.truncDefect S := hrec.2.1
  have hTq : T.q = 5 := by rw [GeneralTruncation.truncNS_q S hq4, hq]
  have hTcard : T.Pleft.card = S.Pleft.card := by
    rw [GeneralTruncation.truncNS_Pleft S hq4 hplast]
  have hTbound : FinalConditional.Phi 5 T.Pleft.card ≤ T.W0 :=
    Paper5Depth5.thm_depth5_Phi (S := T) hTq
  have hdef : 0 ≤ GeneralTruncation.truncDefect S := by
    unfold GeneralTruncation.truncDefect
    have hb := lem_d6bool S hq hn
    rw [hq]
    have hchoose : Nat.choose (S.Pleft.card + 6 - 3) (6 - 1) =
        Nat.choose (S.Pleft.card + 3) 5 := by
      congr 1 <;> omega
    rw [hchoose]
    push_cast at hb ⊢
    linarith
  have hTgap : 0 ≤ GeneralTruncation.gapG T := by
    unfold GeneralTruncation.gapG
    rw [hTq, GeneralTruncation_Phi_eq 5 T.Pleft.card]
    linarith
  have hSgap : 0 ≤ GeneralTruncation.gapG S := by
    rw [hgap]; linarith
  unfold GeneralTruncation.gapG at hSgap
  rw [GeneralTruncation_Phi_eq S.q S.Pleft.card] at hSgap
  simpa [hq] using hSgap

end Paper5RealBoolean
