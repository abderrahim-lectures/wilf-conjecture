import NumericalSemigroup.Paper11Core

/-!
# Paper 11: all-row Macaulay bounds and threshold evaluation

This file proves the semigroup-specific input to `thm:fullmac`: the normalized
band table is dominated by the profile binomial table, and every positive
Boolean threshold has value at least the corresponding profile minimum.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Corrected

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper11.FullMac

noncomputable section

/-- The profile prefix, exported in the `FullMac` namespace. -/
abbrev profilePrefix (S : NS) (w : ℕ) : ℕ := Paper11.P_w S w

/-- The profile Macaulay ratio, exported in the `FullMac` namespace. -/
abbrev profileEta (S : NS) (r w : ℕ) : ℚ := Paper11.eta S r w

/-- The least profile width reaching a threshold. -/
abbrev profileWidth (S : NS) (r : ℕ) (θ : ℚ) : ℕ :=
  Paper11.thresholdWidth S r θ

/-- The suffix cap determined by `profileWidth`. -/
abbrev profileCap (S : NS) (r : ℕ) (θ : ℚ) : ℕ := Paper11.cap S r θ

/-- The largest feasible positive-row count. -/
abbrev profileKp (S : NS) (θ : ℚ) : ℕ := Paper11.Kp S θ

/-- The minimum band summand up to `profileKp`. -/
abbrev profileThresholdMin (S : NS) (θ : ℚ) : ℤ := Paper11.thresholdMin S θ

/-- Every profile prefix is bounded by the total number `n=|Pleft|`. -/
lemma P_w_le_card (S : NS) (hq : 2 ≤ S.q) (w : ℕ) :
    Paper11.P_w S w ≤ S.Pleft.card := by
  -- Expand `n` as the full profile sum and enlarge the finite index interval.
  rw [GeneralProfileBands.Pleft_card_eq_sum_p S hq]
  unfold Paper11.P_w
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    rw [Finset.mem_Icc] at hj ⊢
    exact ⟨hj.1, hj.2.trans (min_le_right _ _)⟩
  · intro j _hj _hnot
    exact Nat.zero_le (S.p j)

/-- Profile ratios are nonnegative. -/
lemma eta_nonneg (S : NS) (r w : ℕ) : 0 ≤ Paper11.eta S r w := by
  -- Both binomial coefficients are nonnegative rational numbers.
  unfold Paper11.eta
  positivity

/-- For `n≥2`, every profile ratio is at most one. -/
lemma eta_le_one (S : NS) (hq : 2 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    (r w : ℕ) : Paper11.eta S r w ≤ 1 := by
  -- The common denominator is nonzero because `n≥2`.
  have hpos : (0 : ℚ) <
      (Nat.choose (S.Pleft.card + r - 2) r : ℚ) := by
    exact_mod_cast Nat.choose_pos (show r ≤ S.Pleft.card + r - 2 by omega)
  rw [Paper11.eta, div_le_one hpos]
  -- Compare the two binomial coefficients using `P_w≤n`.
  have hP := P_w_le_card S hq w
  have harg : Paper11.P_w S w + r - 2 ≤ S.Pleft.card + r - 2 := by omega
  exact_mod_cast Nat.choose_le_choose r harg

/-- **Integer Macaulay bound.**  For every positive row degree and width,
`h_r^(w) ≤ C(P_w+r-2,r)`.  This is the unnormalized form of `(eq:eta)`. -/
lemma gBand_le_choose_profilePrefix (S : NS) (hq : 2 ≤ S.q) {w : ℕ}
    (hw : 1 ≤ w) : ∀ r : ℕ, 1 ≤ r →
      gBand S w r ≤ (Paper11.P_w S w + r - 2).choose r := by
  -- Induct on the row degree; degree zero is excluded by the hypothesis.
  intro r
  induction r with
  | zero =>
      intro hr
      omega
  | succ r ih =>
      intro _hr
      -- Degree one is exactly `P_w-1` by `gBand_one_eq`.
      by_cases hr0 : r = 0
      · subst r
        have hP := Paper11.P_w_eq_gBand_one_add_one S hq hw
        have harg : Paper11.P_w S w + 1 - 2 = gBand S w 1 := by omega
        rw [harg, Nat.choose_one_right]
      -- For `r+1 ≥ 2`, combine condensed Macaulay with the induction hypothesis.
      · have hr1 : 1 ≤ r := by omega
        have hP := Paper11.P_w_eq_gBand_one_add_one S hq hw
        have hfactor : gBand S w 1 + (r + 1) - 1 =
            Paper11.P_w S w + r - 1 := by omega
        have hmac := gBandMacaulay S hq (w := w) (r := r + 1)
          (by omega : 1 ≤ r + 1) hw
        rw [hfactor] at hmac
        have hih := ih hr1
        have hmul := Nat.mul_le_mul_left (Paper11.P_w S w + r - 1) hih
        have hchoose := Nat.add_one_mul_choose_eq
          (Paper11.P_w S w + r - 2) r
        have hPpos : 1 ≤ Paper11.P_w S w := by omega
        have harg : Paper11.P_w S w + r - 2 + 1 =
            Paper11.P_w S w + r - 1 := by omega
        have harg2 : Paper11.P_w S w + (r + 1) - 2 =
            Paper11.P_w S w + r - 1 := by omega
        rw [harg] at hchoose
        -- The common positive multiplier `r+1` can now be cancelled.
        apply Nat.le_of_mul_le_mul_right (c := r + 1) _ (by omega)
        calc
          gBand S w (r + 1) * (r + 1) =
              (r + 1) * gBand S w (r + 1) := by rw [Nat.mul_comm]
          _ ≤ (Paper11.P_w S w + r - 1) * gBand S w r := hmac
          _ ≤ (Paper11.P_w S w + r - 1) *
              (Paper11.P_w S w + r - 2).choose r := hmul
          _ = (Paper11.P_w S w + r - 1).choose (r + 1) * (r + 1) := hchoose
          _ = (Paper11.P_w S w + (r + 1) - 2).choose (r + 1) * (r + 1) := by
              rw [harg2]

/-- **Paper 11, `(eq:eta)`**.  The normalized band entry is at most the
profile ratio `η_{r,w}` for every admissible row and width. -/
theorem gLam_le_eta (S : NS) (hq : 2 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    {r w : ℕ} (hr : 1 ≤ r) (hw : 1 ≤ w) :
    gLam S r w ≤ Paper11.eta S r w := by
  -- Both sides have the same positive denominator `B_r`.
  rw [gLam_def (by omega : w ≠ 0)]
  unfold Paper11.eta gB
  apply div_le_div_of_nonneg_right _ (le_of_lt (gB_cast_pos hn))
  -- The integer Macaulay bound is exactly the comparison of numerators.
  exact_mod_cast gBand_le_choose_profilePrefix S hq hw r hr

/-- A one entry in a positive threshold table certifies `θ ≤ η_{r,w}`. -/
lemma theta_le_eta_of_thresh_eq_one (S : NS) (hq : 2 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) {θ : ℚ} {r w : ℕ}
    (hr : 1 ≤ r) (hw : 1 ≤ w)
    (hone : thresh (gLam S) θ r w = 1) : θ ≤ Paper11.eta S r w := by
  -- Unfolding the indicator gives `θ ≤ λ_{r,w}`.
  have hlam : θ ≤ gLam S r w := by
    unfold thresh at hone
    by_contra hnot
    simp [hnot] at hone
  -- Compose with the all-row Macaulay comparison.
  exact hlam.trans (gLam_le_eta S hq hn hr hw)

/-- The feasible count one is always admissible. -/
lemma kpFeasible_one (S : NS) (θ : ℚ) : Paper11.KpFeasible S θ 1 := by
  -- There is no integer row `r` with `2 ≤ r ≤ 1`.
  refine ⟨le_rfl, ?_⟩
  intro r hr2 hr1
  omega

/-- `K_p(θ)` is positive; in particular its defining finite minimum is nonempty. -/
lemma Kp_one_le (S : NS) (θ : ℚ) : 1 ≤ Paper11.Kp S θ := by
  classical
  -- Use maximality of `Nat.findGreatest` at the feasible witness `k=1`.
  unfold Paper11.Kp
  by_cases hq : 1 ≤ S.q
  · exact Nat.le_findGreatest hq (kpFeasible_one S θ)
  · have hq0 : S.q = 0 := by omega
    have hqpos := S.q_pos
    omega

/-- The paper's row count never exceeds the depth `q`. -/
lemma Kp_le_q (S : NS) (θ : ℚ) : Paper11.Kp S θ ≤ S.q := by
  classical
  -- This is the defining upper bound of `Nat.findGreatest`.
  exact Nat.findGreatest_le S.q

/-- Every feasible row count is bounded by `K_p(θ)`. -/
lemma le_Kp_of_feasible (S : NS) (θ : ℚ) {k : ℕ}
    (hkq : k ≤ S.q) (hk : Paper11.KpFeasible S θ k) : k ≤ Paper11.Kp S θ := by
  classical
  -- Again this is maximality of `Nat.findGreatest`.
  exact Nat.le_findGreatest hkq hk

/-- The minimum over `1..K_p` is at least the minimum over `1..q`. -/
lemma Bq_le_thresholdMin (S : NS) (θ : ℚ) :
    Paper11.Bq S.q S.Pleft.card ≤ Paper11.thresholdMin S θ := by
  -- Rewrite both minima as finite `inf'` expressions.
  have hK : 1 ≤ Paper11.Kp S θ := Kp_one_le S θ
  have hq : 1 ≤ S.q := by have := S.q_pos; omega
  change Paper6Corrected.Bq S.q S.Pleft.card ≤ Paper11.thresholdMin S θ
  rw [Paper6Corrected.Bq_eq_inf hq]
  unfold Paper11.thresholdMin
  rw [dif_pos hK]
  -- Prove the lower bound termwise on the smaller initial segment.
  apply Finset.le_inf'
  intro k hk
  rw [Finset.mem_Icc] at hk
  exact Finset.inf'_le (fun k => Paper6Corrected.bTerm S.q S.Pleft.card k)
    (Finset.mem_Icc.mpr ⟨hk.1, hk.2.trans (Kp_le_q S θ)⟩)


/-- **Boolean evaluation with prescribed cutoffs.**  If the positive rows are
`2..k` and their suffix lengths dominate the extreme lengths `k+1-r`, then the
Boolean objective is at least the `k`-th band summand. -/
lemma Fval_ge_bTerm_of_cutoffs (q n : ℕ) (hq : 4 ≤ q) (hn : 2 ≤ n)
    {b : ℕ → ℕ → ℚ} (hb : IsBoolStair q b) {t : ℕ → ℕ}
    (ht : ∀ r, 2 ≤ r → r ≤ q →
      t r ≤ rowW q r ∧ ∀ w, 1 ≤ w → w ≤ rowW q r →
        (b r w = 1 ↔ rowW q r - t r < w))
    {k : ℕ} (hk1 : 1 ≤ k) (hkq : k ≤ q)
    (hk_pos : ∀ r, 2 ≤ r → r ≤ q → (1 ≤ t r ↔ r ≤ k))
    (hk_low : ∀ r, 2 ≤ r → r ≤ k → k + 1 - r ≤ t r) :
    (bTerm q n k : ℚ) ≤ Fval q n b := by
  classical
  -- The maximal entry is one exactly on rows `2..k`.
  have htop_eq : ∀ r, 2 ≤ r → r ≤ q →
      b r (rowW q r) = (if r ≤ k then (1 : ℚ) else 0) := by
    intro r hr2 hrq
    have hW1 : 1 ≤ Paper6Corrected.rowW q r := by
      unfold Paper6Corrected.rowW
      omega
    by_cases hrk : r ≤ k
    · simp only [hrk, ite_true]
      have htr : 1 ≤ t r := (hk_pos r hr2 hrq).mpr hrk
      have htle := (ht r hr2 hrq).1
      exact ((ht r hr2 hrq).2 (rowW q r) hW1 le_rfl).mpr (by omega)
    · simp only [hrk, ite_false]
      have htr0 : t r = 0 := by
        have hnot : ¬ 1 ≤ t r := fun h => hrk ((hk_pos r hr2 hrq).mp h)
        omega
      rcases hb.bool r (rowW q r) hr2 hrq hW1 le_rfl with h0 | h1
      · exact h0
      · have hlt := ((ht r hr2 hrq).2 (rowW q r) hW1 le_rfl).mp h1
        rw [htr0] at hlt
        omega
  -- Every row above `k` contributes zero to the objective.
  have hzero_row : ∀ r, 2 ≤ r → r ≤ q → ¬ r ≤ k →
      EnvelopeBoolean.B n r *
        (-(q : ℚ) * b r (rowW q r) +
          (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), b r w) = 0 := by
    intro r hr2 hrq hrk
    have hW1 : 1 ≤ rowW q r := by
      change 1 ≤ Paper6Corrected.rowW q r
      unfold Paper6Corrected.rowW
      omega
    have htr0 : t r = 0 := by
      have hnot : ¬ 1 ≤ t r := fun h => hrk ((hk_pos r hr2 hrq).mp h)
      omega
    have hrowzero : ∀ w, 1 ≤ w → w ≤ rowW q r → b r w = 0 := by
      intro w hw1 hwW
      rcases hb.bool r w hr2 hrq hw1 hwW with h0 | h1
      · exact h0
      · have hlt := ((ht r hr2 hrq).2 w hw1 hwW).mp h1
        rw [htr0] at hlt
        omega
    have htop0 : b r (rowW q r) = 0 :=
      hrowzero _ hW1 le_rfl
    have hsum0 : (∑ w ∈ Finset.Icc 1 (q - r), b r w) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      rw [Finset.mem_Icc] at hw
      have hwW : w ≤ rowW q r := by
        change w ≤ Paper6Corrected.rowW q r
        unfold Paper6Corrected.rowW
        omega
      exact hrowzero w hw.1 hwW
    rw [htop0, hsum0]
    ring
  -- On each positive row, `bool_row_sum` evaluates the width sum as `t_r-1`.
  have hpos_term : ∀ r ∈ Finset.Icc 2 k,
      EnvelopeBoolean.B n r *
        (-(q : ℚ) * b r (rowW q r) +
          (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), b r w) =
      EnvelopeBoolean.B n r * (-(q : ℚ) + (n : ℚ) * ((t r : ℚ) - 1)) := by
    intro r hr
    rw [Finset.mem_Icc] at hr
    have hrq : r ≤ q := hr.2.trans hkq
    have htr : 1 ≤ t r := (hk_pos r hr.1 hrq).mpr hr.2
    have htop1 : b r (rowW q r) = 1 := by
      rw [htop_eq r hr.1 hrq]
      simp only [hr.2, ite_true]
    have hsum := bool_row_sum hb hr.1 hrq (ht r hr.1 hrq).1
      (ht r hr.1 hrq).2 htr
    rw [htop1, hsum]
    ring
  -- Discard all zero rows above `k` from the defining row sum.
  have hsum_split : (∑ r ∈ Finset.Icc 2 q,
      EnvelopeBoolean.B n r *
        (-(q : ℚ) * b r (rowW q r) +
          (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), b r w)) =
      ∑ r ∈ Finset.Icc 2 k,
        EnvelopeBoolean.B n r *
          (-(q : ℚ) * b r (rowW q r) +
            (n : ℚ) * ∑ w ∈ Finset.Icc 1 (q - r), b r w) := by
    symm
    apply Finset.sum_subset
    · intro r hr
      rw [Finset.mem_Icc] at hr ⊢
      exact ⟨hr.1, hr.2.trans hkq⟩
    · intro r hrq hrnot
      rw [Finset.mem_Icc] at hrq
      have hrk : ¬ r ≤ k := by
        intro hle
        exact hrnot (Finset.mem_Icc.mpr ⟨hrq.1, hle⟩)
      exact hzero_row r hrq.1 hrq.2 hrk
  -- Express `Fval` solely in terms of the suffix lengths.
  have hFval_eq : Fval q n b =
      (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) +
        ∑ r ∈ Finset.Icc 2 k,
          EnvelopeBoolean.B n r * (-(q : ℚ) + (n : ℚ) * ((t r : ℚ) - 1)) := by
    unfold Fval
    rw [hsum_split]
    congr 1
    exact Finset.sum_congr rfl hpos_term
  -- Let `E` be the objective of the extreme suffix lengths `k+1-r`.
  let E : ℚ := (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) +
    ∑ r ∈ Finset.Icc 2 k,
      EnvelopeBoolean.B n r * (-(q : ℚ) + (n : ℚ) * ((k - r : ℕ) : ℚ))
  have hE_le : E ≤ Fval q n b := by
    rw [hFval_eq]
    dsimp [E]
    have hsum_le : (∑ r ∈ Finset.Icc 2 k,
          EnvelopeBoolean.B n r * (-(q : ℚ) + (n : ℚ) * ((k - r : ℕ) : ℚ))) ≤
        ∑ r ∈ Finset.Icc 2 k,
          EnvelopeBoolean.B n r * (-(q : ℚ) + (n : ℚ) * ((t r : ℚ) - 1)) := by
      apply Finset.sum_le_sum
      intro r hr
      rw [Finset.mem_Icc] at hr
      have hlow := hk_low r hr.1 hr.2
      have htr1 : 1 ≤ t r := by omega
      have hnat : k - r ≤ t r - 1 := by omega
      have hcast : ((k - r : ℕ) : ℚ) ≤ (t r : ℚ) - 1 := by
        exact_mod_cast hnat
      have hBpos := EnvelopeBoolean.B_pos (n := n) (r := r) hn
      have hn0 : (0 : ℚ) ≤ (n : ℚ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hcast hn0
      apply mul_le_mul_of_nonneg_left _ (le_of_lt hBpos)
      linarith
    linarith
  -- The hockey-stick identity identifies `E` with `bTerm q n k`.
  have hE_eq_bt : E = (bTerm q n k : ℚ) := by
    have hexp := boolean_explicit q n k hn hk1 hkq
    have hbt : (bTerm q n k : ℚ) =
        ((q - k : ℕ) : ℚ) * ((n : ℚ) ^ 2 - Paper6Corrected.U n k) := by
      change ((Paper6Corrected.bTerm q n k : ℤ) : ℚ) = _
      unfold Paper6Corrected.bTerm Paper6Corrected.U
      push_cast
      ring
    rw [hbt, ← hexp]
    dsimp [E]
    apply congrArg (fun z => (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) + z)
    apply Finset.sum_congr rfl
    intro r _hr
    ring
  -- Rewrite the lower expression as the desired band summand.
  rwa [hE_eq_bt] at hE_le

/-- On an interval containing no profile ratio in its interior, the set of
widths reaching a threshold is unchanged between `θ` and the right endpoint. -/
lemma threshold_reaching_iff_of_no_eta_between (S : NS) {a θ b : ℚ}
    (haθ : a < θ) (hθb : θ ≤ b)
    (hnone : ∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      1 ≤ w → w ≤ Paper11.rowW S.q r →
        ¬ (a < Paper11.eta S r w ∧ Paper11.eta S r w < b))
    {r w : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ S.q)
    (hw1 : 1 ≤ w) (hwW : w ≤ Paper11.rowW S.q r) :
    (θ ≤ Paper11.eta S r w ↔ b ≤ Paper11.eta S r w) := by
  -- The reverse implication is immediate from `θ ≤ b`.
  constructor
  · intro hθ
    -- If `η < b`, then `a < η < b`, contrary to the gap hypothesis.
    by_contra hb
    have hblt : Paper11.eta S r w < b := lt_of_not_ge hb
    have halt : a < Paper11.eta S r w := lt_of_lt_of_le haθ hθ
    exact hnone r w hr2 hrq hw1 hwW ⟨halt, hblt⟩
  · intro hb
    exact hθb.trans hb

/-- The least reaching width is constant on a profile-ratio gap `(a,b]`. -/
lemma thresholdWidth_eq_of_no_eta_between (S : NS) {a θ b : ℚ}
    (haθ : a < θ) (hθb : θ ≤ b)
    (hnone : ∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      1 ≤ w → w ≤ Paper11.rowW S.q r →
        ¬ (a < Paper11.eta S r w ∧ Paper11.eta S r w < b))
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ S.q) :
    Paper11.thresholdWidth S r θ = Paper11.thresholdWidth S r b := by
  classical
  -- The two existential predicates are equivalent by the gap hypothesis.
  have hpred : (∃ w : ℕ, w ∈ Finset.Icc 1 (Paper11.rowW S.q r) ∧
        θ ≤ Paper11.eta S r w) ↔
      (∃ w : ℕ, w ∈ Finset.Icc 1 (Paper11.rowW S.q r) ∧
        b ≤ Paper11.eta S r w) := by
    constructor <;> rintro ⟨w, hw, hreach⟩ <;> refine ⟨w, hw, ?_⟩
    · exact (threshold_reaching_iff_of_no_eta_between S haθ hθb hnone
        hr2 hrq (Finset.mem_Icc.mp hw).1 (Finset.mem_Icc.mp hw).2).mp hreach
    · exact (threshold_reaching_iff_of_no_eta_between S haθ hθb hnone
        hr2 hrq (Finset.mem_Icc.mp hw).1 (Finset.mem_Icc.mp hw).2).mpr hreach
  -- Compare the two minima in both directions; empty cases have equal sentinels.
  apply Nat.le_antisymm
  · by_cases h : ∃ w : ℕ, w ∈ Finset.Icc 1 (Paper11.rowW S.q r) ∧
        θ ≤ Paper11.eta S r w
    · have hb := hpred.mp h
      apply Paper11.thresholdWidth_le S r θ h
      have hs := Paper11.thresholdWidth_spec S r b hb
      exact ⟨hs.1, (threshold_reaching_iff_of_no_eta_between S haθ hθb hnone
        hr2 hrq (Finset.mem_Icc.mp hs.1).1 (Finset.mem_Icc.mp hs.1).2).mpr hs.2⟩
    · have hb : ¬ ∃ w : ℕ, w ∈ Finset.Icc 1 (Paper11.rowW S.q r) ∧
          b ≤ Paper11.eta S r w := fun hb => h (hpred.mpr hb)
      rw [Paper11.thresholdWidth_eq_default S r θ h,
        Paper11.thresholdWidth_eq_default S r b hb]
  · by_cases h : ∃ w : ℕ, w ∈ Finset.Icc 1 (Paper11.rowW S.q r) ∧
        b ≤ Paper11.eta S r w
    · have hθ := hpred.mpr h
      apply Paper11.thresholdWidth_le S r b h
      have hs := Paper11.thresholdWidth_spec S r θ hθ
      exact ⟨hs.1, (threshold_reaching_iff_of_no_eta_between S haθ hθb hnone
        hr2 hrq (Finset.mem_Icc.mp hs.1).1 (Finset.mem_Icc.mp hs.1).2).mp hs.2⟩
    · have hθ : ¬ ∃ w : ℕ, w ∈ Finset.Icc 1 (Paper11.rowW S.q r) ∧
          θ ≤ Paper11.eta S r w := fun hθ => h (hpred.mp hθ)
      rw [Paper11.thresholdWidth_eq_default S r θ hθ,
        Paper11.thresholdWidth_eq_default S r b h]

/-- Caps are constant on a profile-ratio gap `(a,b]`. -/
lemma cap_eq_of_no_eta_between (S : NS) {a θ b : ℚ}
    (haθ : a < θ) (hθb : θ ≤ b)
    (hnone : ∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      1 ≤ w → w ≤ Paper11.rowW S.q r →
        ¬ (a < Paper11.eta S r w ∧ Paper11.eta S r w < b))
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ S.q) :
    Paper11.cap S r θ = Paper11.cap S r b := by
  -- Only the least reaching width occurs in the cap formula.
  unfold Paper11.cap
  rw [thresholdWidth_eq_of_no_eta_between S haθ hθb hnone hr2 hrq]

/-- Feasibility, and hence `K_p`, is constant on a profile-ratio gap `(a,b]`. -/
lemma KpFeasible_iff_of_no_eta_between (S : NS) {a θ b : ℚ}
    (haθ : a < θ) (hθb : θ ≤ b)
    (hnone : ∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      1 ≤ w → w ≤ Paper11.rowW S.q r →
        ¬ (a < Paper11.eta S r w ∧ Paper11.eta S r w < b))
    (k : ℕ) (hkq : k ≤ S.q) :
    Paper11.KpFeasible S θ k ↔ Paper11.KpFeasible S b k := by
  -- Rewrite every row cap in the feasibility conjunction.
  unfold Paper11.KpFeasible
  constructor <;> rintro ⟨hk1, hk⟩ <;> refine ⟨hk1, ?_⟩
  · intro r hr2 hrk
    rw [← cap_eq_of_no_eta_between S haθ hθb hnone hr2 (hrk.trans hkq)]
    exact hk r hr2 hrk
  · intro r hr2 hrk
    rw [cap_eq_of_no_eta_between S haθ hθb hnone hr2 (hrk.trans hkq)]
    exact hk r hr2 hrk

/-- The greatest feasible row count is itself feasible. -/
lemma Kp_feasible (S : NS) (θ : ℚ) :
    Paper11.KpFeasible S θ (Paper11.Kp S θ) := by
  classical
  -- `k=1` is a feasible witness below `q`, so `findGreatest_spec` applies.
  have hq : 1 ≤ S.q := by have := S.q_pos; omega
  exact Nat.findGreatest_spec hq (kpFeasible_one S θ)

/-- `K_p(θ)=K_p(b)` throughout a profile-ratio gap `(a,b]`. -/
lemma Kp_eq_of_no_eta_between (S : NS) {a θ b : ℚ}
    (haθ : a < θ) (hθb : θ ≤ b)
    (hnone : ∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      1 ≤ w → w ≤ Paper11.rowW S.q r →
        ¬ (a < Paper11.eta S r w ∧ Paper11.eta S r w < b)) :
    Paper11.Kp S θ = Paper11.Kp S b := by
  classical
  -- Prove equality by mutual maximality of the two greatest feasible counts.
  apply Nat.le_antisymm
  · apply le_Kp_of_feasible S b (Kp_le_q S θ)
    exact (KpFeasible_iff_of_no_eta_between S haθ hθb hnone
      (Paper11.Kp S θ) (Kp_le_q S θ)).mp (Kp_feasible S θ)
  · apply le_Kp_of_feasible S θ (Kp_le_q S b)
    exact (KpFeasible_iff_of_no_eta_between S haθ hθb hnone
      (Paper11.Kp S b) (Kp_le_q S b)).mpr (Kp_feasible S b)

/-- The profile minimum is constant on a profile-ratio gap `(a,b]`. -/
theorem thresholdMin_eq_of_no_eta_between (S : NS) {a θ b : ℚ}
    (haθ : a < θ) (hθb : θ ≤ b)
    (hnone : ∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      1 ≤ w → w ≤ Paper11.rowW S.q r →
        ¬ (a < Paper11.eta S r w ∧ Paper11.eta S r w < b)) :
    Paper11.thresholdMin S θ = Paper11.thresholdMin S b := by
  -- The only threshold dependence is through `K_p`.
  unfold Paper11.thresholdMin
  have hK := Kp_eq_of_no_eta_between S haθ hθb hnone
  simp only [hK]

/-- On an interval containing no profile ratio in its interior, the set of
widths reaching a threshold is unchanged between `θ` and the right endpoint. -/
lemma threshold_reaching_iff_of_no_eta_from (S : NS) {a θ b : ℚ}
    (haθ : a ≤ θ) (hθb : θ ≤ b)
    (hnone : ∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      1 ≤ w → w ≤ Paper11.rowW S.q r →
        ¬ (a ≤ Paper11.eta S r w ∧ Paper11.eta S r w < b))
    {r w : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ S.q)
    (hw1 : 1 ≤ w) (hwW : w ≤ Paper11.rowW S.q r) :
    (θ ≤ Paper11.eta S r w ↔ b ≤ Paper11.eta S r w) := by
  -- The reverse implication is immediate from `θ ≤ b`.
  constructor
  · intro hθ
    -- If `η < b`, then `a ≤ η < b`, contrary to the gap hypothesis.
    by_contra hb
    have hblt : Paper11.eta S r w < b := lt_of_not_ge hb
    have halt : a ≤ Paper11.eta S r w := le_trans haθ hθ
    exact hnone r w hr2 hrq hw1 hwW ⟨halt, hblt⟩
  · intro hb
    exact hθb.trans hb

/-- The least reaching width is constant on a profile-ratio gap `[a,b)`-type gaps. -/
lemma thresholdWidth_eq_of_no_eta_from (S : NS) {a θ b : ℚ}
    (haθ : a ≤ θ) (hθb : θ ≤ b)
    (hnone : ∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      1 ≤ w → w ≤ Paper11.rowW S.q r →
        ¬ (a ≤ Paper11.eta S r w ∧ Paper11.eta S r w < b))
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ S.q) :
    Paper11.thresholdWidth S r θ = Paper11.thresholdWidth S r b := by
  classical
  -- The two existential predicates are equivalent by the gap hypothesis.
  have hpred : (∃ w : ℕ, w ∈ Finset.Icc 1 (Paper11.rowW S.q r) ∧
        θ ≤ Paper11.eta S r w) ↔
      (∃ w : ℕ, w ∈ Finset.Icc 1 (Paper11.rowW S.q r) ∧
        b ≤ Paper11.eta S r w) := by
    constructor <;> rintro ⟨w, hw, hreach⟩ <;> refine ⟨w, hw, ?_⟩
    · exact (threshold_reaching_iff_of_no_eta_from S haθ hθb hnone
        hr2 hrq (Finset.mem_Icc.mp hw).1 (Finset.mem_Icc.mp hw).2).mp hreach
    · exact (threshold_reaching_iff_of_no_eta_from S haθ hθb hnone
        hr2 hrq (Finset.mem_Icc.mp hw).1 (Finset.mem_Icc.mp hw).2).mpr hreach
  -- Compare the two minima in both directions; empty cases have equal sentinels.
  apply Nat.le_antisymm
  · by_cases h : ∃ w : ℕ, w ∈ Finset.Icc 1 (Paper11.rowW S.q r) ∧
        θ ≤ Paper11.eta S r w
    · have hb := hpred.mp h
      apply Paper11.thresholdWidth_le S r θ h
      have hs := Paper11.thresholdWidth_spec S r b hb
      exact ⟨hs.1, (threshold_reaching_iff_of_no_eta_from S haθ hθb hnone
        hr2 hrq (Finset.mem_Icc.mp hs.1).1 (Finset.mem_Icc.mp hs.1).2).mpr hs.2⟩
    · have hb : ¬ ∃ w : ℕ, w ∈ Finset.Icc 1 (Paper11.rowW S.q r) ∧
          b ≤ Paper11.eta S r w := fun hb => h (hpred.mpr hb)
      rw [Paper11.thresholdWidth_eq_default S r θ h,
        Paper11.thresholdWidth_eq_default S r b hb]
  · by_cases h : ∃ w : ℕ, w ∈ Finset.Icc 1 (Paper11.rowW S.q r) ∧
        b ≤ Paper11.eta S r w
    · have hθ := hpred.mpr h
      apply Paper11.thresholdWidth_le S r b h
      have hs := Paper11.thresholdWidth_spec S r θ hθ
      exact ⟨hs.1, (threshold_reaching_iff_of_no_eta_from S haθ hθb hnone
        hr2 hrq (Finset.mem_Icc.mp hs.1).1 (Finset.mem_Icc.mp hs.1).2).mp hs.2⟩
    · have hθ : ¬ ∃ w : ℕ, w ∈ Finset.Icc 1 (Paper11.rowW S.q r) ∧
          θ ≤ Paper11.eta S r w := fun hθ => h (hpred.mp hθ)
      rw [Paper11.thresholdWidth_eq_default S r θ hθ,
        Paper11.thresholdWidth_eq_default S r b h]

/-- Caps are constant on a profile-ratio gap `[a,b)`-type gaps. -/
lemma cap_eq_of_no_eta_from (S : NS) {a θ b : ℚ}
    (haθ : a ≤ θ) (hθb : θ ≤ b)
    (hnone : ∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      1 ≤ w → w ≤ Paper11.rowW S.q r →
        ¬ (a ≤ Paper11.eta S r w ∧ Paper11.eta S r w < b))
    {r : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ S.q) :
    Paper11.cap S r θ = Paper11.cap S r b := by
  -- Only the least reaching width occurs in the cap formula.
  unfold Paper11.cap
  rw [thresholdWidth_eq_of_no_eta_from S haθ hθb hnone hr2 hrq]

/-- Feasibility, and hence `K_p`, is constant on a profile-ratio gap `[a,b)`-type gaps. -/
lemma KpFeasible_iff_of_no_eta_from (S : NS) {a θ b : ℚ}
    (haθ : a ≤ θ) (hθb : θ ≤ b)
    (hnone : ∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      1 ≤ w → w ≤ Paper11.rowW S.q r →
        ¬ (a ≤ Paper11.eta S r w ∧ Paper11.eta S r w < b))
    (k : ℕ) (hkq : k ≤ S.q) :
    Paper11.KpFeasible S θ k ↔ Paper11.KpFeasible S b k := by
  -- Rewrite every row cap in the feasibility conjunction.
  unfold Paper11.KpFeasible
  constructor <;> rintro ⟨hk1, hk⟩ <;> refine ⟨hk1, ?_⟩
  · intro r hr2 hrk
    rw [← cap_eq_of_no_eta_from S haθ hθb hnone hr2 (hrk.trans hkq)]
    exact hk r hr2 hrk
  · intro r hr2 hrk
    rw [cap_eq_of_no_eta_from S haθ hθb hnone hr2 (hrk.trans hkq)]
    exact hk r hr2 hrk

/-- `K_p(θ)=K_p(b)` throughout a profile-ratio gap `[a,b)`-type gaps. -/
lemma Kp_eq_of_no_eta_from (S : NS) {a θ b : ℚ}
    (haθ : a ≤ θ) (hθb : θ ≤ b)
    (hnone : ∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      1 ≤ w → w ≤ Paper11.rowW S.q r →
        ¬ (a ≤ Paper11.eta S r w ∧ Paper11.eta S r w < b)) :
    Paper11.Kp S θ = Paper11.Kp S b := by
  classical
  -- Prove equality by mutual maximality of the two greatest feasible counts.
  apply Nat.le_antisymm
  · apply le_Kp_of_feasible S b (Kp_le_q S θ)
    exact (KpFeasible_iff_of_no_eta_from S haθ hθb hnone
      (Paper11.Kp S θ) (Kp_le_q S θ)).mp (Kp_feasible S θ)
  · apply le_Kp_of_feasible S θ (Kp_le_q S b)
    exact (KpFeasible_iff_of_no_eta_from S haθ hθb hnone
      (Paper11.Kp S b) (Kp_le_q S b)).mpr (Kp_feasible S b)

/-- The profile minimum is constant on a profile-ratio gap `[a,b)`-type gaps. -/
theorem thresholdMin_eq_of_no_eta_from (S : NS) {a θ b : ℚ}
    (haθ : a ≤ θ) (hθb : θ ≤ b)
    (hnone : ∀ r w : ℕ, 2 ≤ r → r ≤ S.q →
      1 ≤ w → w ≤ Paper11.rowW S.q r →
        ¬ (a ≤ Paper11.eta S r w ∧ Paper11.eta S r w < b)) :
    Paper11.thresholdMin S θ = Paper11.thresholdMin S b := by
  -- The only threshold dependence is through `K_p`.
  unfold Paper11.thresholdMin
  have hK := Kp_eq_of_no_eta_from S haθ hθb hnone
  simp only [hK]

/-- A positive suffix in threshold row `r` has length at most `cap_r(θ)`. -/
lemma cutoff_le_cap (S : NS) (hq : 4 ≤ S.q) (hn : 2 ≤ S.Pleft.card)
    {θ : ℚ} {r t : ℕ} (hr2 : 2 ≤ r) (hrq : r ≤ S.q)
    (htle : t ≤ Paper11.rowW S.q r)
    (hspec : ∀ w, 1 ≤ w → w ≤ Paper11.rowW S.q r →
      (thresh (gLam S) θ r w = 1 ↔ Paper11.rowW S.q r - t < w)) :
    t ≤ Paper11.cap S r θ := by
  classical
  -- The zero suffix needs no threshold argument.
  by_cases ht0 : t = 0
  · simp [ht0]
  -- Otherwise its first one is at `w = W_r-t+1`.
  have ht1 : 1 ≤ t := by omega
  let w := Paper11.rowW S.q r - t + 1
  have hW1 : 1 ≤ Paper11.rowW S.q r := by unfold Paper11.rowW Paper6Corrected.rowW; omega
  have hw1 : 1 ≤ w := by dsimp [w]; omega
  have hwW : w ≤ Paper11.rowW S.q r := by dsimp [w]; omega
  have hone : thresh (gLam S) θ r w = 1 :=
    (hspec w hw1 hwW).mpr (by dsimp [w]; omega)
  have heta : θ ≤ Paper11.eta S r w :=
    theta_le_eta_of_thresh_eq_one S (by omega) hn (by omega) hw1 hone
  have hex : ∃ u : ℕ, u ∈ Finset.Icc 1 (Paper11.rowW S.q r) ∧
      θ ≤ Paper11.eta S r u := ⟨w, Finset.mem_Icc.mpr ⟨hw1, hwW⟩, heta⟩
  -- Minimality of `thresholdWidth` and `w = q+2-r-t` give the cap bound.
  have hmin := Paper11.thresholdWidth_le S r θ hex
    (show w ∈ Finset.Icc 1 (Paper11.rowW S.q r) ∧ θ ≤ Paper11.eta S r w from
      ⟨Finset.mem_Icc.mpr ⟨hw1, hwW⟩, heta⟩)
  unfold Paper11.cap
  dsimp [w] at hmin
  unfold Paper11.rowW Paper6Corrected.rowW at htle hmin
  omega


/-- **Per-threshold bound for `thm:fullmac`.**  Every positive Boolean
threshold of `gLam S` has objective at least `thresholdMin S θ`. -/
theorem Fval_thresh_ge_thresholdMin (S : NS) (hq : 4 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) {θ : ℚ} (hθ : 0 < θ) :
    (Paper11.thresholdMin S θ : ℚ) ≤
      Fval S.q S.Pleft.card (thresh (gLam S) θ) := by
  classical
  -- The positive threshold is a Boolean staircase table.
  have hlam : IsStairTable S.q (gLam S) := Paper8.isStairTable_gLam S hq hn
  have hb : IsBoolStair S.q (thresh (gLam S) θ) :=
    thresh_isBoolStair hlam hθ
  obtain ⟨t, ht⟩ := exists_bool_cutoffs hb
  -- Vertical monotonicity makes the positive rows an initial segment `2..k`.
  have hstep : ∀ r, 3 ≤ r → r ≤ S.q → 1 ≤ t r → t r + 1 ≤ t (r - 1) := by
    intro r hr3 hrq htr
    exact bool_cutoff_step hb ht hr3 hrq htr
  obtain ⟨k, hk1, hkq, hk_pos, hk_low⟩ :=
    cutoff_class S.q (by omega : 2 ≤ S.q) t hstep
  -- Every positive-row lower length is also bounded by its profile cap.
  have hkcap : ∀ r, 2 ≤ r → r ≤ k → k - r + 1 ≤ Paper11.cap S r θ := by
    intro r hr2 hrk
    have hrq : r ≤ S.q := hrk.trans hkq
    have htr : 1 ≤ t r := (hk_pos r hr2 hrq).mpr hrk
    have hcap := cutoff_le_cap S hq hn hr2 hrq (ht r hr2 hrq).1
      (ht r hr2 hrq).2
    have hlow := hk_low r hr2 hrk
    omega
  -- Consequently the threshold's row count is feasible for `K_p`.
  have hkfeas : Paper11.KpFeasible S θ k := ⟨hk1, hkcap⟩
  have hkK : k ≤ Paper11.Kp S θ := le_Kp_of_feasible S θ hkq hkfeas
  -- The finite minimum up to `K_p` is below the particular `k`-th summand.
  have hminZ : Paper11.thresholdMin S θ ≤ Paper11.bTerm S.q S.Pleft.card k := by
    unfold Paper11.thresholdMin
    rw [dif_pos (Kp_one_le S θ)]
    exact Finset.inf'_le (fun j => Paper11.bTerm S.q S.Pleft.card j)
      (Finset.mem_Icc.mpr ⟨hk1, hkK⟩)
  have hminQ : (Paper11.thresholdMin S θ : ℚ) ≤
      (Paper11.bTerm S.q S.Pleft.card k : ℚ) := by exact_mod_cast hminZ
  -- Apply the exact Boolean evaluation at the selected initial segment.
  have hF := Fval_ge_bTerm_of_cutoffs S.q S.Pleft.card hq hn hb ht
    hk1 hkq hk_pos hk_low
  exact hminQ.trans hF

/-- Version of `Fval_thresh_ge_thresholdMin` with the paper's domain
`0 < θ ≤ 1` made explicit. -/
theorem Fval_thresh_ge_thresholdMem (S : NS) (hq : 4 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) {θ : ℚ} (hθ0 : 0 < θ) (_hθ1 : θ ≤ 1) :
    (Paper11.thresholdMin S θ : ℚ) ≤
      Fval S.q S.Pleft.card (thresh (gLam S) θ) :=
  Fval_thresh_ge_thresholdMin S hq hn hθ0

/-- Final cast assembly, with the finite layer-cake lower bound as its only
analytic input.  This is exactly the first inequality of `thm:fullmac` once
`I` is instantiated by `I_full(S)`. -/
theorem W0_sub_rho_ge_of_Fval_lower (S : NS) (hq : 4 ≤ S.q)
    (hn : 2 ≤ S.Pleft.card) {I : ℚ}
    (hI : I ≤ Fval S.q S.Pleft.card (gLam S)) :
    ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ) ≥
      I - (S.Pleft.card : ℚ) * (Lp S : ℚ) := by
  -- The general-profile band expansion identifies `Fval` over `ℚ`.
  have hcast := Paper8.cast_bandexp_eq_Fval S hq hn
  have hcast' : ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ) +
      (S.Pleft.card : ℚ) * (Lp S : ℚ) = Fval S.q S.Pleft.card (gLam S) := by
    rw [← hcast]
    push_cast
    ring
  -- Subtract the same `n L_p` term from both sides.
  linarith

/-- Rational lower bound for any weighted average of profile threshold minima.
The weights are nonnegative and sum to one; this is the second inequality of
`thm:fullmac` after applying `Bq_le_thresholdMin` pointwise. -/
lemma Bq_cast_le_weighted_average {ι : Type*} (s : Finset ι)
    (weight : ι → ℚ) (value : ι → ℤ)
    (hnonneg : ∀ i ∈ s, 0 ≤ weight i) (hsum : ∑ i ∈ s, weight i = 1)
    {B : ℤ} (hB : ∀ i ∈ s, B ≤ value i) :
    (B : ℚ) ≤ ∑ i ∈ s, weight i * (value i : ℚ) := by
  -- Compare each weighted term with the common lower bound `B`.
  have hterm : ∀ i ∈ s, weight i * (B : ℚ) ≤ weight i * (value i : ℚ) := by
    intro i hi
    apply mul_le_mul_of_nonneg_left _ (hnonneg i hi)
    exact_mod_cast hB i hi
  have hsum_le := Finset.sum_le_sum hterm
  -- Factor the constant `B` out of the left sum and use total weight one.
  rw [← Finset.sum_mul, hsum, one_mul] at hsum_le
  exact hsum_le

end
end NumericalSemigroup.Paper11.FullMac

#print axioms NumericalSemigroup.Paper11.FullMac.P_w_le_card
#print axioms NumericalSemigroup.Paper11.FullMac.eta_nonneg
#print axioms NumericalSemigroup.Paper11.FullMac.eta_le_one
#print axioms NumericalSemigroup.Paper11.FullMac.gBand_le_choose_profilePrefix
#print axioms NumericalSemigroup.Paper11.FullMac.gLam_le_eta
#print axioms NumericalSemigroup.Paper11.FullMac.theta_le_eta_of_thresh_eq_one
#print axioms NumericalSemigroup.Paper11.FullMac.Fval_ge_bTerm_of_cutoffs
#print axioms NumericalSemigroup.Paper11.FullMac.threshold_reaching_iff_of_no_eta_between
#print axioms NumericalSemigroup.Paper11.FullMac.thresholdWidth_eq_of_no_eta_between
#print axioms NumericalSemigroup.Paper11.FullMac.cap_eq_of_no_eta_between
#print axioms NumericalSemigroup.Paper11.FullMac.KpFeasible_iff_of_no_eta_between
#print axioms NumericalSemigroup.Paper11.FullMac.Kp_feasible
#print axioms NumericalSemigroup.Paper11.FullMac.Kp_eq_of_no_eta_between
#print axioms NumericalSemigroup.Paper11.FullMac.thresholdMin_eq_of_no_eta_between
#print axioms NumericalSemigroup.Paper11.FullMac.threshold_reaching_iff_of_no_eta_from
#print axioms NumericalSemigroup.Paper11.FullMac.thresholdWidth_eq_of_no_eta_from
#print axioms NumericalSemigroup.Paper11.FullMac.cap_eq_of_no_eta_from
#print axioms NumericalSemigroup.Paper11.FullMac.KpFeasible_iff_of_no_eta_from
#print axioms NumericalSemigroup.Paper11.FullMac.Kp_eq_of_no_eta_from
#print axioms NumericalSemigroup.Paper11.FullMac.thresholdMin_eq_of_no_eta_from
#print axioms NumericalSemigroup.Paper11.FullMac.cutoff_le_cap
#print axioms NumericalSemigroup.Paper11.FullMac.Fval_thresh_ge_thresholdMin
#print axioms NumericalSemigroup.Paper11.FullMac.Fval_thresh_ge_thresholdMem
#print axioms NumericalSemigroup.Paper11.FullMac.kpFeasible_one
#print axioms NumericalSemigroup.Paper11.FullMac.Kp_one_le
#print axioms NumericalSemigroup.Paper11.FullMac.Kp_le_q
#print axioms NumericalSemigroup.Paper11.FullMac.le_Kp_of_feasible
#print axioms NumericalSemigroup.Paper11.FullMac.Bq_le_thresholdMin
#print axioms NumericalSemigroup.Paper11.FullMac.W0_sub_rho_ge_of_Fval_lower
#print axioms NumericalSemigroup.Paper11.FullMac.Bq_cast_le_weighted_average
