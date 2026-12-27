import NumericalSemigroup.Paper11Arithmetic
import NumericalSemigroup.Paper11BandMin

/-!
# Paper 11: strict concentrated band minimum and its equality case

This module uses the `bandF`/`Lq` API proved in `m4_Paper11BandMin` and the
integer gap arithmetic from `m3_Paper11Arithmetic`.
-/

open scoped BigOperators
open Finset
open NumericalSemigroup
open NumericalSemigroup.GeneralProfileBands
open NumericalSemigroup.Paper6Corrected

set_option maxHeartbeats 1000000

namespace NumericalSemigroup.Paper11

noncomputable section

/-- The baseline suffix length `k+1-r` before imposing the row window. -/
def baseLen (q k r : ℕ) : ℕ := k + 1 - r

/-- Every window-minimal suffix is at least the baseline suffix. -/
lemma baseLen_le_minLen (q k r : ℕ) : baseLen q k r ≤ minLen q k r := by
  -- The baseline is the second argument of the inner maximum.
  unfold baseLen minLen
  exact le_trans (le_max_left _ _) (le_max_right _ _)

/-- The objective at the baseline suffixes is exactly `bTerm`. -/
lemma cutoffObjective_baseLen (q n k : ℕ) (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (hkq : k ≤ q) :
    cutoffObjective q n k (baseLen q k) = (bTerm q n k : ℚ) := by
  -- Expand each baseline summand into unweighted and `r`-weighted sums.
  have hexpand :
      (∑ r ∈ Finset.Icc 2 k, EnvelopeBoolean.B n r *
        ((n : ℚ) * ((baseLen q k r : ℚ) - 1) - (q : ℚ))) =
      ((n : ℚ) * (k : ℚ) - (q : ℚ)) *
          (∑ r ∈ Finset.Icc 2 k, EnvelopeBoolean.B n r) -
        (n : ℚ) * (∑ r ∈ Finset.Icc 2 k, (r : ℚ) * EnvelopeBoolean.B n r) := by
    calc
      (∑ r ∈ Finset.Icc 2 k, EnvelopeBoolean.B n r *
          ((n : ℚ) * ((baseLen q k r : ℚ) - 1) - (q : ℚ))) =
          ∑ r ∈ Finset.Icc 2 k,
            (((n : ℚ) * (k : ℚ) - (q : ℚ)) * EnvelopeBoolean.B n r -
              (n : ℚ) * ((r : ℚ) * EnvelopeBoolean.B n r)) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_Icc] at hr
        have hcast : ((baseLen q k r : ℕ) : ℚ) =
            (k : ℚ) + 1 - (r : ℚ) := by
          unfold baseLen
          rw [Nat.cast_sub (by omega : r ≤ k + 1)]
          push_cast
          ring
        rw [hcast]
        ring
      _ = ((n : ℚ) * (k : ℚ) - (q : ℚ)) *
            (∑ r ∈ Finset.Icc 2 k, EnvelopeBoolean.B n r) -
          (n : ℚ) * (∑ r ∈ Finset.Icc 2 k, (r : ℚ) * EnvelopeBoolean.B n r) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  -- Insert the two hockey-stick evaluations proved with the band minimum.
  have hsumB := sum_B_Icc_two_ge_one n k hn hk1
  have hsumrB := sum_rB_Icc_two_ge_one n k hn hk1
  unfold cutoffObjective
  rw [hexpand, hsumB, hsumrB]
  -- The resulting rational expression simplifies to `(q-k)(n²-U_k)`.
  unfold bTerm U
  have hqk : ((q - k : ℕ) : ℚ) = (q : ℚ) - (k : ℚ) := by
    rw [Nat.cast_sub hkq]
  push_cast
  rw [hqk]
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hn0]
  ring

/-- Decompose the minimal-window objective into baseline and nonnegative slack. -/
lemma cutoffObjective_minLen_decomp (q n k : ℕ) :
    cutoffObjective q n k (minLen q k) =
      cutoffObjective q n k (baseLen q k) + (n : ℚ) *
        ∑ r ∈ Finset.Icc 2 k, EnvelopeBoolean.B n r *
          ((minLen q k r : ℚ) - (baseLen q k r : ℚ)) := by
  -- Prove the sum identity pointwise, then distribute multiplication over it.
  have hsum :
      (∑ r ∈ Finset.Icc 2 k, EnvelopeBoolean.B n r *
        ((n : ℚ) * ((minLen q k r : ℚ) - 1) - (q : ℚ))) =
      (∑ r ∈ Finset.Icc 2 k, EnvelopeBoolean.B n r *
        ((n : ℚ) * ((baseLen q k r : ℚ) - 1) - (q : ℚ))) +
      (n : ℚ) * ∑ r ∈ Finset.Icc 2 k, EnvelopeBoolean.B n r *
        ((minLen q k r : ℚ) - (baseLen q k r : ℚ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _hr
    ring
  unfold cutoffObjective
  rw [hsum]
  ring

/-- The `r=2` window slack is exactly `q-k-1` in the middle range. -/
lemma minLen_two_sub_baseLen {q k : ℕ} (hq : 7 ≤ q) (hk2 : 2 ≤ k)
    (hkq : k ≤ q - 2) :
    (minLen q k 2 : ℚ) - (baseLen q k 2 : ℚ) = ((q - k - 1 : ℕ) : ℚ) := by
  -- Both maxima at `r=2` are attained by `q-2`.
  have hmin : minLen q k 2 = q - 2 := by
    unfold minLen
    have hw : q + 2 - 2 * 2 = q - 2 := by omega
    have ht : k + 1 - 2 = k - 1 := by omega
    rw [hw, ht, max_eq_right (by omega : k - 1 ≤ q - 2)]
    exact max_eq_right (by omega)
  have hbase : baseLen q k 2 = k - 1 := by
    unfold baseLen
    omega
  rw [hmin, hbase]
  have hd : q - 2 - (k - 1) = q - k - 1 := by omega
  have hcast : ((q - 2 - (k - 1) : ℕ) : ℚ) =
      ((q - 2 : ℕ) : ℚ) - ((k - 1 : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : k - 1 ≤ q - 2)]
  rw [← hcast, hd]

/-- In the middle range, `F_k` exceeds `bTerm` by at least `n*B₂*(q-k-1)`. -/
lemma bandF_middle_margin (q n k : ℕ) (hq : 7 ≤ q) (hn : 2 ≤ n)
    (hk2 : 2 ≤ k) (hkq : k ≤ q - 2) :
    (bTerm q n k : ℚ) +
        (n : ℚ) * EnvelopeBoolean.B n 2 * ((q - k - 1 : ℕ) : ℚ) ≤
      bandF q n k := by
  -- Rewrite both objectives as baseline plus the sum of row slacks.
  rw [← cutoffObjective_minLen q n k hn (by omega) (by omega),
    ← cutoffObjective_baseLen q n k hn (by omega) (by omega),
    cutoffObjective_minLen_decomp]
  -- It suffices to bound the whole slack sum below by its `r=2` term.
  have hnonneg : ∀ r ∈ Finset.Icc 2 k,
      0 ≤ EnvelopeBoolean.B n r *
        ((minLen q k r : ℚ) - (baseLen q k r : ℚ)) := by
    intro r _hr
    apply mul_nonneg (le_of_lt (EnvelopeBoolean.B_pos hn))
    apply sub_nonneg.mpr
    exact_mod_cast baseLen_le_minLen q k r
  have hmem : 2 ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨le_rfl, hk2⟩
  have hsingle := Finset.single_le_sum
    (f := fun r => EnvelopeBoolean.B n r *
      ((minLen q k r : ℚ) - (baseLen q k r : ℚ))) hnonneg hmem
  rw [minLen_two_sub_baseLen hq hk2 hkq] at hsingle
  have hn0 : (0 : ℚ) ≤ (n : ℚ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsingle hn0
  -- Normalize the scalar product and append the common baseline objective.
  have hrewrite : (n : ℚ) *
      (EnvelopeBoolean.B n 2 * ((q - k - 1 : ℕ) : ℚ)) =
      (n : ℚ) * EnvelopeBoolean.B n 2 * ((q - k - 1 : ℕ) : ℚ) := by ring
  rw [hrewrite] at hmul
  linarith

/-- The product `n*B₂` is at least two for `n ≥ 2`. -/
lemma two_le_n_mul_B_two (n : ℕ) (hn : 2 ≤ n) :
    (2 : ℚ) ≤ (n : ℚ) * EnvelopeBoolean.B n 2 := by
  -- Use `2*C(n,2)=n(n-1)` and the elementary bound `n²(n-1) ≥ 4`.
  have hchoose := Nat.two_mul_choose_two n
  have hchooseQ : 2 * (Nat.choose n 2 : ℚ) =
      (n : ℚ) * ((n - 1 : ℕ) : ℚ) := by exact_mod_cast hchoose
  have hn1cast : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  rw [hn1cast] at hchooseQ
  have hB : EnvelopeBoolean.B n 2 = (Nat.choose n 2 : ℚ) := by
    unfold EnvelopeBoolean.B
    have harg : n + 2 - 2 = n := by omega
    rw [harg]
  rw [hB]
  have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hsq : (4 : ℚ) ≤ (n : ℚ) ^ 2 := by nlinarith
  have hfac : (1 : ℚ) ≤ (n : ℚ) - 1 := by linarith
  have hprod := mul_le_mul hsq hfac (by norm_num : (0 : ℚ) ≤ 1)
    (sq_nonneg (n : ℚ))
  nlinarith

/-- The middle-range margin is at least two. -/
lemma bandF_middle_ge_bTerm_add_two (q n k : ℕ) (hq : 7 ≤ q) (hn : 2 ≤ n)
    (hk2 : 2 ≤ k) (hkq : k ≤ q - 2) :
    (bTerm q n k : ℚ) + 2 ≤ bandF q n k := by
  -- Multiply `n*B₂ ≥ 2` and `q-k-1 ≥ 1`.
  have hB := two_le_n_mul_B_two n hn
  have hfac : (1 : ℚ) ≤ ((q - k - 1 : ℕ) : ℚ) := by
    exact_mod_cast (by omega : 1 ≤ q - k - 1)
  have hmul := mul_le_mul hB hfac (by norm_num : (0 : ℚ) ≤ 1)
    (le_trans (by norm_num : (0 : ℚ) ≤ 2) hB)
  have hmargin := bandF_middle_margin q n k hq hn hk2 hkq
  nlinarith

/-- The first closed-form summand is `n(n-1)(q-1)`. -/
lemma bandF_one_eval (q n : ℕ) (hq : 1 ≤ q) :
    bandF q n 1 = (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) := by
  -- The low branch applies and `U n 1=n`.
  have hlow : 1 ≤ (q + 1) / 2 := by omega
  simp [bandF, hlow, bandH, U, Nat.choose_one_right]
  ring

/-- The last closed-form summand vanishes. -/
lemma bandF_q_eval (q n : ℕ) (hq : 2 ≤ q) : bandF q n q = 0 := by
  -- The high branch has `a=1` and the `H_q` coefficient is zero.
  have hnot : ¬ q ≤ (q + 1) / 2 := by omega
  simp [bandF, hnot, bandH, U, Nat.choose_one_right]

/-- The penultimate closed-form summand is `Phi_q(n)`. -/
lemma bandF_qsub1_eval (q n : ℕ) (hq : 7 ≤ q) :
    bandF q n (q - 1) = (FinalConditional.Phi q n : ℚ) := by
  -- Here `a=2`; use `2*H₂=n(n+1)` and the closed form of `Phi`.
  have hnot : ¬ q - 1 ≤ (q + 1) / 2 := by omega
  have ha : q + 1 - (q - 1) = 2 := by omega
  have harg : n + (q - 1) - 1 = n + q - 2 := by omega
  rw [bandF]
  simp only [hnot, if_false, ha]
  unfold bandH U
  rw [harg]
  have hchoose := Nat.two_mul_choose_two (n + 1)
  have hchooseQ : 2 * (Nat.choose (n + 1) 2 : ℚ) =
      ((n + 1 : ℕ) : ℚ) * (n : ℚ) := by exact_mod_cast hchoose
  rw [GeneralProfileBands.Phi_closed_form q n (by omega)]
  have hq1 : ((q - 1 : ℕ) : ℚ) = (q : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q)]
    norm_num
  rw [hq1]
  push_cast at hchooseQ
  push_cast
  nlinarith

/-- `B_q(n)+1` is strictly negative throughout the strict-band range. -/
lemma Bq_add_one_neg (q n : ℕ) (hq : 7 ≤ q) (hn : 2 ≤ n) :
    Bq q n + 1 < 0 := by
  -- A single summand already lies at most `-3`.
  have hneg : ∃ j, 1 ≤ j ∧ j ≤ q ∧ bTerm q n j ≤ -3 := by
    by_cases hn3 : 3 ≤ n
    · refine ⟨3, by omega, by omega, ?_⟩
      -- `bTerm(q,n,3)=-(q-3)C(n,3)`, with both factors at least their bases.
      have hchoose := GeneralProfileBands.choose_add_two_three n
      have hval : bTerm q n 3 = -(((q - 3 : ℕ) : ℤ) * (Nat.choose n 3 : ℤ)) := by
        unfold bTerm
        have harg : n + 3 - 1 = n + 2 := by omega
        rw [harg]
        have hchooseZ : (Nat.choose (n + 2) 3 : ℤ) =
            (n : ℤ) ^ 2 + (Nat.choose n 3 : ℤ) := by exact_mod_cast hchoose
        rw [hchooseZ]
        ring
      rw [hval]
      have hp : 4 ≤ (q - 3) * Nat.choose n 3 := by
        have h1 : 4 ≤ q - 3 := by omega
        have h2 : 1 ≤ Nat.choose n 3 := Nat.choose_pos (by omega)
        simpa using Nat.mul_le_mul h1 h2
      have hpZ : (4 : ℤ) ≤ ((q - 3 : ℕ) : ℤ) * (Nat.choose n 3 : ℤ) := by
        exact_mod_cast hp
      linarith
    · have hn2 : n = 2 := by omega
      subst n
      refine ⟨4, by omega, by omega, ?_⟩
      have hval : bTerm q 2 4 = -((q - 4 : ℕ) : ℤ) := by
        unfold bTerm
        norm_num [Nat.choose]
      rw [hval]
      have hp : (3 : ℤ) ≤ ((q - 4 : ℕ) : ℤ) := by exact_mod_cast (by omega : 3 ≤ q - 4)
      linarith
  obtain ⟨j, hj1, hjq, hj⟩ := hneg
  have hB := Bq_le_bTerm (q := q) (n := n) (k := j) (by omega) hj1 hjq
  linarith

/-- Every closed-form summand is at least `B_q(n)+1`. -/
lemma bandF_ge_Bq_add_one (q n k : ℕ) (hq : 7 ≤ q) (hn : 2 ≤ n)
    (hnq : n ≤ q - 1) (hk1 : 1 ≤ k) (hkq : k ≤ q) :
    (Bq q n : ℚ) + 1 ≤ bandF q n k := by
  -- The two endpoint cases use strict negativity of `B_q+1`.
  have hnegQ : (Bq q n : ℚ) + 1 < 0 := by exact_mod_cast Bq_add_one_neg q n hq hn
  by_cases hk1eq : k = 1
  · subst k
    rw [bandF_one_eval q n (by omega)]
    have hpos : (0 : ℚ) ≤ (n : ℚ) * ((n : ℚ) - 1) * ((q : ℚ) - 1) := by
      have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
      have hqQ : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
      have hn1 : (0 : ℚ) ≤ (n : ℚ) - 1 := by linarith
      have hq1 : (0 : ℚ) ≤ (q : ℚ) - 1 := by linarith
      exact mul_nonneg (mul_nonneg (by positivity) hn1) hq1
    linarith
  by_cases hkqeq : k = q
  · subst k
    rw [bandF_q_eval q n (by omega)]
    exact le_of_lt hnegQ
  by_cases hkq1eq : k = q - 1
  · -- At `q-1`, the lower bound is precisely the integer gap at `q-2`.
    subst k
    rw [bandF_qsub1_eval q n hq]
    have hg := q2Gap_one_le q n hq hn hnq
    have hgQ : (1 : ℚ) ≤ (q2Gap q n : ℚ) := by exact_mod_cast hg
    unfold q2Gap at hgQ
    push_cast at hgQ
    have hB := Bq_le_bTerm (q := q) (n := n) (k := q - 2)
      (by omega) (by omega) (by omega)
    have hBQ : (Bq q n : ℚ) ≤ (bTerm q n (q - 2) : ℚ) := by exact_mod_cast hB
    linarith
  · -- All remaining indices lie in `2 ≤ k ≤ q-2`, where the margin is two.
    have hk2 : 2 ≤ k := by omega
    have hkq2 : k ≤ q - 2 := by omega
    have hmid := bandF_middle_ge_bTerm_add_two q n k hq hn hk2 hkq2
    have hB := Bq_le_bTerm (q := q) (n := n) (k := k) (by omega) hk1 hkq
    have hBQ : (Bq q n : ℚ) ≤ (bTerm q n k : ℚ) := by exact_mod_cast hB
    linarith

/-- **Paper 11 `thm:bandminstrict`**: `L_q(n) ≥ B_q(n)+1`. -/
theorem thm_bandminstrict (q n : ℕ) (hq : 7 ≤ q) (hn : 2 ≤ n)
    (hnq : n ≤ q - 1) : (Bq q n : ℚ) + 1 ≤ Lq q n := by
  -- Prove the bound for every member of the finite infimum.
  rw [Lq_eq_inf (by omega : 1 ≤ q)]
  apply Finset.le_inf'
  intro k hk
  rw [Finset.mem_Icc] at hk
  exact bandF_ge_Bq_add_one q n k hq hn hnq hk.1 hk.2

/-- Semigroup form of the strict concentrated band minimum. -/
theorem thm_bandminstrict_concentrated (S : NS) (hq : 7 ≤ S.q)
    (hconc : IsConcentrated S) (hn : 2 ≤ S.Pleft.card) (hnq : S.Pleft.card ≤ S.q - 1) :
    (Bq S.q S.Pleft.card : ℚ) + 1 ≤ ((S.W0 - (S.rho : ℤ) : ℤ) : ℚ) := by
  -- Compose the arithmetic strict minimum with `thm_bandmin`.
  exact le_trans (thm_bandminstrict S.q S.Pleft.card hq hn hnq)
    (thm_bandmin S (by omega) hconc)


/-- Exact value `B_7(2)=-4`. -/
lemma Bq_seven_two : Bq 7 2 = -4 := by
  -- The fifth summand attains the upper bound.
  apply le_antisymm
  · have h := Bq_le_bTerm (q := 7) (n := 2) (k := 5)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [bTerm, Nat.choose] at h
    exact h
  · -- All seven summands are at least `-4`.
    rw [Bq_eq_inf (by norm_num : 1 ≤ 7)]
    apply Finset.le_inf'
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨hk1, hkq⟩ := hk
    interval_cases k <;> norm_num [bTerm, Nat.choose]

/-- Exact value `L_7(2)=-3`. -/
lemma Lq_seven_two : Lq 7 2 = -3 := by
  -- The penultimate summand attains the upper bound `Phi_7(2)=-3`.
  apply le_antisymm
  · have h := Lq_le_bandF (q := 7) (n := 2) (k := 6)
      (by norm_num) (by norm_num) (by norm_num)
    rw [bandF_qsub1_eval 7 2 (by norm_num)] at h
    have hPhi : FinalConditional.Phi 7 2 = -3 := by
      rw [GeneralProfileBands.Phi_closed_form 7 2 (by norm_num)]
      norm_num [Nat.choose]
    have hPhiQ : (FinalConditional.Phi 7 2 : ℚ) = -3 := by exact_mod_cast hPhi
    rw [hPhiQ] at h
    exact h
  · -- Every one of the seven closed-form summands is at least `-3`.
    rw [Lq_eq_inf (by norm_num : 1 ≤ 7)]
    apply Finset.le_inf'
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨hk1, hkq⟩ := hk
    interval_cases k <;> norm_num [bandF, bandH, U, Nat.choose]

/-- **Paper 11 `cor:bandmineq`**: equality occurs exactly at `(7,2)`. -/
theorem cor_bandmineq (q n : ℕ) (hq : 7 ≤ q) (hn : 2 ≤ n)
    (hnq : n ≤ q - 1) :
    Lq q n = (Bq q n : ℚ) + 1 ↔ q = 7 ∧ n = 2 := by
  constructor
  · intro heq
    -- Choose an index attaining the finite minimum `Lq`.
    obtain ⟨k, hk, hval⟩ := exists_bandF_eq_Lq (q := q) (n := n) (by omega)
    rw [Finset.mem_Icc] at hk
    have hnegQ : (Bq q n : ℚ) + 1 < 0 := by
      exact_mod_cast Bq_add_one_neg q n hq hn
    -- A minimizer at `1` is impossible because `F_1` is nonnegative.
    by_cases hk1 : k = 1
    · subst k
      have hpos : (0 : ℚ) ≤ bandF q n 1 := by
        rw [bandF_one_eval q n (by omega)]
        have hnQ : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
        have hqQ : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
        have hn1 : (0 : ℚ) ≤ (n : ℚ) - 1 := by linarith
        have hq1 : (0 : ℚ) ≤ (q : ℚ) - 1 := by linarith
        exact mul_nonneg (mul_nonneg (by positivity) hn1) hq1
      have hstrict := lt_of_lt_of_le hnegQ hpos
      rw [hval, heq] at hstrict
      exact (lt_irrefl _ hstrict).elim
    -- A minimizer at `q` is impossible because `F_q=0`.
    by_cases hkq : k = q
    · subst k
      have hstrict : (Bq q n : ℚ) + 1 < bandF q n q := by
        rwa [bandF_q_eval q n (by omega)]
      rw [hval, heq] at hstrict
      exact (lt_irrefl _ hstrict).elim
    -- In the middle range the margin is at least two, also impossible.
    by_cases hkq1 : k = q - 1
    · -- The only possible minimizing index is therefore `q-1`.
      subst k
      have hF := bandF_qsub1_eval q n hq
      have heqPhi : (FinalConditional.Phi q n : ℚ) = (Bq q n : ℚ) + 1 := by
        rw [← hF, hval, heq]
      have hB := Bq_le_bTerm (q := q) (n := n) (k := q - 2)
        (by omega) (by omega) (by omega)
      have hBQ : (Bq q n : ℚ) ≤ (bTerm q n (q - 2) : ℚ) := by exact_mod_cast hB
      have hgapQ : (q2Gap q n : ℚ) ≤ 1 := by
        unfold q2Gap
        push_cast
        linarith
      have hgap_le : q2Gap q n ≤ 1 := by exact_mod_cast hgapQ
      have hgap_ge := q2Gap_one_le q n hq hn hnq
      have hgap : q2Gap q n = 1 := le_antisymm hgap_le hgap_ge
      exact (q2Gap_eq_one_iff q n hq hn hnq).1 hgap
    · have hk2 : 2 ≤ k := by omega
      have hkq2 : k ≤ q - 2 := by omega
      have hmid := bandF_middle_ge_bTerm_add_two q n k hq hn hk2 hkq2
      have hB := Bq_le_bTerm (q := q) (n := n) (k := k) (by omega) hk.1 hk.2
      have hBQ : (Bq q n : ℚ) ≤ (bTerm q n k : ℚ) := by exact_mod_cast hB
      have hstrict : (Bq q n : ℚ) + 1 < bandF q n k := by linarith
      rw [hval, heq] at hstrict
      exact (lt_irrefl _ hstrict).elim
  · -- The exact finite evaluations give `L_7(2)=-3=-4+1`.
    rintro ⟨rfl, rfl⟩
    rw [Bq_seven_two, Lq_seven_two]
    norm_num

end


end NumericalSemigroup.Paper11
