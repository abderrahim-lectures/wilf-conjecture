import NumericalSemigroup.Paper6Corrected

/-!
# Paper 14: the concentrated depth-four corollary

This module proves `cor:concq4` from the corrected concentrated bound
`Paper6Corrected.thm_corrected` (`thm:correctedconc`).  The only additional
mathematical step is the exact evaluation `Bq 4 k = -(k.choose 3 : ℤ)`.

The paper's displayed first summand `3*k^2` is a typographical slip: with the
definition of `Bq`, it is `3*k*(k-1)`.  The proof below uses nonnegativity of
the actual summand, so the stated corollary is unaffected.
-/

namespace NumericalSemigroup.Paper14Concentrated

open Paper6Corrected

/-- The first summand in the depth-four minimum is nonnegative. -/
lemma bTerm_four_one_nonneg (k : ℕ) : 0 ≤ bTerm 4 k 1 := by
  unfold bTerm
  have harg : k + 1 - 1 = k := by omega
  rw [harg, Nat.choose_one_right]
  norm_num only [Nat.reduceSub, Nat.cast_ofNat]
  apply mul_nonneg (by norm_num)
  exact sub_nonneg.mpr (by exact_mod_cast Nat.le_pow (a := k) (b := 2) (by omega))

/-- The second summand in the depth-four minimum is nonnegative. -/
lemma bTerm_four_two_nonneg (k : ℕ) : 0 ≤ bTerm 4 k 2 := by
  unfold bTerm
  have harg : k + 2 - 1 = k + 1 := by omega
  rw [harg]
  norm_num only [Nat.reduceSub, Nat.cast_ofNat]
  have htwo : 2 * (k + 1).choose 2 = (k + 1) * k := by
    simpa using Nat.two_mul_choose_two (k + 1)
  have htwoZ : 2 * ((k + 1).choose 2 : ℤ) = ((k + 1 : ℕ) : ℤ) * (k : ℤ) := by
    exact_mod_cast htwo
  have hk : (k : ℤ) ≤ (k : ℤ) ^ 2 := by
    exact_mod_cast Nat.le_pow (a := k) (b := 2) (by omega)
  push_cast at htwoZ
  nlinarith

/-- The third summand is exactly `-(k.choose 3)`. -/
lemma bTerm_four_three (k : ℕ) : bTerm 4 k 3 = -((k.choose 3 : ℕ) : ℤ) := by
  unfold bTerm
  have harg : k + 3 - 1 = k + 2 := by omega
  rw [harg]
  norm_num only [Nat.reduceSub, Nat.cast_ofNat, one_mul]
  have hchoose : ((k + 2).choose 3 : ℤ) = (k : ℤ) ^ 2 + (k.choose 3 : ℤ) := by
    exact_mod_cast GeneralProfileBands.choose_add_two_three k
  linarith

/-- Exact evaluation of the corrected concentrated bound at depth four. -/
theorem Bq_four (k : ℕ) : Bq 4 k = -((k.choose 3 : ℕ) : ℤ) := by
  apply le_antisymm
  · calc
      Bq 4 k ≤ bTerm 4 k 3 := Bq_le_bTerm (by norm_num) (by norm_num) (by norm_num)
      _ = -((k.choose 3 : ℕ) : ℤ) := bTerm_four_three k
  · obtain ⟨j, hj, hval⟩ := exists_bTerm_eq_Bq (q := 4) (n := k) (by norm_num)
    rw [Finset.mem_Icc] at hj
    rcases hj with ⟨hj1, hj4⟩
    rw [← hval]
    interval_cases j
    · exact (neg_nonpos.mpr (by positivity)).trans (bTerm_four_one_nonneg k)
    · exact (neg_nonpos.mpr (by positivity)).trans (bTerm_four_two_nonneg k)
    · rw [bTerm_four_three]
    · simp [bTerm]

/-- **Paper 14, Corollary `cor:concq4`.**  Every concentrated numerical
semigroup of depth four satisfies `W₀(S) ≥ -C(n,3)`, where `n = |P ∩ L|`. -/
theorem cor_concq4 (S : NS) (hq : S.q = 4)
    (hconc : Paper6Corrected.IsConcentrated S) :
    -((S.Pleft.card.choose 3 : ℕ) : ℤ) ≤ S.W0 := by
  have hn : 1 ≤ S.Pleft.card := Finset.card_pos.mpr
    ⟨S.mult, GeneralProfileBands.mult_mem_Pleft_gen (by omega : 2 ≤ S.q)⟩
  have h := (Paper6Corrected.thm_corrected S (by omega) hconc hn).1
  rw [hq, Bq_four] at h
  have hrho : (0 : ℤ) ≤ (S.rho : ℤ) := by positivity
  linarith

/-- The same corollary with the profile `(k,0,0)` written explicitly. -/
theorem cor_concq4_profile (S : NS) (hq : S.q = 4) (k : ℕ)
    (hp1 : S.p 1 = k) (hp2 : S.p 2 = 0) (hp3 : S.p 3 = 0) :
    -((k.choose 3 : ℕ) : ℤ) ≤ S.W0 := by
  have hprof : ∀ j, 2 ≤ j → j < S.q → S.p j = 0 := by
    intro j hj2 hjlt
    rw [hq] at hjlt
    interval_cases j
    · exact hp2
    · exact hp3
  have hconc : Paper6Corrected.IsConcentrated S :=
    (Paper6Corrected.isConcentrated_iff_profile S (by omega)).mpr hprof
  have hcard : S.Pleft.card = k := by
    have hsum := GeneralProfileBands.Pleft_card_eq_sum_p S (by omega : 2 ≤ S.q)
    rw [hq] at hsum
    have hI : Finset.Icc 1 (4 - 1) = {1, 2, 3} := by decide
    rw [hI] at hsum
    simp at hsum
    omega
  rw [← hcard]
  exact cor_concq4 S hq hconc


end NumericalSemigroup.Paper14Concentrated
